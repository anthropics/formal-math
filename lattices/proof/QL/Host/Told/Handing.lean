/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Stacks.Short
public import QL.Host.Told.Taking
import QL.Machine.Compose.Follow
import Crypto.Machine.Paths

/-! # The host hands words over

The port is a device of the host: a call of kind `true` sends the words of its query there. A call of kind `false` runs
a given program. -/

public section

open scoped ENNReal

namespace QL.Tape

open Crypto Crypto.Comp Crypto.Asm Asm.Code Alg
open Machine (Rec port hands notes taking Hands Prefaces)

/-- The words of the query go to the port; the answer is the word `1`. -/
@[expose] def handC : Code (Adjoin (Adjoin Empty)) Empty :=
  sweepC (call (some none) (.reg 9)) ;; atom (.st (.reg 6) (.lit 1))

/-- `A` may call the recorder and the port. -/
abbrev tellingC : Prog (Adjoin (Adjoin Empty)) Empty → Code (Adjoin (Adjoin Empty)) Empty := relayC fun _ => (10, 11)

/-- Kind `false`: the program `A`; kind `true`: the port. -/
@[expose] def extHand (A : Prog (Adjoin (Adjoin Empty)) Empty) : Ext (Adjoin (Adjoin Empty)) :=
  fun b => bif b then handC else tellingC A

/-- The same as the host sees it, if `A` takes time `N` and space `S`. -/
@[expose] noncomputable def handing (A : Prog (Adjoin (Adjoin Empty)) Empty) (N S : ℕ) : Outside (Rec port) where
  run b q n := bif b then (hands (pack q)).map fun _ => [1] else (given A _ N S (fun _ => .done []) False).run true q n
  ok b q n := bif b then n = 1 else (given A (Rec port) N S (fun _ => .done []) False).ok true q n
  time b q n := bif b then 0 else (given A (Rec port) N S (fun _ => .done []) False).time true q n

/-- The text that takes the new input from the program of `s`, whose subroutine is `A`. -/
@[expose] def Source.handing (s : Source) (A : Prog (Adjoin (Adjoin Empty)) Empty) : Prog (Adjoin Empty) Empty :=
  taking (s.prog (extHand A.tame))

variable {A : Prog (Adjoin (Adjoin Empty)) Empty} {N S : ℕ}

private theorem answers_handC {Z : Zone} {q} :
    Z.Answers handC q 1 ((hands q).map fun _ => [1] : Comp (Rec port) _) (7 * q.length + 5) := by
  let send (x : Word) : Comp (Rec port) Unit := .ask (.call (some none)) x fun _ => .done ()
  have looks : Looks (call (some none) (.reg 9)) send := by
    refine ⟨.of_check rfl, le_rfl, fun Z C lo high => ?_⟩
    rw [← show readBits C.mem (C.aregs 9) 64 = C.mem (C.aregs 9) from readBits_word ..]
    exact .map (s := perform (Θ := Rec port) (.call (some none)) _) (f := fun _ => ())
      (.call lo (by simp [words, wordBits]; omega) (by simp [words, wordBits]) fun r => Prog.Store.answered_nil ..)
  have same : ((each send q).map fun _ => [1]) = (hands q).map fun _ => [(1 : Word)] := by
    induction q with
    | nil => rfl
    | cons _ _ ih => exact congrArg (ITree.ask _ _) (funext fun _ => ih)
  refine fun C asked => .congr (.map (.last (k₁ := 7 * q.length + 4) ((run_sweepC looks asked).mono
      fun _ D wrote bnd => ?_))) same
  have place : D.aregs 6 = q.length := (wrote.aregs 6 (by omega)).trans asked.written
  have := And.intro asked.lo asked.hi
  refine .atom (show D.aregs 6 ∈ Set.Ico Z.lo Z.hi from ⟨by omega, by omega⟩) ⟨bnd, ⟨rfl, ?_, wrote.regs, wrote.aregs,
    fun v hv => (writeAt_outside _ _ _ (.inl (hv.trans_eq place.symm))).trans (wrote.below v hv)⟩, by simp⟩
  exact place ▸ lies_writeAt ..

private theorem runsGuest_tellingC : RunsGuest (Rec port) tellingC := by
  refine runsGuest_relayC (by simp) (fun _ => .inr rfl) fun C ten zero => ?_
  refine Callee.textArity_qsig ?_ ?_ <;> rintro (_ | _ | ⟨⟨⟩⟩)
  exacts [ten, ten, zero, zero]

theorem lends_handing : Lends (extHand A.tame) (handing A N S) S :=
  have guest : Lends (fun _ => tellingC A.tame) ⟨fun _ => (handing A N S).run false, fun _ => (handing A N S).ok false,
      fun _ => (handing A N S).time false, fun _ => .done ()⟩ S :=
    runsGuest_tellingC.lends fun _ _ _ ok => (returns_given (coins := fun _ => .done []) (c := False) ok).tame
  have tame : Tame 20 handC := .of_check rfl
  ⟨fun | false => guest.tame false | true => tame, fun
    | Z, false, q, n, ok => guest.finishes Z false q n ok
    | _, true, _, _, rfl => fun _ _ => (answers_handC.le (by omega)).finishes tame⟩

theorem time_handing : ∀ b q n, (handing A N S).ok b q n → (handing A N S).time b q n ≤ N
  | false, _, _, ok => time_given (coins := fun _ => .done []) (c := False) true _ _ ok
  | true, _, _, _ => Nat.zero_le _

theorem classical_extHand (h : A.Classical) : ∀ b, (extHand A b).Classical
  | false => avoids_relayC fun _ => h
  | true => avoids_of_hostFree rfl

theorem length_extHand : (extHand A.tame false).length + (extHand A.tame true).length ≤ 500 + A.length := by
  have := (runsGuest_tellingC.length _).trans (Nat.add_le_add_left A.length_tame_le _)
  have : (extHand A.tame true).length ≤ 20 := show handC.length ≤ 20 by decide
  change (tellingC A.tame).length + _ ≤ _
  omega

end QL.Tape

namespace QL

open Alg Tape Crypto Crypto.Comp
open Machine (Rec port hands notes Hands Prefaces)

/-- Closing on short data: given any words, one program hands over the words of the bits `v i`. -/
theorem Poly.exists_handing {ι : Type} {sz : ι → ℕ} {input : ι → List Word} {v : ι → List Bool}
    (hv : Poly (fed sz (fun _ => 0) input) fun p => v p.1) (hin : PBd (bare sz) fun i => (input i).length) :
    ∃ᵈ s : Source, ∃ T, PBd (bare sz) T ∧ ∀ i, Prefaces (s.handing .nil) [(input i).length] (input i) []
      [(pack (v i)).length] (pack (v i)) (T i) ⊤ := by
  let Γ := fed sz (fun _ => 0) input
  let ans : AllowedAnswers (guestSig Unit) := fun _ a => a.length = 64
  let t i : Alg (guestSig Unit) (List Bool) := ask ((), v i)
  have text : Feas Γ (fun _ => ans) fun p => t p.1 :=
    .ask hv ⟨_, .const 129, fun _ a ha => (leafCount_bits_le a).trans (by rw [ha])⟩
  obtain ⟨m, hm, short⟩ := (PBd.length hv).of_ext (small_fed hin (.const 0))
  obtain ⟨s, z, hz, H⟩ := Feas.exists_hosted (S := fun _ => guestSig Unit) (ans := fun _ => ans) (t := t) (rans :=
      fun _ => rawAns ⊤)
    (h := fun _ q => shortCall () (true, 1, q.2) id) text hin (.const 0) (hm.add (.const 68)) (.bits (fun _ _ => rfl)
        (.const true) (.un_const 1)
      ⟨Computes.inp.tl, Poly.query.leafCount⟩ (fun _ _ _ _ h => (And.left h).le) .var)
    (by rintro _ q - _ ⟨_, ⟨len, -⟩, e⟩; cases out_charge.1 e; exact len)
  refine ⟨s, fun i => 40 * (2 * z i + (input i).length + 5), by poly, fun i => ?_⟩
  obtain ⟨ρ, -, small, run⟩ := H i
  let X := (handing .nil 0 0).loud
  let u := mapNames (Machine.beside _) (hands (pack (v i)))
  let V : FnT _ (Comp (Rec (recording port)) Unit) := follow 0
  let E : FnT (guestSig Unit) _ := fun q f => Tape.val V (X.run true q.2 1) fun ws => f (unpack ws)
  let _ : Marking (Comp (Rec (recording port)) Unit → ℝ≥0∞) := .forbid
  have answer q : (X.run true q 1).All fun _ ws => ws = [1] :=
    all_mapNames.2 (ITree.all_map.2 (Machine.all_hands.mono fun _ _ _ => rfl))
  have one q {es ws} (path : (X.run true q 1).Path es ws) := (answer q).path path
  have repays : Worth X V (1 * ρ) ans (t i) (fun q => shortCall () (true, 1, q.2) id) (rawAns ⊤) (m i + 68) E := by
    refine ⟨⟨fun q f g c le μ => val_le good_follow (fun _ _ path => le _ (one _ path ▸ rfl)) μ⟩, rawVal X V _ ⊤ ⊤,
      good_rawVal good_follow, le_rawVal good_follow, ?_⟩
    rintro y hy _ rfl f μ
    refine (wp_shortCall ..).trans_le ((add_le_add_right ((iInf_le _ trivial).trans (((rawFn_eq ..).trans_le
      (iInf_le _ rfl)).trans (add_le_add (mul_le_mul' hy (Nat.cast_le.2 (show _ ≤ m i + 65 from ?_)))
        (val_le (c := y) good_follow (fun _ _ path _ => iInf₂_le (one _ path ▸ rfl) trivial) μ)))) _).trans ?_)
    · have : (v i).length ≤ m i := short i _ rfl
      change 1 + 64 * 1 + (v i).length + 0 ≤ _
      omega
    · change _ ≤ ((m i + 68) * (0 + 1) : ℕ) * y + _
      rw [← add_assoc, ← add_assoc]
      refine add_le_add_left ?_ _
      push_cast
      exact le_self_add.trans_eq (b := _ + y) (by ring)
  have goes := run _ _ _ _ _ V _ 1 _ (fun _ u => ⨅ _ : u = .done (), 0) u 0 0 (input i) good_follow
    (lends_handing.loud.serves (time := X.time) looks_recordC good_follow time_handing fun b q n ok => by
      rw [show X.time b q n = 0 from Nat.le_zero.1 (time_handing b q n ok)]; simp) (fun _ _ _ => le_top) repays
    (lies_memOf _)
  have followed : E ((), v i) (fun _ u => ⨅ _ : u = .done (), 0) u ≤ 0 := by
    have whole : u = (X.run true (v i) 1).bind fun _ => .done () := by
      simp [u, X, Outside.loud, handing]
    rw [whole]
    exact val_follow_le ((answer _).mono fun es _ _ => by simp [Trace.weight])
  have runs := Machine.runs_silence (map_fst_weigh 0 u ▸ Prog.Runs.map (R := fun _ _ κ => κ.steps ≤ 2 * z i) ((Goes.runs
      (R := fun _ _ => True) (N := 2 * z i) ((goes.anti good_follow
    (fun _ _ => le_iInf₂ fun _ _ => le_iInf fun e => iInf₂_le () (And.intro e trivial)) le_rfl).mono
      ((add_le_add_right (add_le_add_right followed _) _).trans_eq (by push_cast; ring)))).mono
        fun _ _ _ r => le_of_add_le_left r.2))
  rw [show Machine.mute u = _ from Machine.mute_mapNames _ rfl _, show Prog.Store.start [_, 0] _ = _
      from Prog.Store.start_append_zero [_] _] at runs
  have hands : Hands (s.prog (extHand (Prog.tame .nil))) (input i) [] (pack (v i)) (2 * z i) ⊤ :=
    ⟨s.classical_prog (classical_extHand (Prog.classical_tame _)),
      (s.length_prog (lends_handing (N := 0) (S := 0)).tame length_extHand).trans (by simp [Prog.length]; omega),
      runs.forget.mono fun _ _ _ ⟨_, _, steps, _, same, _⟩ => ⟨same ▸ steps, le_top⟩⟩
  exact hands.prefaces.mono (by dsimp only; omega) le_top

end QL

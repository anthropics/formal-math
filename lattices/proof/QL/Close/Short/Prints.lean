/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Short.Logged
public import QL.Host.Device.Formats
public import QL.Host.Stacks.Plain
import QL.Data.Sizes.Unary
import QL.Host.Stacks.Short
import QL.Machine.Events.Occurs
import QL.Machine.Recorded.TraceSide
import QL.Run.Inside.Replay

/-! # The closing of deterministic texts: one classical program executes the text and prints the result -/

public section

namespace QL

open Machine Machine.Par QL.BinaryTree

private theorem ofFn_prefix {m m' : ℕ} (h : m ≤ m') {f g : ℕ → Bool} (agree : ∀ i < m, f i = g i) :
    (List.ofFn fun i : Fin m => f i) <+: List.ofFn fun i : Fin m' => g i := by
  refine List.prefix_iff_getElem.2 ⟨by simpa using h, fun i hi => ?_⟩
  simpa using agree i (by simpa using hi)

section
open Crypto
variable {β : Type} [Enc β] {P : Prog Empty Empty} {ps : List ℕ} {input : List Crypto.Word} {T N : ℕ} {y : β}

private theorem Says.result_later {O} (classical : P.Classical) (spelt : Says (P.result .empty O ps input T T) y)
    (le : T ≤ N) : Says (P.result .empty O ps input N N) y := by
  have one J : Prog.exec .empty O J T (.start P ps input []) = _ := classical.exec_start
  generalize P.branch .empty O ps T input = r at one
  have halted : r.1.Final ∧ P.length + (ps.map Prog.wt).sum + r.2.own ≤ T := by
    by_contra late
    exact spelt.ne_zero (by simp [Prog.result, Prog.run, one, late])
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  have later J : Prog.exec .empty O J (T + k) (.start P ps input []) = [r] :=
    (Prog.exec_add_of_final _ _ _ (by simpa [one] using halted.1)).trans (one J)
  refine List.IsPrefix.trans spelt (ofFn_prefix le fun i hi => ?_)
  simp only [Prog.result, Prog.run, one, later, List.map_cons, List.head?_cons, Option.map_some, Option.getD_some,
    halted, halted.2.trans le, and_self, decide_true, ite_true]
  exact (getLsbD_readBits _ _ _ _ hi).trans (getLsbD_readBits _ _ _ _ (hi.trans_le le)).symm

/-- What a classical program has written stays. -/
theorem Prints.mono (h : Prints P ps input T y) (le : T ≤ N) : Prints P ps input N y :=
  ⟨h.1, h.2.result_later h.1 le⟩

end

theorem Poly.brisk {Γ : Ctx} {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {z : ∀ i, γ i} (h : Poly Γ z) :
    Brisk Γ (S := fun _ => noInterface) (fun _ => ⊤) fun i => .pure (z i) :=
  Feas.brisk (.pure h) ⟨_, .const 0, fun _ => by simp⟩

section
open Crypto Alg Tape
open scoped ENNReal

/-- The result of a program that halts is spelt by an execution. -/
private theorem Executes.result {α : Type} {P : Prog Empty Empty} {ps input T m} {B : Behavior _ α}
    {spells : BitVec m → α → Prop} (h : Executes .empty ⊤ ps input P B spells) (hP : P.classical)
    (halts : P.Uses .empty ps { time := T }) {O} :
    ∃ l a, B l (some a) ∧ spells (P.result .empty O ps input m T) a := by
  obtain ⟨r, only, -⟩ := runsWith_classical hP ps T input (ar := .empty) O m
  have mem : r ∈ runsWith P ps T input O m := only ▸ .head _
  have halted : r.halted := by
    obtain ⟨c, run, rfl⟩ := List.mem_map.1 mem
    exact (ceases_iff.2 (Prog.within_iff.1 halts.time input trivial) O _ (List.mem_map_of_mem run)).1
  obtain ⟨l, a, run, out, -⟩ := h.side mem (weight_ne_zero hP mem halted) fun _ _ => trivial
  have result : P.result .empty O ps input m T = r.out :=
    congrArg (fun l : List (RunOutcome .empty m) => (l.head?.map Prog.Outcome.out).getD 0) only
  exact ⟨l, a, run, result ▸ out⟩

/-- The situations of `top`; the size counts the bits that are read. -/
abbrev topBits {ι : Type} (κ : ι → ℕ) (input : ι → List Word) : Ctx :=
  ⟨ι, fun i => start (κ i) (input i), fun i => 64 * κ i⟩

/-- The closing of texts without calls, with a clock. Told `κ`, one program halts in polynomial time on all inputs; it
reads `κ` words, executes `t i` and writes the bits that `t i` returns. -/
theorem Feas.exists_silent {ι : Type} {κ : ι → ℕ} {input : ι → List Word} {t : ι → Alg noInterface (List Bool)}
    (h : Brisk (topBits κ input) (fun _ => ⊤) t) :
    ∃ᵈ (s : Machine.Source) (c : ℕ × ℕ), (∀ κ T, roundsAt c (64 * κ) ≤ T → s.plain.Uses .empty [κ] { time := T }) ∧
      ∀ i m, Executes .empty ⊤ [κ i] (input i) s.plain ((t i).Shown .plain) fun (r : BitVec m) l => Agrees l r := by
  let Γ {ι : Type} (κ : ι → ℕ) (input : ι → List Word) :=
    fed (fun i => 64 * κ i) 0 fun i => readWords (Prog.memOf (input i)) 0 (κ i)
  have short {ι : Type} {κ : ι → ℕ} {input : ι → List Word} :
      PBd (bare fun i => 64 * κ i) fun i => 64 * (readWords (Prog.memOf (input i)) 0 (κ i)).length :=
    PBd.sz.of_le fun _ => by simp
  have bits {ι : Type} {κ : ι → ℕ} {input} : PolyU (Γ κ input) fun p => 64 * κ p.1 :=
    poly_fed.fst.un_length.congr fun p => by simp
  have level : PolyU (Γ κ input) fun p => κ p.1 := (bits.un_div (.const 64)).congr fun p => by simp
  have le : (Γ κ input).Le (topBits κ input) (·.1) := .of_sz
    (PolyT.congr (level.mk poly_fed.fst) fun _ =>
      congrArg (_ ⫶ ·) ((congrArg enc (inputBits_eq ..)).symm.trans (enc_bits _))).1 PBd.sz.weaken
  obtain ⟨c, _, hK, sim⟩ := (h.le le).exists_bound
  obtain ⟨_, hE, events⟩ := (h.le le).events
  obtain ⟨_, hn, steps⟩ :=
    ((hK.add ((hK.add (.const 1)).mul hE)).add (.const 1)).of_ext (small_fed_bits short (.const 0))
  obtain ⟨d, fuel⟩ := hn.exists_lt
  let Δ := Γ (ι := ℕ × List Word) (·.1) (·.2)
  let N (k : ℕ) := 2 ^ d.1 * (64 * k + 1) ^ d.2
  let U (p : ℕ × List Word) : Alg noInterface (List Bool) :=
    (replay (fun _ => .pure .nil) (N p.1) (N p.1) (circ ⫶ Δ.inp ⟨p, _, rfl⟩) (c ⫶ .nil)).bind fun o =>
      .pure (o.elim [] dec)
  have clock : PolyU Δ fun p => N p.1.1 := bits.monomial d.1 d.2 PBd.sz.weaken
  have total : Brisk Δ (fun _ => ⊤) fun p => U p.1 := by
    refine .bind (brisk_replay clock clock ((Computes.const circ).cons
      (Computes.inp.congr fun p => by obtain ⟨_, _, rfl⟩ := p; rfl)) (.const _) (.pure (.const _))) (.pure ?_)
    exact Poly.var.option_elim .nil ((PolyDec.list .bool).app .var)
  obtain ⟨s, z, hz, H⟩ := total.feas.exists_hosted (S := fun _ => noInterface) (ans := fun _ => ⊤) (t := U)
    (G := fun _ => Unit) (rans := fun _ => rawAns ⊤) (h := fun _ => nofun) (L := 0)
    (short.of_le fun _ => Nat.le_mul_of_pos_left _ (by decide)) (.const 0) (.const 0) .none fun _ => nofun
  obtain ⟨E, hE, few⟩ := total.events.of_ext (small_fed_bits short (.const 0))
  obtain ⟨C, slow⟩ := (((hz.add (hz.mul (hE.add (.const 1)))).add .sz).add (.const 12)).exists_roundsAt
  choose ρ rate length run using H
  have worths p τ {ω} (_ : Marking (ω → ℝ≥0∞)) {V : FnT (effSig (Rec .empty)) ω} (hV : V.Good ⊤)
      (keeps : ∀ X : Outside noOracle, Tape.Keeps X.loud V) (E : FnT noInterface ω) F μ :
      Priced (s.loud (extDet (Prog.tame .nil))) [p.1] p.2 ⊤ V τ F μ
        (z p * τ + (U p).wp (E.price (z p * τ)) (z p * τ) F μ) := by
    let X := given .nil noOracle 0 0 (fun _ => .done []) False
    have serves : Serves (extDet (Prog.tame .nil)).loud recordC V τ (X.loud.worth V (τ * ρ p)) 0 ⊤ 0 :=
      (lends_given_det .nil 0 0).loud.serves looks_recordC hV (time_given (coins := fun _ => .done []))
        fun _ _ _ _ => by
        rw [mul_assoc, ← Nat.cast_mul]
        exact mul_le_mul_right (Nat.cast_le.2 (Nat.mul_le_mul_right _ (rate p))) τ
    have goes := run p _ _ _ ω _ V _ τ E F μ 0 0 p.2 hV serves (fun v => keeps _ v)
      ⟨⟨nofun⟩, _, good_rawVal (P := ⊤) hV, le_rawVal hV, fun _ _ => nofun⟩ (by rw [Lies, length_readWords])
    rw [length_readWords] at goes
    exact (goes.priced hV).one
  refine ⟨⟨s.code, (s.width, 0), .lit 0⟩, C, fun κ T late => Prog.uses_time_iff.2 (Prog.within_iff.2 fun l _ => ?_),
    fun i m => Exhibits.executes (P := s.loud (extDet (Prog.tame .nil))) ?_⟩
  · have paid : Priced s.det [κ] l ⊤ (worst _) 1 0 () (z (κ, l) * (E (κ, l) + 1) : ℕ) :=
      ((worths (κ, l) 1 .unseen (good_deaf good_worst) (fun _ => keeps_deaf) ((Laws.on ⊤).fn 0).toT 0 ()).silence
        good_worst).mono (by
          have free : (U (κ, l)).wp ((Laws.on ⊤).fn 0).toT 0 0 () = 0 := (wp_toT _ 0).trans wp_zero
          grw [wp_price_le_add (good_on ..).toT (few _ _ rfl), Fn.price_zero]
          exact (add_le_add_right (add_le_of_nonpos_right free.le) _).trans_eq (by push_cast; ring))
    have late := (slow (κ, l)).trans late
    refine (paid.all_tree (p := 0) nofun (by dsimp only at *; omega)).mono fun _ _ ⟨steps, _⟩ => ?_
    have := Prog.wt_le_succ κ
    have : s.det.length ≤ z (κ, l) := (s.length_prog (lends_given_det .nil 0 0).tame (length_extDet _)).trans
      (length (κ, l))
    change s.det.length + 0 + (Prog.wt κ + 0) + _ + _ ≤ T
    dsimp only at *
    omega
  rintro T - p r ⟨_, path⟩ -
  obtain ⟨l, run, rfl⟩ := ITree.path_map.1 path
  let D := Display.plain (ar := .empty)
  have closed : D.Closed := closed_withCalls nofun
  let _ := closed.marking ⊤
  obtain ⟨sim, sure, -⟩ := sim ⟨i, _, rfl⟩
  have enough : _ ≤ N (κ i, input i).1 := (steps i _ rfl).trans (fuel i).le
  have zero := (worths (κ i, input i) 0 inferInstance (V := logging (Toward (exchanges (eventsOf 0 p))) T) good_logging
    (fun _ => keeps_logging closed rfl) (D.fn ⊤ ⊤) (fun y μ => fine ((t i).Shown D μ (some y))) []).mono (B' := 0) (by
      simp only [mul_zero, zero_add, Fn.price_zero]
      refine (sim.wp_replay (by omega) nofun (fun a o => (sure a o).trans (by omega)) Display.good_fn (events _)
        (by omega) _ []).trans (closed.wp_eq_zero (fun _ _ => trivial) fun l y _ shown => ?_).le
      exact fine_eq_zero.2 (by simpa using shown))
  obtain ⟨y, shows, lt⟩ := by simpa [iInf_lt_iff] using (pay_lt ((zero.path_le run).trans_lt zero_lt_one)).2
  exact ⟨_, [], y, (List.append_nil _).symm, idle_nil, by_contra fun bad => not_top_lt (fine_of_not bad ▸ lt),
    fun _ hj => shows.getLsbD_eq hj⟩

/-- One classical program, told the number `κ` of words of its input, computes `f` in polynomial time. -/
theorem Poly.exists_plain {ι : Type} {κ : ι → ℕ} {input : ι → List Word} {f : ι → List Bool}
    (h : Poly (top κ input) f) : ∃ᵈ (s : Machine.Source) (C : ℕ), (∀ κ T, (κ + 2) ^ C ≤ T →
      s.plain.Uses .empty [κ] { time := T }) ∧ ∀ i m T, m ≤ 64 * κ i → (κ i + 2) ^ C ≤ T →
        s.plain.result .empty nofun [κ i] (input i) m T = word m (f i) := by
  have le : (topBits κ input).Le (top κ input) id :=
    .of_sz .inp (PBd.sz.of_le fun _ => Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨s, c, uses, run⟩ :=
    ((Poly.list_takeD ((Poly.un_const 64).un_mul top_level) h (.const false)).le le).brisk.exists_silent
  obtain ⟨C, late⟩ := (((PBd.const 64).mul (PBd.sz (Γ := bare id))).roundsAt c).exists_le
  replace uses κ T (hT : (κ + 2) ^ C ≤ T) := uses κ T ((late κ).trans hT)
  refine ⟨s, C, uses, fun i m T hm hT => ?_⟩
  obtain ⟨_, _, shown, agrees⟩ := (run i m).result s.classical_plain (uses _ T hT)
  obtain rfl := shown.out (ans := ⊤) fun _ _ _ _ => trivial
  refine BitVec.eq_of_getLsbD_eq fun j hj => (agrees j hj (by simp; omega)).trans ?_
  have := getLsbD_word (64 * κ i) ((f i).takeD (64 * κ i) false) j
  rw [word_takeD, getLsbD_word] at this
  simpa [getLsbD_word, hj, hj.trans_le hm, -BitVec.getLsbD_eq_getElem] using this.symm

end

variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i} {y : ∀ i, β i}

/-- One classical program, told `κ`, executes `t i` and prints `y i` in polynomial time. The input, of any length,
begins within `κ` words with the bits `u i`, from which `x i` is read. -/
theorem Feas.exists_prints_of_prefix {u : ι → List Bool} (read : ∀ {Γ : Ctx} {φ : Γ.ι → ι} {w : Γ.ι → List Bool},
      Poly Γ w → (∀ j, u (φ j) <+: w j) → Poly Γ fun j => x (φ j))
    {t : ∀ i, Alg noInterface (β i)} (h : Brisk (.given x) (fun _ => ⊤) t) (sure : ∀ i, (t i).Sure ⊤ (· = y i)) :
    ∃ᵈ (s : Source) (c : ℕ × ℕ), ∀ κ T, roundsAt c (64 * κ) ≤ T → s.plain.Uses .empty [κ] { time := T } ∧
      ∀ i input, u i <+: inputBits κ input → Prints s.plain [κ] input T (y i) ∧
        Executes .empty ⊤ [κ] input s.plain ((t i).Shown .plain) (m := T) Says := by
  let ι' := {q : ι × ℕ × List Crypto.Word // u q.1 <+: inputBits q.2.1 q.2.2}
  have bits : Poly (topBits (fun q : ι' => q.1.2.1) (·.1.2.2)) fun q => inputBits q.1.2.1 q.1.2.2 :=
    ⟨by simp only [enc_bits]; exact Computes.inp.tl,
      (((PBd.const 2).mul .sz).add (.const 1)).of_le fun _ => (leafCount_bits_le _).trans (by simp)⟩
  have le := (read bits fun q => q.2).le_given
  obtain ⟨Z, hZ, short⟩ := (h.le le).feas.small
  obtain ⟨d, wide⟩ := ((PBd.const 2).mul hZ).exists_roundsAt
  obtain ⟨s, c, uses, run⟩ := ((h.le le).bind (k := fun _ a => .pure (true :: bitsOf a))
    (.pure (.cons (.const true) Poly.var.bitsOf))).exists_silent
  refine ⟨s, c ⊔ d, fun κ T hT => ?_⟩
  have late {k} (le : k ≤ c ⊔ d) : roundsAt k (64 * κ) ≤ T := (roundsAt_mono le _).trans hT
  refine ⟨uses κ T (late le_sup_left), fun i input begins => ?_⟩
  have executes : Executes .empty ⊤ [κ] input s.plain ((t i).Shown .plain) (m := T) Says := by
    refine (run ⟨(i, κ, input), begins⟩ T).mono fun l _ r shown agrees => ?_
    obtain ⟨a, first, rfl⟩ := Alg.shown_map.1 shown
    exact ⟨a, Behavior.to_loose first, agrees.says ((Tape.bitSize_lt_two_mul (short ⟨(i, κ, input), begins⟩ a
      (first.out fun q : Empty => q.elim))).trans_le ((wide _).trans (late le_sup_right)))⟩
  obtain ⟨_, a, shown, spelt⟩ := executes.result s.classical_plain (uses κ T (late le_sup_left))
  exact ⟨⟨s.classical_plain, sure i a (shown.out fun q : Empty => q.elim) ▸ spelt⟩, executes⟩

/-- The same if `x i` is given in `κ` words. -/
theorem Feas.exists_prints_given {t : ∀ i, Alg noInterface (β i)} (h : Brisk (.given x) (fun _ => ⊤) t)
    (sure : ∀ i, (t i).Sure ⊤ (· = y i)) : ∃ᵈ (s : Source) (c : ℕ × ℕ), ∀ κ T, roundsAt c (64 * κ) ≤ T →
      s.plain.Uses .empty [κ] { time := T } ∧ ∀ i input, Gives κ input (x i) → Prints s.plain [κ] input T (y i) ∧
        Executes .empty ⊤ [κ] input s.plain ((t i).Shown .plain) (m := T) Says :=
  have ⟨s, c, H⟩ := h.exists_prints_of_prefix (u := fun i => (enc (x i)).prefixCode) Poly.of_prefix sure
  ⟨s, c, fun κ T hT => (H κ T hT).imp_right fun prints i input hg => prints i input hg.begins⟩

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Player.Runs
public import QL.Quantum.Staged.Long.CStg
import QL.Quantum.Staged.Long.Spell
import QL.Quantum.Staged.Long.StreamSolve
public import QL.Quantum.Stream.Term.Timed
public import QL.Data.Sizes.Binary

/-! # Staged long circuits are executed -/

public section

namespace QL

open QL.BinaryTree Ins

open scoped Function

variable {Q : QCtx} {N S W e : Q.par.ι → ℕ} {Y : Q.all.ι → Type}

/-- The inputs `φ x` have the same parameters and are told apart by the content of the input register. -/
structure QCtx.Family (Q : QCtx) {X : Type} (φ : X → Q.all.ι) : Prop where
  par : ∀ x x', Q.π (φ x) = Q.π (φ x')
  inj : Function.Injective fun x => Q.all.inp (φ x)

private theorem seat_loc {A : Type} (α : Lay A) (v a t i) :
    α.seat (tapes [v]) a ((.loc, t), i) = Site.word 0 0 1 v.prefixCode ((.loc, t), i) := by
  rw [Site.word, strided_zero_one]
  cases t <;> cases i <;> rfl

/-- The input `w x` lies on a local tape, and the cells hold bits of `v`; `σ` permutes wires outside the trash. -/
private theorem erased_seat {X Z : Type} {T : X → Type} {C : ∀ x, Staged Unit (T x)} {o : ∀ x, T x → Z}
    {w : X → BinaryTree} {β : ∀ x, Lay (T x)} {P : ∀ x, T x → Prop} [∀ x t, Decidable (P x t)] {v}
    (tidy : Lay.Tidy (fun _ => ()) β P v) {x : X} {σ : Site → Site}
    (fixed : ∀ c i, σ ((.trash, c), i) = ((.trash, c), i)) :
    InputTrial.Erased ⟨X, fun x => (w x).prefixCode, fun x => ⟨_, C x, o x, v x⟩, x, True⟩ (·.2) Site.trashed fun t =>
      if P t.1 t.2 then some ((), (β t.1).seat (tapes [w t.1]) t.2 ∘ σ) else none := by
  let y x t := (β x).seat (tapes [w x]) t
  have trash x t c i : y x t ((.trash, c), i) = (β x).bits t (true, c, i) := by simp [y, Lay.seat, Lay.bits]
  have wires : BitsOf (fun _ => ()) P y fun x t => Trial.both ((w x).prefixCode.getD ·.2 false) (v x t) := by
    rintro - ⟨⟨_ | _ | _, c⟩, i⟩
    · obtain rfl | other := eq_or_ne c 0
      · exact .inl ⟨([false], i), fun x t _ _ => by simp [y, seat_loc, Site.word, strided_zero_one, Trial.both]⟩
      · exact .inr ⟨false, fun x t _ _ => by simp [y, seat_loc, Site.word, other]⟩
    · have work x t : y x t ((.work, c), i) = (β x).bits t (false, c, i) := by simp [y, Lay.seat, Lay.bits]
      simpa only [work] using tidy.right () (false, c, i)
    · simpa only [trash] using tidy.right () (true, c, i)
  have placed {t : Σ x, T x} {s} (hs : s ∈ if P t.1 t.2 then some ((), y t.1 t.2 ∘ σ) else none) :
      P t.1 t.2 ∧ s.2 = y t.1 t.2 ∘ σ := by
    obtain ⟨occurs, rfl⟩ := (Option.ite_none_right_eq_some.1 hs).imp_right Option.some.inj
    exact ⟨occurs, rfl⟩
  have only {ι : Type} {e : ι → Site} {v : (Σ x, T x) → List Bool × ℕ → Bool}
      (bits : ∀ j, (∃ p, ∀ x t, P x t → y x t (σ (e j)) = v ⟨x, t⟩ p) ∨ ∃ b, ∀ x t, P x t → y x t (σ (e j)) = b) :
      Only (fun s j => s.2 (e j)) v ⊤ fun t => if P t.1 t.2 then some ((), y t.1 t.2 ∘ σ) else none := fun j => by
    refine (bits j).imp (.imp fun p held t s hs => ?_) fun ⟨_, const⟩ t t' _ s hs s' hs' => ?_
    · exact (congrFun (placed hs).2 _).trans (held _ _ (placed hs).1)
    · exact ((congrFun (placed hs).2 _).trans (const _ _ (placed hs).1)).trans
        ((congrFun (placed hs').2 _).trans (const _ _ (placed hs').1)).symm
  refine ⟨fun _ => only (e := id) fun j => by simpa using wires () (σ j),
    only (e := fun s : ℕ × ℕ => ((.trash, s.1), s.2)) fun ⟨c, i⟩ => ?_⟩
  simpa [fixed, trash] using tidy () (true, c, i)

/-- The first cell is exchanged with the second local tape. -/
private def fetchOut : Site → Site := Prod.map (Equiv.swap (.loc, 1) (.work, 0)) id

open Classical in
/-- The steps on a blank machine that holds the input; then the first cell is fetched. -/
private theorem Carries.fetched [Extra] {X : Type} {T : X → Type} {C : ∀ x, Staged Unit (T x)} {β : ∀ x, Lay (T x)}
    {P : ∀ x, T x → Prop} {inp : X → BinaryTree} {rev l e S}
    (h : Carries rev l e S inp fun x => ⟨.unit, ⊤, β x, P x, C x⟩) (inj : inp.Injective) :
    Compiles (Op.ops.hardware Unit False) (trace (l ++ [swap (some 0) 1]) 0) C
      (fun a => some ((), Site.word 0 0 1 (inp a.1).prefixCode)) fun t => if P t.1 t.2 then
        some ((), (β t.1).seat (tapes [inp t.1]) t.2 ∘ fetchOut) else none := by
  have back (u : Site → Bool) : (u ∘ fetchOut) ∘ fetchOut = u := funext fun _ => by simp [fetchOut, Prod.map]
  have apart : Seats.Apart inp fun x t => (Lay.seats β P ([inp ·]) x t).map (· ∘ fetchOut) := by
    refine ⟨fun _ _ _ _ _ e e' => ?_, fun _ _ _ _ e e' => ?_⟩ <;> obtain ⟨_, hu, rfl⟩ := Option.map_eq_some_iff.1 e <;>
      obtain ⟨u', hu', same⟩ := Option.map_eq_some_iff.1 e' <;> rw [← back u', same, back] at hu'
    exacts [(Lay.apart h.tgt).key _ _ _ _ _ hu hu', (Lay.apart h.tgt).state _ _ _ _ hu hu']
  have main : Op.ops.Enacts _ _ inp _ _ _ := ((h.run id 0 fun _ => rfl).forget nofun).seq (.map
    (Keeps.takes (rev := False) (e := 1) (l := [swap (some 0) 1]) (g := last l 0) (f := fun _ => id) (by simp [Inside])
      (by simp) (Lay.apart h.tgt) apart (fun _ _ y hy => ⟨_, congrArg (Option.map _) hy, run_swap_ket ..⟩) nofun))
  have start x : Site.word 0 0 1 x.prefixCode = Lay.unit.seat (tapes [x]) () := funext fun ⟨⟨z, t⟩, i⟩ => by
    cases z
    exacts [(seat_loc ..).symm, rfl, rfl]
  have whole := (main _ _ id (fun _ => ()) fun _ _ e => inj (congrArg Prod.fst e)).seq_id
  unfold Seats.places at whole
  simpa [trace_append, start, Lay.seated, apply_ite (Option.map _)] using! whole

/-- The input is written, the circuit is executed, and the first `b` qubits of the first cell are measured. The cells
hold bits of `v`. What remains of the stream when the input has been written depends on the parameters only. -/
theorem LStg.exists_stream {T : Q.all.ι → Type} {C : ∀ j, Staged Unit (T j)} {β : ∀ j, Lay (T j)}
    {P : ∀ j, T j → Prop} {rev} (h : LStg Q rev N (fun i => S i) e (fun _ => .unit) ⊤ β P C) (hβ : ∀ j, 1 ≤ (β j).w)
    {v : ∀ j, T j → List Bool × ℕ → Bool} (tidy : Lay.Tidy Q.π β P v) {b₀ : Q.all.ι → ℕ} (hb : PBd Q.all b₀) :
    ∃ (J : Q.all.ι → Stream) (b B p : Q.all.ι → ℕ) (τ : Q.par.ι → Stream.Rest),
      PolyT Q.all (fun j => (J j).raw) ∧ PolyU Q.all b ∧ PBd Q.all B ∧ PBd Q.all p ∧ Indifferent (Eq on Q.par.inp) τ ∧
      ∀ j, b₀ j ≤ b j ∧ (J j).Fits (B j) ((N (Q.π j) + 1) * p j) ((S (Q.π j) + e (Q.π j) + 1) * p j) ∧
        ∀ {X Z : Type} {φ : X → Q.all.ι} {x : X} {o : ∀ x, T (φ x) → Z} (dec : List Bool → Z), Q.Family φ → φ x = j →
          (∀ t, P (φ x) t → dec ((List.range (b j)).map ((β (φ x)).work t 0)) = o x t) →
          (J j).RunsAfter (τ (Q.π j)) (fun l => dec ((l.drop (b j)).take (b j)))
            ⟨X, fun x => (Q.all.inp (φ x)).prefixCode, fun x => ⟨_, C (φ x), o x, v (φ x)⟩, x, True⟩ := by
  classical
  obtain ⟨m, l, hm, unf, carries⟩ := h.prog
  have ok := h.fine.ok
  obtain ⟨D, hD, wf, hw⟩ := Runs.write (Γ := Q.all) (φ := fun j => j) (y := Q.all.inp) ⟨.inp, ok.inp⟩ (t := 0)
    (T := fun _ => tapes []) (T' := fun j => tapes [Q.all.inp j]) (fun _ => rfl)
    fun _ => funext fun n => by cases n <;> rfl
  obtain ⟨longest, hl, short⟩ := ok.exists_bd ((PBd.const 2).mul ok.inp)
  obtain ⟨J, b, B, p, τ, hJ, hb', hB, hp, blind, H⟩ :=
    (unf.seq (.swap (some 0))).exists_spellsAfter ok hD (hb.max (ok.pbd hl))
  refine ⟨J, b, B, _, τ, hJ, hb', hB, ((ok.pbd hm).add (.const 4)).mul (hp.add (.const 1)), blind, fun j => ?_⟩
  have box := (carries _).box ⟨j, rfl⟩
  have keeps : Keeps (e (Q.π j)) ([gates (D j)] ++ (l (Q.π j) ++ [swap (some 0) 1])) 0 :=
    ⟨wf j, (keeps_append (l := l _)).2 ⟨box.keeps, by simpa [Inside] using one_pos.trans_le ((hβ j).trans box.tgt)⟩⟩
  obtain ⟨fits, spells⟩ := (H j).2 (e (Q.π j)) (S (Q.π j) * (m (Q.π j) + 1)) keeps
    (.cons nofun (.append (l := l _) (by simpa [Lay.unit] using box.forward) (.of_forall (by simp))))
  have factor : m (Q.π j) + 4 ≤ (m (Q.π j) + 4) * (p j + 1) := Nat.le_mul_of_pos_right _ (p j).succ_pos
  refine ⟨(le_max_left ..).trans (H j).1, fits.mono le_rfl
    ((mul_assoc ..).trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (p j).le_succ))) ?_,
    fun {X Z φ x o} dec family at_j reads => ?_⟩
  · rw [← Nat.add_max_add_right, ← Nat.add_max_add_right, max_le_iff]
    constructor <;> nlinarith
  subst at_j
  have main := Carries.fetched (C := fun x' => C (φ x')) (β := fun x' => β (φ x')) (P := fun x' => P (φ x'))
    ((carries _).pull fun x' => ⟨φ x', family.par x' x⟩) family.inj
  have erased := erased_seat (C := fun x' => C (φ x')) (o := o) (w := fun x' => Q.all.inp (φ x')) (x := x)
    (tidy.pull (fun _ => Q.π (φ x)) fun x' t occurs => ⟨φ x', t, family.par .., occurs, rfl, rfl⟩) (σ := fetchOut)
    fun _ _ => by simp [fetchOut, Equiv.swap_apply_def]
  refine spells.runsAfter keeps (defers := False) (rev := False) ⟨one_pos, fun x' k hk => ?_⟩ ?_ (by exact main) erased
    (fun t y hy k _ => ?_) fun t y hy => ?_
  · have := (Q.all.inp (φ x')).length_prefixCode
    have := family.par x' x ▸ short (φ x')
    have := (le_max_right ..).trans (H (φ x)).1
    dsimp only at *
    omega
  · refine .move (fun ⟨_, _⟩ ⟨_, _⟩ _ _ _ => rfl) ?_
    rintro _ _ _ ⟨⟩
    refine ⟨_, rfl, ?_⟩
    refine .trans ?_ ((Lay.act_seat (α := .unit) (hw (φ x)) ()).trans ?_) <;> congr <;> funext ⟨⟨z, t⟩, i⟩ <;>
      cases z <;> first | rfl | exact seat_loc .. | cases i <;> rfl
  all_goals
    simp only [Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at hy
    obtain ⟨occurs, rfl⟩ := hy
  · simp [fetchOut, Equiv.swap_apply_def, seat_loc, Site.word, strided_zero_one]
  · refine .trans (congrArg dec (List.map_congr_left fun k _ => ?_)) (reads t occurs)
    simp [fetchOut, Lay.seat, Nat.lt_of_succ_le (hβ (φ x))]

variable [∀ j, Enc (Y j)]

/-- The circuit is executed, its operations being computed one after the other; `f y` is read off the output `y`. The
operations after the writing of the input serve every input with the same parameters and depend on these only. -/
theorem CTrial.run_family {Z : Q.all.ι → Type} [∀ j, Enc (Z j)] {R : ∀ j, Trial (Y j)} (h : CTrial Q N W R)
    {f : ∀ j, Y j → Z j} {dec : ∀ j, BinaryTree → Z j} (hd : Poly (Q.on fun _ => BinaryTree) fun p => dec p.1 p.2.1)
    (de : ∀ j y, dec j (enc y) = f j y) :
    ∃ (J : Q.all.ι → Stream) (out : ∀ j, List Bool → Z j), Feas Q.all (fun _ => runAns) (fun j => (J j).run (out j)) ∧
      Sized Q.all (fun j => N (Q.π j)) (fun j => W (Q.π j)) (fun j => (J j).run (out j)) ∧
      ∃ τ : Q.par.ι → Stream.Rest, Indifferent (Eq on Q.par.inp) τ ∧
        ∀ {X : Type} {φ : X → Q.all.ι} {x : X} {o : ∀ x', (R (φ x')).T → Z (φ x)},
        Q.Family φ → (∀ t, o x t = f _ ((R (φ x)).out t)) → (J (φ x)).RunsAfter (τ (Q.π (φ x))) (out (φ x))
          ⟨X, fun x => (Q.all.inp (φ x)).prefixCode, fun x => { R (φ x) with out := o x }, x, True⟩ := by
  obtain ⟨⟨z, hz, small⟩, output, γ, -, rest, -, q, hq, h⟩ := h
  have tidy := Lay.Tidy.prod (c := fun _ t => t) (w := 1) (g := 0) (.cell output) rest fun _ _ _ => ⟨rfl, rfl⟩
  obtain ⟨J, b, B, p, τ, hJ, hb, hB, hp, blind, H⟩ :=
    LStg.exists_stream h (fun j => Nat.le_add_right ..) tidy ((PBd.const 2).mul hz)
  choose room bounded runs using H
  have fits : Sized Q.all _ _ fun j => (J j).run fun l => dec j (parse ((l.drop (b j)).take (b j))) :=
    ⟨B, hB, p, hp, fun j => Stream.asks_run (bounded j)⟩
  have hq' := (PBd.const 2).mul ((h.fine.ok.pbd hq.bd).add (.const 2))
  have size j : N (Q.π j) ≤ 2 * (q (Q.π j) + 2) * (N (Q.π j) + 1) := by nlinarith
  have space j : (q (Q.π j) + 2) * (W (Q.π j) + 1) + (q (Q.π j) + 2) * (W (Q.π j) + 1) =
      2 * (q (Q.π j) + 2) * (W (Q.π j) + 1) := by ring
  have word : Poly (Q.on fun _ => List Bool) fun x => (x.2.1.drop (b x.1)).take (b x.1) :=
    (Poly.list_take_un hb.weaken (.list_drop_un hb.weaken .var)).resize_small
      ((Small.bool (P := fun _ _ => True)).list hb.bd).weaken fun _ => ⟨List.length_take_le .., fun _ _ => trivial⟩
  refine ⟨J, _, .stream hJ (hd.atExt word.val_parse fun _ => trivial), fits.absorb hq' size fun j => (space j).le,
    τ, blind, fun {X φ x o} family same => runs (φ x) (fun l => dec _ (parse l)) family rfl fun t occurs => ?_⟩
  have short := small _ _ ⟨t, occurs, rfl⟩
  have : 2 * z (φ x) ≤ b (φ x) := room _
  exact (congrArg (dec _) (parse_pad (v := enc ((R (φ x)).out t)) (by unfold leafCount at short; omega))).trans
    ((de ..).trans (same t).symm)

/-- The circuit for the parameters `par d` is executed on the input `x d`; the register holds the parameters and the
input. -/
theorem CTrial.run_input {Γ Δ : Ctx} {N W : Γ.ι → ℕ} {X Y Z : Γ.ι → Type} [∀ i, Enc (X i)] [∀ i, Enc.Injective (X i)]
    [∀ i, Enc (Y i)] [∀ i, Enc (Z i)] {R : ∀ i, X i → Trial (Y i)}
    (h : CTrial ((QCtx.of Γ).reg X) N W fun j => R j.1 j.2.1) {f : ∀ i, Y i → Z i}
    {dec : ∀ i, BinaryTree → Z i} (hd : Poly (((QCtx.of Γ).reg X).on fun _ => BinaryTree) fun p => dec p.1.1 p.2.1)
    (de : ∀ i y, dec i (enc y) = f i y) {par : Δ.ι → Γ.ι} (le : Δ.Le Γ par) {x : ∀ d, X (par d)} (hx : Poly Δ x) :
    ∃ (J : Δ.ι → Stream) (out : ∀ d, List Bool → Z (par d)), Feas Δ (fun _ => runAns) (fun d => (J d).run (out d)) ∧
      Sized Δ (fun d => N (par d)) (fun d => W (par d)) (fun d => (J d).run (out d)) ∧
      ∃ τ, ∀ d, (J d).RunsUnder τ (out d)
        ⟨X (par d), fun x => (Γ.inp (par d) ⫶ enc x).prefixCode, fun x => (R (par d) x).map (f (par d)), x d, True⟩ :=
  have ⟨_, _, feas, ⟨_, hB, _, hp, fits⟩, τ, blind, runs⟩ := h.run_family (f := fun j => f j.1) hd fun _ => de _
  have told : Indifferent (Eq on fun d => Set.range fun x : X (par d) => (Γ.inp (par d) ⫶ enc x).prefixCode)
      fun d => τ (par d) := fun d _ same => blind _ _ (eq_of_range_prefixCode (x d) same)
  have ⟨rest, found⟩ := told.exists_comp
  have given := le.cut (P := fun _ _ => True) hx fun _ => trivial
  ⟨_, _, feas.le given, ⟨_, hB.le given, _, hp.le given, fun _ => fits _⟩, rest, fun d =>
    show (_ : Stream).RunsAfter (rest _) _ _ from found d ▸
    runs (φ := fun x => ⟨par d, x, trivial⟩) (x := x d) (o := fun x t => f _ ((R _ x).out t))
      ⟨fun _ _ => rfl, fun _ _ e => Enc.Injective.inj (cons.inj e).2⟩ fun _ => rfl⟩

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.FourSystems.Draw
import QL.LinAlg.Echelon.Reduced
import QL.Quantum.Uniform.Staged.QForms
import QL.Quantum.Uniform.Calls.GivenBy
public import QL.P01.FourSystems.Basic

/-! # The circuit of Lemma 37.10

The superpositions of Step 3 are prepared by the circuit of Lemma 32.2, for linear systems whose solutions are the
elements of `W`, the `z ∈ U` with `M_y z = f(y) / 2`, and the elements of `U`. -/

public section

namespace QL.Four

open Crypto Matrix QL.Ket QL.Sieve F2 QL.Stab
open scoped Kronecker

private theorem mem_span_iff_perpBasis {D : ℕ} {o : List (V D)} {z : V D} :
    z ∈ Submodule.span (ZMod 2) {u | u ∈ o} ↔ ∀ b ∈ perpBasis D o, b ⬝ᵥ z = 0 :=
  perpBasis_eq o ▸ Echelon.mem_span_iff_orthList

/-- PAPER. To Step 3 of the proof of Lemma 37.10: the solutions of the equations `spanEqs` are the elements of the
span. -/
theorem spanEqs_mulVec {D m : ℕ} {o : Fin m → V D} {z : V D} :
    spanEqs (List.ofFn o) *ᵥ z = 0 ↔ ∃ c : V m, ∑ i, c i • o i = z := by
  rw [← Submodule.mem_span_range_iff_exists_fun, show Set.range o = {u | u ∈ List.ofFn o} by ext; simp,
    mem_span_iff_perpBasis]
  refine ⟨fun h b hb => ?_, fun h => funext fun k => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have short : (perpBasis D (List.ofFn o)).length ≤ D := by
      simpa using (isReducedList_perpBasis (List.ofFn o)).length_le
    simpa [spanEqs, padRows, mulVec, hk] using congrFun h ⟨k, hk.trans_le short⟩
  · change (perpBasis D _).getD k 0 ⬝ᵥ z = 0
    rw [List.getD_eq_getElem?_getD]
    cases e : (perpBasis D (List.ofFn o))[k.1]? with
    | none => exact zero_dotProduct _
    | some b => exact h b (List.mem_of_getElem? e)

namespace System

variable {n n' n'' d : ℕ}

section
variable (s : System n n' n'')

/-- Equations for `U`. -/
@[expose] noncomputable def eqU (m : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) := spanEqs (List.ofFn (s.u m))

/-- Equations for the graph of `M_y : U → 𝔽₂^n''`. -/
@[expose] noncomputable def graph (m : ℕ) (y : V n) : Matrix (Fin (n + n'')) (Fin (n + n'')) (ZMod 2) :=
  graphEqs (s.u m) (s.M (s.u m) y)

/-- The linear system for the `z ∈ U` with `M_y z = f(y) / 2`: its matrix … -/
@[expose] noncomputable def eqM (m : ℕ) (y : V n) : Matrix (Fin (n + n'')) (Fin n) (ZMod 2) :=
  (s.graph m y).submatrix id (Fin.castAdd n'')

/-- … and its right-hand side. -/
@[expose] noncomputable def rhsM (m : ℕ) (y : V n) : V (n + n'') :=
  (s.graph m y).submatrix id (Fin.natAdd n) *ᵥ msb (s.f y)

end

theorem eqU_mulVec {s : System n n' n''} {m : ℕ} {z : V n} : s.eqU m *ᵥ z = 0 ↔ ∃ c : V m, s.emb c = z :=
  spanEqs_mulVec

theorem eqM_mulVec {s : System n n' n''} {m : ℕ} {y z : V n} :
    s.eqM m y *ᵥ z = s.rhsM m y ↔ ∃ c : V m, s.emb c = z ∧ s.M (s.u m) y *ᵥ c = msb (s.f y) := by
  have e : s.graph m y *ᵥ Fin.append z (msb (s.f y)) = s.eqM m y *ᵥ z + s.rhsM m y := by
    ext k; simp [eqM, rhsM, mulVec, dotProduct, Fin.sum_univ_add]
  rw [← sub_eq_zero, ZModModule.sub_eq_add, ← e, graph, graphEqs, spanEqs_mulVec]
  exact exists_congr fun c => by simp [funext_iff, Fin.forall_fin_add, emb, mulVec, dotProduct, mul_comm]

/-- The uniform superposition of the `z ∈ U` with `f(y₁ ⊕ z) = 0`; the flag qubit is set if there is no such `z`. -/
@[expose] noncomputable def shiftOp (s : System n n' n'') (m : ℕ) (y : V n) : Matrix (V n × ZMod 2) (V n × ZMod 2) ℂ :=
  if ∃ z, s.eqM m y *ᵥ z = s.rhsM m y then solOp (s.eqM m y) (s.rhsM m y) ⊗ₖ 1 else 1 ⊗ₖ flagIf True

open Classical in
/-- The circuit of Step 3 of the proof of Lemma 37.10, on the qubits of `y`, those of `z` and the flag qubit. -/
@[expose] noncomputable def op (s : System n n' n'') (d : ℕ) : Matrix (V n × V n × ZMod 2) (V n × V n × ZMod 2) ℂ :=
  if s.FullRank then
    1 ⊗ₖ ((solOp (s.eqU (n'' + d)) 0)ᴴ ⊗ₖ 1) * funMatrix (fun x => (x.1 + x.2.1, x.2)) *
      andThen (solOp s.LE s.rhs) (s.shiftOp (n'' + d))
  else 1 ⊗ₖ (1 ⊗ₖ flagIf True)

private theorem shift_involutive : Function.Involutive fun x : V n × V n × ZMod 2 => (x.1 + x.2.1, x.2) := fun x => by
  simp [add_assoc, ZModModule.add_self]

theorem isUnitary_op (s : System n n' n'') (d : ℕ) : IsUnitary (s.op d) := by
  unfold op
  split
  · refine ((IsUnitary.one.kronecker (.kronecker (isUnitary_solOp ..).adj .one)).mul
      (funMatrix_isometry shift_involutive.injective)).mul (isUnitary_andThen (isUnitary_solOp ..) fun y => ?_)
    unfold shiftOp
    split
    exacts [(isUnitary_solOp ..).kronecker .one, IsUnitary.one.kronecker (isUnitary_flagIf _)]
  · exact IsUnitary.one.kronecker (IsUnitary.one.kronecker (isUnitary_flagIf _))

private theorem card_image {s : System n n' n''} {m : ℕ} (inj : Function.Injective (s.emb (m := m))) {P : V n → Prop}
    {P' : V m → Prop} [DecidablePred P] [DecidablePred P'] (h : ∀ z, P z ↔ ∃ c, s.emb c = z ∧ P' c) :
    (Finset.univ.filter P).card = (Finset.univ.filter P').card := by
  rw [← Finset.card_image_of_injective _ inj]
  exact congrArg _ (Finset.ext fun z => by simp [h, and_comm])

open Classical in
/-- Before the last operation, the amplitude of `|y⟩|z⟩|0⟩` is `(|W| n(y))^(-1/2)` for the solutions `y` and the
`z ∈ U`, and `0` otherwise. -/
private theorem amplitude {s : System n n' n''} (h : s.FullRank) {m : ℕ} (inj : Function.Injective (s.emb (m := m)))
    (y z : V n) : (solOp s.LE s.rhs *ᵥ ket 0) (y + z) * (s.shiftOp m (y + z) *ᵥ ket 0) (z, 0) =
      if s.eqU m *ᵥ z = 0 then if s.IsSol y then ((√(s.cardW * s.count m y) : ℝ) : ℂ)⁻¹ else 0 else 0 := by
  have ex : ∃ y, s.LE *ᵥ y = s.rhs :=
    have ⟨⟨y⟩, _⟩ := Nat.card_pos_iff.1 (show 0 < s.cardW by rw [h.cardW]; positivity); ⟨_, y.2⟩
  rw [solOp_mulVec ex, shiftOp, ← Prod.mk_zero_zero, ket, ← tensorOfTwo_single]
  by_cases hz : s.eqU m *ᵥ z = 0
  swap
  · have h₂ : ¬s.eqM m (y + z) *ᵥ z = s.rhsM m (y + z) := fun e =>
      hz (eqU_mulVec.2 ((eqM_mulVec.1 e).imp fun _ => And.left))
    rw [ite_eq_right hz]
    split_ifs with h₁
    · simp [kronecker_mulVec_tensorOfTwo, solOp_mulVec h₁, tensorOfTwo_apply, uniformOn, Pi.single_apply, h₂]
    · simp [kronecker_mulVec_tensorOfTwo, tensorOfTwo_apply, flagIf, funMatrix_apply]
  rw [ite_eq_left hz]
  obtain ⟨c, rfl⟩ := eqU_mulVec.1 hz
  have back : y + s.emb c + s.emb c = y := congrArg Prod.fst (shift_involutive (y, s.emb c, 0))
  by_cases hy : s.LE *ᵥ (y + s.emb c) = s.rhs
  · have iff := f_add_emb_eq_zero_iff (m := m) hy
    have sol : s.IsSol y ↔ s.eqM m (y + s.emb c) *ᵥ s.emb c = s.rhsM m (y + s.emb c) := by
      simp only [eqM_mulVec, inj.eq_iff, exists_eq_left]
      rw [← iff, back]
      exact and_iff_right (s.mem_W_iff.1 (by simpa [mulVec_add, LE_mulVec_emb] using hy)).1
    have count :
        s.count m y = (Finset.univ.filter fun z => s.eqM m (y + s.emb c) *ᵥ z = s.rhsM m (y + s.emb c)).card := by
      rw [← count_add_emb y c, card_image inj fun _ => eqM_mulVec]
      simp only [System.count, iff, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [sol, count]
    split_ifs with h₁ h₂ h₂
    · simp [kronecker_mulVec_tensorOfTwo, solOp_mulVec h₁, tensorOfTwo_apply, uniformOn, Pi.single_apply, hy, h₂, cardW,
        Fintype.card_subtype, mul_comm]
    · simp [kronecker_mulVec_tensorOfTwo, solOp_mulVec h₁, tensorOfTwo_apply, uniformOn, Pi.single_apply, h₂]
    · exact absurd ⟨_, h₂⟩ h₁
    · simp [kronecker_mulVec_tensorOfTwo, tensorOfTwo_apply, flagIf, funMatrix_apply]
  · rw [ite_eq_right (c := s.IsSol y) fun e =>
      hy (by simpa [mulVec_add, LE_mulVec_emb] using s.mem_W_iff.2 ⟨e.1, by rw [e.2]; rfl⟩)]
    simp [uniformOn, Pi.single_apply, hy]

/-- The state in Lemma 37.10 (`Four.system`). -/
theorem flagged_op (s : System n n' n'') (hn : n' + n'' + (n'' + 1) * (n'' + d) ≤ n) :
    Flagged (s.op d *ᵥ ket 0) fun y => √(s.r d y) := by
  classical
  refine flagged_iff.2 fun y c => ?_
  rw [op, ← Prod.mk_zero_zero, ket, ← tensorOfTwo_single]
  by_cases h : s.FullRank
  · have inj : Function.Injective (s.emb (m := n'' + d)) := (linearIndependent_u hn).fintypeLinearCombination_injective
    have last (A : Matrix (V n) (V n) ℂ) (v : V n × V n × ZMod 2 → ℂ) :
        ((1 ⊗ₖ (A ⊗ₖ 1) : Matrix (V n × _ × ZMod 2) _ ℂ) *ᵥ v) (y, c, 0) = (A *ᵥ fun z => v (y, z, 0)) c := by
      simp [mulVec, dotProduct, Fintype.sum_prod_type, one_apply]
    have card : (Finset.univ.filter fun z => s.eqU (n'' + d) *ᵥ z = 0).card = 2 ^ (n'' + d) :=
      (card_image inj (P' := fun _ => True) fun _ => by simp [eqU_mulVec]).trans (by simp)
    have const (α : ℂ) : (fun z => if s.eqU (n'' + d) *ᵥ z = 0 then α else 0) =
        (α * (√(2 ^ (n'' + d)) : ℝ)) • solOp (s.eqU (n'' + d)) 0 *ᵥ ket 0 := by
      have : ((√(2 ^ (n'' + d)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
      rw [solOp_mulVec ⟨0, mulVec_zero _⟩]
      ext z
      simp [uniformOn, Pi.single_apply, card, this]
    have inv := (shift_involutive (n := n)).leftInverse
    rw [ite_eq_left h, ← mulVec_mulVec, ← mulVec_mulVec, last, andThen_mulVec, funMatrix_mulVec inv inv]
    simp only [amplitude h inj]
    rw [const (ite ..), mulVec_smul, mulVec_mulVec, isUnitary_solOp, one_mulVec]
    by_cases hy : s.IsSol y <;> simp [r, h, hy, Pi.single_apply, div_eq_inv_mul]
  · simp [r, h, kronecker_mulVec_tensorOfTwo, tensorOfTwo_apply, ← Prod.mk_zero_zero, ← tensorOfTwo_single, flagIf,
      funMatrix_apply]

end System

/-! ## The operator of the circuit -/

open Staged
variable {n n' n'' d : ℕ} {A B : Type}

@[simp] theorem mat_flag (C : Prop) : (flag C).mat = flagIf C := by
  rw [flag, mat_writes, flagIf]

@[simp] theorem mat_andThen [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Enc A] (C : Staged A A)
    (D : A → Staged B B) : (C.andThen D).mat = andThen C.mat fun a => (D a).mat := by
  rw [Staged.andThen, mat_seq, mat_seq_released, mat_onFst_const, mat_seq_clean, mat_onSnd, andThen]

theorem flagIf_false : flagIf False = 1 := by simp [flagIf]

theorem andThen_one [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    andThen (1 : Matrix A A ℂ) (fun _ => (1 : Matrix B B ℂ)) = 1 := by
  ext
  simp [andThen, Ket.ctl, one_apply, Prod.ext_iff, ite_and]

/-- Step 2 of the proof of Lemma 37.10, in rounds. -/
private theorem System.yields_choose (s : System n n' n'') (m : ℕ) :
    (choose s.LE s.E m).Yields (picks s.LE s.E m) :=
  map_range_eq_picks m ▸ .appending (fun k => (map_range_eq_picks k).symm ▸ .given (.value _)) m

/-- The circuit of Lemma 37.10. -/
theorem System.mat_circuit (C : Prop) [Decidable C] (s : System n n' n'') :
    (s.circuit C d).mat = if C then s.op d else 1 := by
  classical
  have basis : (fun i : Fin (n'' + d) => (picks s.LE s.E (n'' + d)).getD i 0) = s.u (n'' + d) := rfl
  simp only [circuit, mat_given, (s.yields_choose _).mat_givenBy, basis, decide_eq_true_eq, shiftMatrix_eq,
    ← FullRank.eq_1, ← graph.eq_1, ← eqM.eq_1, ← rhsM.eq_1, ← eqU.eq_1, mat_seq, mat_onSnd_const, mat_onFst_const,
    mat_andThen, mat_tensor, mat_tidy, mat_writes, mat_adj, mat_solveIf, mat_flag, op]
  by_cases run : C <;> by_cases rank : s.FullRank
  · have shift y : (if ∃ z, s.eqM (n'' + d) y *ᵥ z = s.rhsM (n'' + d) y then
        solOp (s.eqM (n'' + d) y) (s.rhsM (n'' + d) y) else 1) ⊗ₖ
          flagIf (¬∃ z, s.eqM (n'' + d) y *ᵥ z = s.rhsM (n'' + d) y) = s.shiftOp (n'' + d) y := by
      unfold shiftOp
      split <;> simp [flagIf_false, *]
    simp [run, rank, flagIf_false, ← funext shift, -not_exists]
  all_goals simp [run, rank, flagIf_false, andThen_one]

end QL.Four

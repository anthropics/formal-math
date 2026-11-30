/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Stab.Conversion.Rules
import QL.LinAlg.Field.Rank
import QL.Data.Matrix.F2
import QL.Data.Matrix.Basic
import QL.Quantum.Uniform.Staged.QAll
import QL.Quantum.Stages.Rules.Forms
import QL.Quantum.Uniform.Staged.Hadamard
import QL.LinAlg.Echelon.Reduced
import QL.LinAlg.Field.RowOperations

/-! # The superposition of the solutions of a linear system over `𝔽₂` (Lemma 32.2)

The operation reads the echelon form `[R | b'] = P [A | b]` of the system `A y = b`: Hadamard gates on the unknowns
whose columns have no pivot; then the other unknowns from the equations of `R y = b'`. The circuit is `solveIf`. -/

public section

namespace QL

open Crypto Crypto.Quantum Matrix Ket Sieve F2

namespace Stab

variable {m w : ℕ}

namespace RowForm

/-- `R y = b'` is the echelon form of the system `A y = b`. -/
structure IsFormOf (E : Sys m w) (A : Matrix (Fin m) (Fin w) (ZMod 2)) (b : V m) : Prop where
  reduced : E.1.IsReducedRowEchelon
  rowOps : ∃ P : Matrix (Fin m) (Fin m) (ZMod 2), IsUnit P ∧ E = (P * A, P *ᵥ b)

open Classical in
/-- The operation of the proof of 32.2, between the computation of the echelon form and its inverse. -/
@[expose] noncomputable def echelonOp (E : Sys m w) : Matrix (V w) (V w) ℂ :=
  funMatrix (fun x => x + values E x) * piKron fun c => if ¬HasPivot E.1 c then had else 1

variable {R A : Matrix (Fin m) (Fin w) (ZMod 2)} {b β : V m} {E : Sys m w} {p : V w} {i : Fin m} {c : Fin w}

/-- The columns of a matrix in reduced echelon form, without the last one, form such a matrix. -/
private theorem reduced_castSucc {M : Matrix (Fin m) (Fin (w + 1)) (ZMod 2)} (h : M.IsReducedRowEchelon) :
    (M.submatrix id Fin.castSucc).IsReducedRowEchelon := by
  have before {i} {c : Fin w} (hc : ∀ j < c, M i j.castSucc = 0) : ∀ j < c.castSucc, M i j = 0 := fun j hj => by
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hj)
    exact hc j hj
  have lead {i c} (hc : (M.submatrix id Fin.castSucc).IsLeadingEntry i c) : M.IsLeadingEntry i c.castSucc :=
    ⟨before hc.1, hc.2⟩
  exact ⟨fun _ _ lt _ hj => h.isRowEchelon lt (before hj), fun _ _ hc => h.eq_one (lead hc),
    fun _ _ _ lt hc => h.eq_zero lt (lead hc)⟩

/-- Proof of 32.2: the echelon form of the augmented matrix is the echelon form of the system. -/
theorem isFormOf_echelon (A : Matrix (Fin m) (Fin w) (ZMod 2)) (b : V m) : IsFormOf (echelon A b) A b := by
  obtain ⟨P, e : P.1 * augment A b = echelonForm (augment A b)⟩ :=
    rowEquivalent_of_span_eq (A := augment A b) (span_echelonForm _)
  refine ⟨reduced_castSucc (isReducedRowEchelon_echelonForm _), P, P.isUnit, ?_⟩
  rw [echelon, ← e]
  ext <;> simp [mul_apply, augment, mulVec, dotProduct]

private theorem place_apply (hR : R.IsReducedRowEchelon) (h : R.IsLeadingEntry i c) : place R β c = β i := by
  rw [place, mulVec, dotProduct, Fintype.sum_eq_single i fun k ne => ?_]
  · simp [h]
  · simp [show ¬R.IsLeadingEntry k c from fun hk => hk.2 (hR.eq_zero_of_ne_of_isLeadingEntry ne h)]

private theorem place_of_not (h : ¬HasPivot R c) : place R β c = 0 := by
  simp [place, mulVec, dotProduct, show ∀ i, ¬R.IsLeadingEntry i c from fun i e => h ⟨i, e⟩]

/-- The equation `i` contains just one unknown with a pivot. -/
private theorem mulVec_pivot (hR : R.IsReducedRowEchelon) (hp : ∀ c, ¬HasPivot R c → p c = 0)
    (h : R.IsLeadingEntry i c) : (R *ᵥ p) i = p c := by
  rw [mulVec, dotProduct, Fintype.sum_eq_single c fun l ne => ?_, hR.eq_one h, one_mul]
  by_cases hl : HasPivot R l
  · obtain ⟨k, hk⟩ := hl
    rw [hR.eq_zero_of_ne_of_isLeadingEntry (by rintro rfl; exact ne (hk.unique h)) hk, zero_mul]
  · rw [hp l hl, mul_zero]

/-- The values are read from the unknowns without a pivot and written to the others. -/
theorem add_values_involutive (E : Sys m w) : Function.Involutive fun x => x + values E x := fun x => by
  classical
  have same : rowValue E (x + values E x) = rowValue E x := funext fun i =>
    congrArg (_ + ·) (Finset.sum_congr rfl fun c hc => by simp [values, place_of_not (Finset.mem_filter.1 hc).2])
  have again : values E (x + values E x) = values E x := congrArg (place E.1) same
  ext c
  simp [again, add_assoc, CharTwo.add_self_eq_zero]

theorem isUnitary_echelonOp (E : Sys m w) : IsUnitary (echelonOp E) :=
  IsUnitary.mul (funMatrix_isometry (add_values_involutive E).injective)
    (isUnitary_piKron fun _ => by split; exacts [isUnitary_had, .one])

/-- The unknown with the pivot of the row `i` has the right value if and only if the equation `i` holds. -/
private theorem add_values_apply (hR : E.1.IsReducedRowEchelon) (h : E.1.IsLeadingEntry i c) (y : V w) :
    (y + values E y) c = (E.1 *ᵥ y) i + E.2 i := by
  classical
  let bound : V w := fun l => if HasPivot E.1 l then y l else 0
  have split : (E.1 *ᵥ y) i = (E.1 *ᵥ bound) i + ∑ l with ¬HasPivot E.1 l, E.1 i l * y l := by
    simp only [mulVec, dotProduct, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by by_cases hl : HasPivot E.1 l <;> simp [bound, hl]
  have pivot : (E.1 *ᵥ bound) i = y c :=
    (mulVec_pivot hR (fun _ hl => ite_eq_right hl) h).trans (ite_eq_left ⟨i, h⟩)
  rw [Pi.add_apply, values, place_apply hR h, rowValue, split, pivot]
  ring

namespace IsFormOf

variable (h : IsFormOf E A b)
include h

/-- Row operations do not change the solutions. -/
theorem mulVec_eq_iff {y : V w} : E.1 *ᵥ y = E.2 ↔ A *ᵥ y = b := by
  obtain ⟨P, hP, rfl⟩ := h.rowOps
  rw [← mulVec_mulVec, (mulVec_injective_of_isUnit hP).eq_iff]

/-- For a solvable system the solutions are the vectors whose unknowns with a pivot have the right values. -/
private theorem forall_pivot_iff (sol : ∃ y, A *ᵥ y = b) (y : V w) :
    (∀ c, HasPivot E.1 c → (y + values E y) c = 0) ↔ A *ᵥ y = b := by
  rw [← h.mulVec_eq_iff]
  refine ⟨fun all => funext fun i => ?_, fun e c ⟨i, hi⟩ => ?_⟩
  · by_cases zero : E.1 i = 0
    · obtain ⟨y₀, hy₀⟩ := sol
      simp [← h.mulVec_eq_iff.2 hy₀, mulVec, zero]
    · obtain ⟨c, hc⟩ := row_ne_zero_iff_exists_isLeadingEntry.1 zero
      exact CharTwo.add_eq_zero.1 ((add_values_apply h.reduced hc y).symm.trans (all c ⟨i, hc⟩))
  · rw [add_values_apply h.reduced hi, e, CharTwo.add_self_eq_zero]

open Classical in
/-- All solutions have the same amplitude, and the other vectors have none. -/
private theorem exists_amplitude (sol : ∃ y, A *ᵥ y = b) :
    ∃ a : ℝ, 0 < a ∧ echelonOp E *ᵥ ket 0 = fun y => if A *ᵥ y = b then (a : ℂ) else 0 := by
  refine ⟨∏ c, if ¬HasPivot E.1 c then (√2)⁻¹ else 1, Finset.prod_pos fun c _ => by split <;> positivity,
    funext fun y => ?_⟩
  have inv := add_values_involutive E
  rw [echelonOp, ← mulVec_mulVec, funMatrix_mulVec inv.leftInverse inv.leftInverse, mulVec_single_one,
    if_congr (h.forall_pivot_iff sol y).symm rfl rfl]
  change ∏ c, (if ¬HasPivot E.1 c then had else 1) ((y + values E y) c) 0 = _
  split_ifs with all
  · push_cast
    exact Finset.prod_congr rfl fun c _ => by by_cases hc : HasPivot E.1 c <;> simp_all [had, one_apply]
  · obtain ⟨c, hc, ne⟩ := by simpa only [not_forall] using all
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp_all [one_apply])

/-- Proof of 32.2: the operation prepares the uniform superposition of the solutions. -/
theorem echelonOp_mulVec (sol : ∃ y, A *ᵥ y = b) : echelonOp E *ᵥ ket 0 = uniformOn {y | A *ᵥ y = b} := by
  obtain ⟨a, ha, e⟩ := h.exists_amplitude sol
  have unit := nsq_mulVec_of_isometry _ (isUnitary_echelonOp E) (ket 0)
  have card : ((Finset.univ.filter fun y => A *ᵥ y = b).card : ℝ) = a⁻¹ ^ 2 := by
    rw [nsq_ket] at unit
    simp only [e, nsq, apply_ite, ite_pow] at unit
    simp [Finset.sum_ite] at unit
    field_simp
    linarith
  ext y
  simp [e, uniformOn, card, Real.sqrt_sq ha.le, Pi.single_apply]

end IsFormOf

end RowForm

open RowForm

/-- The operation of Lemma 32.2 for the system `A y = b`. -/
@[expose] noncomputable def solOp (A : Matrix (Fin m) (Fin w) (ZMod 2)) (b : V m) : Matrix (V w) (V w) ℂ :=
  echelonOp (echelon A b)

end Stab

/-! ## The circuit -/

theorem Poly.perpBasis_list {Γ : Ctx} {w : Γ.ι → ℕ} {o : ∀ i, List (V (w i))} (hw : PolyU Γ w) (ho : Poly Γ o) :
    Poly Γ fun i => perpBasis (w i) (o i) := (orthList hw ho).congr fun _ => (perpBasis_eq _).symm

namespace Stab.RowForm

variable {Γ : Ctx} {m w : Γ.ι → ℕ} (hm : PolyU Γ m) (hw : PolyU Γ w)
include hm hw

private theorem poly_form {A : ∀ i, Matrix (Fin (m i)) (Fin (w i)) (ZMod 2)} (hA : Poly Γ A) :
    Poly Γ fun i => echelonForm (A i) :=
  (Poly.orthList hw (.orthList hw (.ofFn_fun hA.rows))).share fun rows =>
    (Poly.lam (.fin hm.weaken) (rows.weaken.list_getD Poly.var.fin_val
      (Poly.pi_zero (.fin hw) (.const _)).weaken⁺)).matrix_of.congr fun _ => (echelonForm_eq _).symm

/-- The echelon form is computed in polynomial time. -/
theorem poly_echelon {A : ∀ i, Matrix (Fin (m i)) (Fin (w i)) (ZMod 2)} {b : ∀ i, V (m i)} (hA : Poly Γ A)
    (hb : Poly Γ b) : Poly Γ fun i => echelon (A i) (b i) :=
  have h : Poly Γ fun i => echelonForm (augment (A i) (b i)) := poly_form hm hw.un_succ (Poly.fun_map₂
    (φ := fun _ r a => Fin.snoc (α := fun _ => ZMod 2) r a) hA.rows hb (Poly.var.fst.fin_snoc Poly.var.snd)).matrix_of
  h.share fun h =>
    (Poly.submatrix_cols (.fin hw.weaken) h Poly.var.fin_castSucc).mk (h.col (.fin_last hw.toPoly.weaken))

omit hm in
private theorem poly_lead {R : ∀ i, Matrix (Fin (m i)) (Fin (w i)) (ZMod 2)} {r : ∀ i, Fin (m i)} {c : ∀ i, Fin (w i)}
    (hR : Poly Γ R) (hr : Poly Γ r) (hc : Poly Γ c) : Poly Γ fun i => (R i).IsLeadingEntry (r i) (c i) := by
  simp only [IsLeadingEntry]
  poly

/-- The bit that indicates that a column has a pivot. -/
private theorem poly_hasPivot {R : ∀ i, Matrix (Fin (m i)) (Fin (w i)) (ZMod 2)} {c : ∀ i, Fin (w i)}
    (hR : Poly Γ R) (hc : Poly Γ c) : Poly Γ fun i => HasPivot (R i) (c i) := by poly [poly_lead, HasPivot]

private theorem poly_values {E : ∀ i, Sys (m i) (w i)} {x : ∀ i, V (w i)} (hE : Poly Γ E) (hx : Poly Γ x) :
    Poly Γ fun i => values (E i) (x i) := by
  classical
  have hx' : Poly Γ fun i c => if ¬HasPivot (E i).1 c then x i c else 0 := .lam (.fin hw)
    (.ite' (poly_hasPivot hm.weaken hw.weaken hE.fst.weaken .var).not (hx.weaken.app .var).bit_small (.const 0))
  have row : Poly Γ fun i => rowValue (E i) (x i) := ((hE.snd.pi_add (.mulVec (.const 1) hE.fst hx')
    (Poly.var.fst.bit_small.zmod_add Poly.var.snd.bit_small)).resize_small (Small.bits hm.bd) fun _ => trivial).congr
    fun i => by ext k; simp [rowValue, mulVec, dotProduct, Finset.sum_filter]
  exact .mulVec (.const 1) (.matrix_ext (.fin hw) (.fin hm)
    (.ite' (poly_lead hw.weaken hE.fst.weaken Poly.var.snd Poly.var.fst) (.const 1) (.const 0))) row

end Stab.RowForm

namespace Stab

open Staged RowForm

theorem mat_solveIf {m w : ℕ} (C : Prop) [Decidable C] (A : Matrix (Fin m) (Fin w) (ZMod 2)) (b : V m) :
    (solveIf C A b).mat = if C then solOp A b else 1 := by
  by_cases h : C
  · simp only [solveIf, mat_given, mat_seq, mat_each, mat_tidy, mat_writes, mat_hadamardIf, h, ite_true, solOp,
      echelonOp]
    exact congrArg (_ * piKron ·) (funext fun c => by by_cases pivot : HasPivot (echelon A b).1 c <;> simp [pivot, h])
  · simp only [solveIf, mat_given, mat_seq, mat_each, mat_tidy, mat_writes, mat_hadamardIf, h, false_and, ite_false,
      decide_false, Bool.false_eq_true]
    rw [funMatrix_id, Matrix.one_mul]
    exact piKron_one

@[simp] theorem mat_solve {m w : ℕ} (A : Matrix (Fin m) (Fin w) (ZMod 2)) (b : V m) : (solve A b).mat = solOp A b :=
  mat_solveIf True A b

/-- The circuit of Lemma 32.2; `Iso.SolutionsCircuit` is read off it. The system is a part of the input, hence may be
the content of a register; the circuit may be applied under a control `C`. -/
theorem stg_solveIf [Extra] [Extra.Had] {Q : QCtx} {rev : Prop} {m w : Q.par.ι → ℕ} (hQ : Q.Ok) (hm : PolyU Q.par m)
    (hw : PolyU Q.par w) {C : Q.all.ι → Prop} {A : ∀ j, Matrix (Fin (m (Q.π j))) (Fin (w (Q.π j))) (ZMod 2)}
    {b : ∀ j, V (m (Q.π j))} (hC : Poly Q.all C) (hA : Poly Q.all A) (hb : Poly Q.all b) :
    QStg Q rev ⊤ ⊤ fun j => solveIf (C j) (A j) (b j) := by
  classical
  have form := poly_echelon (hQ.poly hm) (hQ.poly hw) hA hb
  refine .given hQ (by staged) (by staged) form (.seq (P' := ⊤) ?_ (.tidy <| .writes ?_ [] fun _ _ _ => rfl))
  · have rows : PolyU Q.all _ := hQ.poly hm
    have small := form.small
    clear form
    staged [poly_hasPivot, QStg.hadamardIf]
  · refine .involution (hQ.ext form.small) (by staged)
      (.ite' hC.weaken⁺ (Poly.var.pi_add (poly_values (hQ.poly hm).weaken⁺ (hQ.poly hw).weaken⁺
        Poly.var.weaken .var) (Poly.var.fst.bit_small.zmod_add Poly.var.snd.bit_small)) .var) fun p x => ?_
    by_cases h : C p.1 <;> simp only [h, ite_true, ite_false]
    exact add_values_involutive p.2.1 x

theorem isUnitary_solOp {m w : ℕ} (A : Matrix (Fin m) (Fin w) (ZMod 2)) (b : V m) : IsUnitary (solOp A b) :=
  isUnitary_echelonOp _

theorem solOp_mulVec {m w : ℕ} {A : Matrix (Fin m) (Fin w) (ZMod 2)} {b : V m} (h : ∃ y, A *ᵥ y = b) :
    solOp A b *ᵥ ket 0 = uniformOn {y | A *ᵥ y = b} :=
  (isFormOf_echelon A b).echelonOp_mulVec h

end Stab

end QL

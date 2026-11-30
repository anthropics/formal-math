/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Form.Schmidt
public import QL.LinAlg.Gram.Coordinates

/-! # The Gram-Schmidt data of a Gram matrix are those of the vectors -/

public section

namespace LinearMap.BilinForm

open QL Submodule Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V} {r : ℕ} {y : V}

/-- The projections of `v_1, …` orthogonally to `v_0`. -/
private def tail (B : LinearMap.BilinForm K V) (v : Fin (r + 1) → V) (j : Fin r) : V :=
  v j.succ - (B (v j.succ) (v 0) / B (v 0) (v 0)) • v 0

private theorem gramSchmidt_zero (v : Fin (r + 1) → V) : B.gramSchmidt v 0 = v 0 := by
  rw [gramSchmidt_eq, Finset.sum_eq_zero (by simp), sub_zero]

private theorem gramSchmidt_mem (v : Fin r → V) (i) : B.gramSchmidt v i ∈ span K (Set.range v) :=
  Set.image_univ (f := v) ▸ (span_gramSchmidt v isLowerSet_univ).le (subset_span ⟨i, trivial, rfl⟩)

section
variable (symm : ∀ x y, B x y = B y x)
include symm

private theorem head_eq_zero {v : Fin (r + 1) → V} (ne : B (v 0) (v 0) ≠ 0) (hy : y ∈ span K (Set.range (tail B v))) :
    B (v 0) y = 0 := by
  refine (span_le (p := ker (B (v 0)))).2 (Set.range_subset_iff.2 fun j => ?_) hy
  rw [SetLike.mem_coe, mem_ker, tail, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ne, symm, sub_self]

/-- A vector of the span of the projections does not see the component along `v_0`. -/
private theorem apply_tail (v : Fin (r + 1) → V) (i : Fin r) (hy : y ∈ span K (Set.range (tail B v))) :
    B (tail B v i) y = B (v i.succ) y := by
  rw [tail, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_self]
  by_cases isotropic : B (v 0) (v 0) = 0
  · rw [isotropic, div_zero, zero_mul]
  · rw [head_eq_zero symm isotropic hy, mul_zero]

private theorem gramSchmidt_succ (v : Fin (r + 1) → V) (i : Fin r) :
    B.gramSchmidt v i.succ = B.gramSchmidt (tail B v) i := by
  induction i using WellFoundedLT.induction with | ind i ih => ?_
  have sum_Iio_succ (f : Fin (r + 1) → V) : ∑ j ∈ Finset.Iio i.succ, f j = f 0 + ∑ j ∈ Finset.Iio i, f j.succ := by
    simp [← Finset.filter_gt_eq_Iio, Finset.sum_filter, Fin.sum_univ_succ]
  rw [gramSchmidt_eq v, gramSchmidt_eq _ i, sum_Iio_succ, gramSchmidt_zero, ← sub_sub]
  refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
  rw [ih j (Finset.mem_Iio.1 hj), apply_tail symm v i (gramSchmidt_mem _ j)]

private theorem gramOn_tail (v : Fin (r + 1) → V) : gramOn B (tail B v) = schur (gramOn B v) := by
  ext i j
  rw [gramOn_apply, apply_tail symm v i (subset_span ⟨j, rfl⟩), tail, map_sub, map_smul, symm (v j.succ)]
  simp only [schur, gramOn_apply, Matrix.of_apply, smul_eq_mul]
  ring

/-- `‖ṽ_i‖²` from the Gram matrix. -/
theorem apply_gramSchmidt_self : ∀ {r : ℕ} (v : Fin r → V) (i : Fin r),
    B (B.gramSchmidt v i) (B.gramSchmidt v i) = gsSq (gramOn B v) i
  | 0, _, i => i.elim0
  | _ + 1, v, i => by
    cases i using Fin.cases with
    | zero => rw [gramSchmidt_zero]; rfl
    | succ i => rw [gramSchmidt_succ symm, apply_gramSchmidt_self, gramOn_tail symm, gsSq_succ]

/-- The Gram-Schmidt coefficients from the Gram matrix. -/
theorem apply_gramSchmidt_div : ∀ {r : ℕ} (v : Fin r → V) {i j : Fin r}, j < i →
    B (v i) (B.gramSchmidt v j) / B (B.gramSchmidt v j) (B.gramSchmidt v j) = gsMu (gramOn B v) i j
  | 0, _, i, _, _ => i.elim0
  | _ + 1, v, i, j, lt => by
    obtain ⟨i, rfl⟩ := i.eq_succ_of_ne_zero (ne_zero_of_lt lt)
    cases j using Fin.cases with
    | zero => rw [gramSchmidt_zero]; rfl
    | succ j =>
      rw [gramSchmidt_succ symm, ← apply_tail symm v i (gramSchmidt_mem _ j),
        apply_gramSchmidt_div _ (Fin.succ_lt_succ_iff.1 lt), gramOn_tail symm, gsMu_succ_succ]

/-- The family in terms of its Gram-Schmidt vectors. -/
theorem comb_gramSchmidt (v : Fin r → V) : (ldlU (gramOn B v))ᵀ.comb (B.gramSchmidt v) = v := by
  ext l
  have coeff (a) : gsMu (gramOn B v) l a = if a ∈ Finset.Iio l then
      B (v l) (B.gramSchmidt v a) / B (B.gramSchmidt v a) (B.gramSchmidt v a) else 0 := by
    rcases lt_or_ge a l with h | h
    · simp [h, apply_gramSchmidt_div symm v h]
    · simp [h.not_gt, gsMu_eq_zero _ h]
  simpa [ldlU_eq, comb_apply, add_smul, Finset.sum_add_distrib, one_apply, coeff, ite_smul, -Finset.mem_Iio,
    ← eq_sub_iff_add_eq] using gramSchmidt_eq v l

/-- The Gram-Schmidt vectors in terms of the family. -/
theorem gramSchmidt_eq_comb (v : Fin r → V) : B.gramSchmidt v = (ldlU (gramOn B v))⁻¹ᵀ.comb v := by
  conv_rhs => rw [transpose_nonsing_inv]; arg 2; rw [← comb_gramSchmidt symm v]
  rw [inv_comb_comb (by simp)]

theorem gramSchmidt_eq_sum (v : Fin r → V) (j : Fin r) : B.gramSchmidt v j = ∑ l, gsCoef (gramOn B v) j l • v l :=
  congrFun (gramSchmidt_eq_comb symm v) j

theorem isGramSchmidt_of_gsSq_ne_zero {v : Fin r → V} (ne : ∀ i, gsSq (gramOn B v) i ≠ 0) :
    IsGramSchmidt B v (B.gramSchmidt v) :=
  isGramSchmidt_of_symm symm fun i zero => (ne i ((apply_gramSchmidt_self symm v i).symm.trans zero)).elim

end

theorem gsSq_gramOn_ne_zero (hB : IsAnisotropic B) {v : Fin r → V} (hv : LinearIndependent K v) (i) :
    gsSq (gramOn B v) i ≠ 0 := fun zero =>
  hv.notMem_span_image (s := Set.Iio i) (lt_irrefl i) (((isGramSchmidt_gramSchmidt hB v).eq_zero_iff hB).1
    (hB.eq_zero _ ((apply_gramSchmidt_self hB.symm v i).trans zero)))

end LinearMap.BilinForm

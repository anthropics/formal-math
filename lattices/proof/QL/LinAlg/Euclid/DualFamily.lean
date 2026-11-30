/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Euclid.Schmidt
import QL.LinAlg.Euclid.Norm
import QL.LinAlg.Euclid.Numbers
import QL.LinAlg.Gram.Reversed

/-! # The dual family of independent vectors in a Euclidean space -/

public section

namespace QL.Euclid

open Matrix Submodule InnerProductSpace
open LinearMap.BilinForm (apply_dualFamily dualFamily_mem gramOn_dualFamily sum_smul_dualFamily)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ} {v b : Fin k → E}

section
variable (hv : LinearIndependent ℝ v)
include hv

theorem inner_dualFamily (j i : Fin k) : ⟪dualFamily v j, v i⟫_ℝ = if i = j then 1 else 0 :=
  (apply_dualFamily (isAnisotropic_innerₗ.isUnit_gramOn hv) j i).trans (if_congr eq_comm rfl rfl)

/-- For independent `v`, the Gram matrix of the dual family is the inverse of that of `v`. -/
theorem gram_dualFamily : gram ℝ (dualFamily v) = (gram ℝ v)⁻¹ :=
  gramOn_dualFamily (isAnisotropic_innerₗ.isUnit_gramOn hv) isInner_innerₗ.symm

/-- For independent `v`, an `x` in its real span has coordinates `⟪x, v j⟫` in the dual family. -/
theorem eq_sum_inner_smul_dualFamily {x : E} (hx : x ∈ Submodule.span ℝ (Set.range v)) :
    x = ∑ j, ⟪x, v j⟫_ℝ • dualFamily v j := (sum_smul_dualFamily (isAnisotropic_innerₗ.isUnit_gramOn hv) hx).symm

end

/-- The Gram-Schmidt vectors of the reversed dual basis. -/
theorem gramSchmidtVector_dualFamily_rev (hb : LinearIndependent ℝ b) (i) :
    gramSchmidt ℝ (dualFamily b ∘ Fin.rev) i = (‖gramSchmidt ℝ b i.rev‖ ^ 2)⁻¹ • gramSchmidt ℝ b i.rev := by
  rw [← gsSq_gram, ← gramSchmidt_innerₗ, ← gramSchmidt_innerₗ]
  exact LinearMap.BilinForm.gramSchmidt_dualFamily_rev isAnisotropic_innerₗ hb i

/-- P02 Fact 2.1 (g): the last vector of the dual basis. -/
theorem dualFamily_last {b : Fin (k + 1) → E} (hb : LinearIndependent ℝ b) :
    dualFamily b (.last k) = (‖gramSchmidt ℝ b (.last k)‖ ^ 2)⁻¹ • gramSchmidt ℝ b (.last k) :=
  eq_inv_smul_gramSchmidtVector (by simpa [← Fin.top_eq_last] using dualFamily_mem (innerₗ E) b ⊤)
    (fun j lt => by rw [real_inner_comm, inner_dualFamily hb, ite_eq_right lt.ne])
    (by rw [real_inner_comm, inner_dualFamily hb, ite_eq_left rfl])

/-- PAPER. P04 Section 2.1; P02 Fact 2.1 (g): the Gram-Schmidt norms of the reversed dual basis. -/
theorem norm_gs_dualFamily_rev (hb : LinearIndependent ℝ b) (i) :
    ‖gramSchmidt ℝ (dualFamily b ∘ Fin.rev) i‖ = ‖gramSchmidt ℝ b i.rev‖⁻¹ := by
  rw [gramSchmidtVector_dualFamily_rev hb, norm_inv_sq_smul]

end QL.Euclid

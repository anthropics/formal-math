/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.HermitianLattices
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Probability.Distributions.Uniform
public import PaperDetails.Common.NumberField

/-! # Matrices at a place and the normalized trace, beyond `PaperDefs/P01/Hermitian` (paper 1) -/

@[expose] public section

namespace QL

open NumberField Module Matrix

section

variable {E K 𝕜 : Type} [Field E] [Field K] [RCLike 𝕜] {ι κ : Type}

/-- The conjugate transpose at the conjugate place is the transpose. -/
theorem map_star_conjTranspose (v : Place E 𝕜) (A : Matrix ι κ E) : (A.map ⇑(star v))ᴴ = (A.map v)ᵀ :=
  Matrix.ext fun _ _ => star_star _

/-- An injective matrix over `E` stays injective at a place. -/
theorem injective_map_mulVec [Fintype ι] [Fintype κ] (v : E →+* K) {A : Matrix ι κ E}
    (hA : Function.Injective A.mulVec) : Function.Injective (A.map v).mulVec := by
  let := v.toAlgebra
  rw [mulVec_injective_iff] at hA ⊢
  exact linearIndependent_algebraMap_comp_iff.2 hA

/-- The transpose of a surjective matrix is injective. -/
theorem injective_transpose_mulVec [Fintype ι] [Fintype κ] {B : Matrix κ ι E} (hB : Function.Surjective B.mulVec) :
    Function.Injective Bᵀ.mulVec := fun y y' e => sub_eq_zero.1 <| dotProduct_eq_zero _ fun z => by
  obtain ⟨x, rfl⟩ := hB z
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_sub, e, sub_self, zero_dotProduct]

end

variable {E : Type} [Field E] [NumberField E]

/-- The normalized trace `tr = (1 / N) Tr` (Definition 15.1). -/
noncomputable def tr : E →ₗ[ℚ] ℚ := (finrank ℚ E : ℚ)⁻¹ • Algebra.trace ℚ E

variable (E) in
/-- `𝓞^♯ = {x | tr (x 𝓞) ⊆ ℤ}` (Definition 15.1): `N` times the codifferent. -/
noncomputable def sharp : FractionalIdealOf E :=
  FractionalIdeal.spanSingleton _ (finrank ℚ E : E) * NumberFields.codifferent E

end QL

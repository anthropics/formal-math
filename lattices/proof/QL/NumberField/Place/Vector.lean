/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Places

/-! # Vectors and matrices at a place -/

public section

namespace QL

open Matrix

variable {E K 𝕜 : Type} [Field E] [Field K] [RCLike 𝕜] {ι κ σ : Type}

section
variable (v : E →+* K)

theorem atPlace_single [DecidableEq ι] (k : ι) (a : E) : atPlace v (Pi.single k a) = Pi.single k (v a) :=
  funext fun j => Pi.apply_single (fun _ => v) (fun _ => map_zero v) k a j

@[simp] theorem atPlace_eq_zero {x : ι → E} : atPlace v x = 0 ↔ x = 0 := by simp [funext_iff]

theorem atPlace_mulVec [Fintype ι] (A : Matrix κ ι E) (x : ι → E) :
    atPlace v (A *ᵥ x) = A.map v *ᵥ atPlace v x := by ext; simp [mulVec, dotProduct]

theorem map_dotProduct [Fintype ι] (x y : ι → E) : v (x ⬝ᵥ y) = atPlace v x ⬝ᵥ atPlace v y := by
  simp [dotProduct]

theorem map_form [Fintype ι] [Fintype κ] (x : ι → E) (F : Matrix ι κ E) (y : κ → E) :
    v (x ⬝ᵥ F *ᵥ y) = atPlace v x ⬝ᵥ F.map v *ᵥ atPlace v y := by rw [map_dotProduct, atPlace_mulVec]

end

open NumberField in
theorem spanAt_eq (X : Submodule (𝓞 E) (ι → E)) (v : E →+* K) : spanAt X v = .span K (atPlace v '' X) := rfl

theorem Metric.gramDeterminant_eq [Fintype ι] [Fintype κ] [DecidableEq κ] (h : Metric E ι 𝕜) (v : Place E 𝕜)
    (e : κ → ι → E) : h.gramDeterminant v e = RCLike.re (h.gramOf v e).det := rfl

theorem HermitianLattice.spaceAt_eq (M : HermitianLattice E ι) (v : Place E) : M.spaceAt v = M.fiber v := rfl

theorem atPlace_star (v : Place E 𝕜) (x : ι → E) : atPlace (star v) x = star (atPlace v x) := rfl

theorem map_star_transpose (v : Place E 𝕜) (A : Matrix ι κ E) : (A.map ⇑(star v))ᵀ = (A.map v)ᴴ := rfl

variable {v : Place E 𝕜}

/-- At a real place the matrices over `E` are real. -/
theorem conjTranspose_map_place (hv : star v = v) (A : Matrix ι κ E) : (A.map v)ᴴ = (A.map v)ᵀ := by
  rw [← map_star_transpose, hv]

theorem map_mul_mulVec [Fintype ι] [Fintype κ] (A : Matrix σ κ E) (B : Matrix κ ι E) (x : ι → 𝕜) :
    (A * B).map v *ᵥ x = A.map v *ᵥ B.map v *ᵥ x := by
  rw [Matrix.map_mul, mulVec_mulVec]

end QL

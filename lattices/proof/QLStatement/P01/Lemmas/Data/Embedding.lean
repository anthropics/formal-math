/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Data.Modules

/-! TRUSTED; no machine here. The embedding lattices of Definition 11.9 of paper 1. The paper's space `Λ_ℝ × R_ℝ`
with the norm `‖(y, c)‖² = ‖y‖² + w² ‖c‖²` lies in the Euclidean product `F × ℝⁿ`, in which `(y, c)` is the
vector `embVec w y c = (y, w c)`, as in Example 11.16. -/

public section

namespace QL.Euclid

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable (F) in
/-- The space `F × R_ℝ`, which contains the space `Λ_ℝ × R_ℝ` of Definition 11.9. -/
abbrev EmbSpace (n : ℕ) : Type := WithLp 2 (F × EuclideanSpace ℝ (Fin n))

variable {n : ℕ}

/-- The vector `(y, c)` of Definition 11.9, for the embedding factor `w`. -/
@[expose] def embVec (w : ℝ) (y : F) (c : EuclideanSpace ℝ (Fin n)) : EmbSpace F n := WithLp.toLp 2 (y, w • c)

variable (n) in
/-- The map `y ↦ (y, 0)`, which identifies `Λ` with the kernel of `z`. -/
@[expose] def embInl : F →ₗ[ℝ] EmbSpace F n where
  toFun y := WithLp.toLp 2 (y, 0)
  map_add' _ _ := by simp [← WithLp.toLp_add]
  map_smul' _ _ := by simp [← WithLp.toLp_smul]

variable (F) in
/-- The map `c ↦ (0, c)`; it multiplies norms by `w`. -/
@[expose] def embInr (w : ℝ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EmbSpace F n where
  toFun c := embVec w 0 c
  map_add' _ _ := by simp [embVec, ← WithLp.toLp_add]
  map_smul' _ _ := by simp [embVec, ← WithLp.toLp_smul, smul_comm w]

/-- The last coordinate `z (y, c) = c` of Definition 11.9. -/
@[expose] noncomputable def lastCoord (w : ℝ) : EmbSpace F n →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  w⁻¹ • WithLp.sndₗ 2 ℝ _ _

variable [NeZero n] (n)

/-- The element `1` of `R`. -/
noncomputable abbrev ringOne : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1

/-- The isometry `ζ (y, c) = (ζ y, ζ c)` of Definition 11.9. -/
@[expose] noncomputable def embZeta (ζ : F ≃ₗᵢ[ℝ] F) : EmbSpace F n ≃ₗᵢ[ℝ] EmbSpace F n :=
  .withLpProdCongr 2 ζ (zetaIso n)

/-- Definition 11.9: the embedding lattice `X = (Λ × 0) + R (t, 1)` over `R`. -/
@[expose] noncomputable def kannan (Λ : Submodule ℤ F) (ζ : F ≃ₗᵢ[ℝ] F) (t : F) (w : ℝ) :
    Submodule ℤ (EmbSpace F n) :=
  linearImage (embInl n) Λ ⊔ cyc (embZeta n ζ) (embVec w t (ringOne n))

/-- Definition 11.9: the subring `R_h = ℤ[ζ^(2^h)]` of `R`. -/
@[expose] noncomputable def subring (h : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  cyc (zetaIso n ^ 2 ^ h) (ringOne n)

/-- The vectors whose last coordinate lies in `R_h`: `z⁻¹(R_h)` in the whole space. -/
@[expose] noncomputable def overSubring (w : ℝ) (h : ℕ) : Submodule ℤ (EmbSpace F n) :=
  (subring n h).comap ((lastCoord w).restrictScalars ℤ)

/-- Definition 11.9: `X^(h) = z⁻¹(R_h)`. -/
@[expose] noncomputable def tower (Λ : Submodule ℤ F) (ζ : F ≃ₗᵢ[ℝ] F) (t : F) (w : ℝ) (h : ℕ) :
    Submodule ℤ (EmbSpace F n) :=
  kannan n Λ ζ t w ⊓ overSubring n w h

end QL.Euclid

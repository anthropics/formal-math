/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Places
public import PaperDetails.Common.Saturated
public import PaperDetails.Common.Slopes
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Norms, dual modules, sublattices and the plot of ranks and degrees

Beyond `PaperDefs/P01/Hermitian`. -/

@[expose] public section

namespace QL

open NumberField Module Matrix

/-! ## Modules and metrics -/

section

open scoped ComplexOrder

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {ι κ : Type}

/-- The matrix `G` over `E` is symmetric and positive definite at every place. -/
def TotPos (G : Matrix ι ι E) : Prop := ∀ v : Place E, (G.map v).PosDef

/-- The module `⨁ 𝔞_i e_i ⊆ E^ι` (Definition C.2). -/
def directSumOfIdeals (𝔞 : ι → FractionalIdealOf E) : Submodule (𝓞 E) (ι → E) :=
  Submodule.pi Set.univ fun i => (𝔞 i : Submodule (𝓞 E) E)

/-- The integral functionals `x ↦ u ⬝ᵥ x` on `X`; this is the dual module if `X` has full rank. -/
def dualModule [Fintype ι] (X : Submodule (𝓞 E) (ι → E)) : Submodule (𝓞 E) (ι → E) where
  carrier := {u | ∀ x ∈ X, IsIntegral ℤ (u ⬝ᵥ x)}
  add_mem' ha hb x hx := by rw [add_dotProduct]; exact (ha x hx).add (hb x hx)
  zero_mem' x _ := by rw [zero_dotProduct]; exact isIntegral_zero
  smul_mem' c u hu x hx := by rw [smul_dotProduct, Algebra.smul_def]; exact IsIntegral.mul c.2 (hu x hx)

namespace Metric

/-- A metric at the real places. -/
def ofReal (G : Place E → Matrix ι ι ℝ) (hG : ∀ v, (G v).PosDef) : Metric E ι :=
  ⟨G, hG, fun v => (hG v).isHermitian.eq.symm⟩

/-- The metric given by a matrix over `E`. -/
def ofE (G : Matrix ι ι E) (hG : TotPos G) : Metric E ι := ofReal (fun v => G.map v) hG

variable [Fintype ι] [Fintype κ] (h : Metric E ι 𝕜)

/-- The restriction of the metric along an injective matrix. -/
def pullBack (A : Matrix ι κ E) (hA : Function.Injective A.mulVec) : Metric E κ 𝕜 :=
  ⟨fun v => (A.map v)ᴴ * h.gram v * A.map v,
    fun v => (h.posDef v).conjTranspose_mul_mul_same (injective_map_mulVec v hA), fun v => by
      rw [map_star_conjTranspose, h.gram_star, transpose_mul, transpose_mul, Matrix.mul_assoc]; rfl⟩

/-- `h_v(x, x)` for a vector over `𝕜`. -/
noncomputable def squaredNormOver (v : Place E 𝕜) (x : ι → 𝕜) : ℝ := RCLike.re (h.form v x x)

/-- `|x|_v` for a vector over `𝕜`. -/
noncomputable def normOver (v : Place E 𝕜) (x : ι → 𝕜) : ℝ := √(h.squaredNormOver v x)

/-- `h_v(x, x) = |x|_v²` for a vector over `E`. -/
noncomputable def squaredNormAt (v : Place E 𝕜) (x : ι → E) : ℝ := h.squaredNormOver v (atPlace v x)

end Metric

end

/-! ## Sublattices -/

namespace HermitianLattice

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {ι : Type} (M : HermitianLattice E ι 𝕜) {X : Submodule (𝓞 E) (ι → E)}

/-- `M ∩ S` lies in `M`. -/
theorem intersection_le (S : Submodule E (ι → E)) : M.intersection S ≤ M.carrierModule := inf_le_left

/-- The saturation `M ∩ E X`. -/
abbrev saturationOf (X : Submodule (𝓞 E) (ι → E)) : M.Saturated := satOf M.carrierModule X E

variable [NumberField E]

/-- A submodule of a lattice is finitely generated. -/
theorem fg_of_le (h : X ≤ M.carrierModule) : X.FG :=
  have := isNoetherian_of_fg_of_noetherian _ M.finitelyGenerated
  Submodule.FG.of_le_of_isNoetherian h

/-- A sublattice, with the restriction of the metric. -/
def sublattice (X : Submodule (𝓞 E) (ι → E)) (h : X ≤ M.carrierModule) : HermitianLattice E ι 𝕜 :=
  ⟨X, M.fg_of_le h, M.metric⟩

variable [Fintype ι]

/-- The slope. -/
noncomputable abbrev slopeOfLattice : ℝ := M.metric.submoduleSlope M.carrierModule

end HermitianLattice

/-! ## The plot of ranks and degrees -/

variable {E 𝕜 ι : Type} [Field E] [NumberField E] [RCLike 𝕜] [Fintype ι] (M : HermitianLattice E ι 𝕜)

/-- The point `(rk W, deg W)` of a saturated submodule `W`. -/
noncomputable def HermitianLattice.plotPoint (W : M.Saturated) : ℝ × ℝ := (QL.moduleRank W.1, M.metric.degree W.1)

/-- The points of all saturated submodules of `M`. -/
def HermitianLattice.plot : Set (ℝ × ℝ) := Set.range M.plotPoint

end QL

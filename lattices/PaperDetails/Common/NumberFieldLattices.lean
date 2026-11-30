/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Exterior
public import PaperDetails.Common.Metrics

/-! # Exterior powers, quotients and maps of lattices over a ring of integers (paper 1) -/

@[expose] public section

namespace QL

open NumberField Module Matrix
open scoped ComplexOrder

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {ι κ : Type}

/-- The image of a submodule under a matrix. -/
def imageUnder [Fintype ι] (A : Matrix κ ι E) (X : Submodule (𝓞 E) (ι → E)) : Submodule (𝓞 E) (κ → E) :=
  X.map (A.mulVecLin.restrictScalars (𝓞 E))

/-- `∧^g X` for a module over the ring of integers. -/
def exteriorPowerModule {δ : ℕ} (g : ℕ) (X : Submodule (𝓞 E) (Fin δ → E)) : Submodule (𝓞 E) (IndexSubset δ g → E) :=
  wedgeSpan g X

section

variable [Fintype ι] [DecidableEq ι]

/-- A surjective matrix with kernel `S`, from a chosen basis of the quotient. -/
noncomputable def quotientMatrix (S : Submodule E (ι → E)) : Matrix (Fin (finrank E ((ι → E) ⧸ S))) ι E :=
  LinearMap.toMatrix' ((finBasis E ((ι → E) ⧸ S)).equivFun.toLinearMap ∘ₗ S.mkQ)

/-- The matrix is surjective. -/
theorem quotientMatrix_surjective (S : Submodule E (ι → E)) : Function.Surjective (quotientMatrix S).mulVec :=
  fun y => by
  obtain ⟨x, hx⟩ := ((finBasis E ((ι → E) ⧸ S)).equivFun.surjective.comp S.mkQ_surjective) y
  exact ⟨x, (LinearMap.toMatrix'_mulVec ..).trans hx⟩

end

namespace Metric

variable [Fintype ι] [Fintype κ] (h : Metric E ι 𝕜)

/-- The dual metric, on the functionals `x ↦ u ⬝ᵥ x`. -/
noncomputable def dualMetric [DecidableEq ι] : Metric E ι 𝕜 :=
  ⟨fun v => (h.gram v)⁻¹ᵀ, fun v => (h.posDef v).inv.transpose, fun v => by
    rw [h.gram_star, transpose_nonsing_inv (h.gram v)]⟩

/-- The quotient metric along a surjective matrix: `(B G⁻¹ Bᴴ)⁻¹`, the dual of the restriction of the dual metric. -/
noncomputable def pushForward [DecidableEq ι] [DecidableEq κ] (B : Matrix κ ι E) (hB : Function.Surjective B.mulVec) :
    Metric E κ 𝕜 := (h.dualMetric.pullBack Bᵀ (injective_transpose_mulVec hB)).dualMetric

end Metric

namespace HermitianLattice

variable (M : HermitianLattice E ι 𝕜)

/-! ## Quotients -/

section

variable [NumberField E]

/-- A saturated submodule as a lattice. -/
def Saturated.asLattice {M : HermitianLattice E ι 𝕜} (W : M.Saturated) : HermitianLattice E ι 𝕜 :=
  M.sublattice W.1 W.2.le

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The image of `M` under `B` with the quotient metric: `M / (M ∩ ker B)` if `ker B ⊆ M_E`. -/
noncomputable def pushForward (B : Matrix κ ι E) (hB : Function.Surjective B.mulVec) : HermitianLattice E κ 𝕜 :=
  ⟨imageUnder B M.carrierModule, M.finitelyGenerated.map _, M.metric.pushForward B hB⟩

/-- The quotient `M / W` with the quotient metric (Definition 10.3). -/
noncomputable def quotient (W : M.Saturated) : HermitianLattice E (Fin (finrank E ((ι → E) ⧸ W.span))) 𝕜 :=
  M.pushForward (quotientMatrix W.span) (quotientMatrix_surjective _)

/-- The quotient `b / a` of two saturated submodules `a ≤ b`. -/
noncomputable def subquotient (a b : M.Saturated) : HermitianLattice E (Fin (finrank E ((ι → E) ⧸ a.span))) 𝕜 :=
  b.asLattice.pushForward (quotientMatrix a.span) (quotientMatrix_surjective _)

end

/-! ## Maps -/

variable [Fintype ι] [Fintype κ]

/-- The matrix `A` maps `M` into `M'`. -/
def MapsTo (A : Matrix κ ι E) (M' : HermitianLattice E κ 𝕜) : Prop := ∀ x ∈ M.carrierModule, A *ᵥ x ∈ M'.carrierModule

/-- The matrix `A` is an isometry of `M` onto `M'`. -/
structure IsIsometryOnto (A : Matrix κ ι E) (M' : HermitianLattice E κ 𝕜) : Prop where
  imageUnder_eq : imageUnder A M.carrierModule = M'.carrierModule
  squaredNormAt_eq : ∀ v, ∀ x ∈ M.carrierModule, M'.metric.squaredNormAt v (A *ᵥ x) = M.metric.squaredNormAt v x

/-- `M` and `M'` are isometric. -/
def Isometric (M' : HermitianLattice E κ 𝕜) : Prop := ∃ A, M.IsIsometryOnto A M'

/-- The operator norm `‖F‖_v` of a map `M ⊗_v 𝕜 → 𝕜^κ` at one place, for the metric `h'` (Definition 10.3 (d)). -/
noncomputable def mapNormAt (v : Place E 𝕜) (F : Matrix κ ι 𝕜) (h' : Metric E κ 𝕜) : ℝ :=
  sInf {c | 0 ≤ c ∧ ∀ x ∈ M.fiber v, h'.normOver v (F *ᵥ x) ≤ c * M.metric.normOver v x}

/-- The operator norm `‖A‖_v` of the map `M ⊗_v 𝕜 → 𝕜^κ` that a matrix over `E` defines. -/
noncomputable def operatorNorm (A : Matrix κ ι E) (h' : Metric E κ 𝕜) (v : Place E 𝕜) : ℝ :=
  M.mapNormAt v (A.map v) h'

end HermitianLattice

end QL

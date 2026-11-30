/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Flags
public import QLStatement.P01.Lemmas.Three.Weyl
public import Mathlib.Data.Sigma.Order
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-! TRUSTED; no machine here. Paper 1, Section 25: notions for the lemmas on lines and slopes of Weyl modules. -/

public section

/-! ## Filtrations of tensor powers -/

namespace QL

open Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- `‖A‖² ≤ c` for the standard inner products. -/
@[expose] def NormSqLe (A : Matrix κ ι ℚ) (c : ℝ) : Prop :=
  ∀ x : ι → ℝ, (A.map Rat.cast *ᵥ x) ⬝ᵥ (A.map Rat.cast *ᵥ x) ≤ c * (x ⬝ᵥ x)

end QL

/-! ## Lines of a Weyl module -/

namespace QL

open NumberField Finset Real Submodule

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {δ : ℕ} (φ : E →+* ℂ)

section
variable (X : Submodule ℂ (Fin δ → ℂ))

/-- The vectors over `E` that lie in the complex subspace `X`, for the embedding `φ`. -/
@[expose] def ratPart : Submodule E (Fin δ → E) :=
  X.comap (⟨⟨(φ ∘ ·), fun _ _ => funext fun _ => φ.map_add ..⟩, fun _ _ => funext fun _ => φ.map_mul ..⟩ :
    (Fin δ → E) →ₛₗ[φ] (Fin δ → ℂ))

/-- The complex subspace `X` is defined over `E`: it is spanned by its vectors over `E`. -/
@[expose] def DefinedOver : Prop := X = span ℂ ((φ ∘ ·) '' (ratPart φ X : Set (Fin δ → E)))

end

namespace HermitianLattice

variable (U : HermitianLattice E (Fin δ) 𝕜) (φ : E →+* ℂ) (ξ : WFlag δ)

/-- `U ∩ X_k`. -/
@[expose] noncomputable def flagTerm (k : ℕ) : U.Saturated := U.saturatedCut (ratPart φ (ξ.X k))

/-- The sum `∑_(k ≤ ℓ) (x_k - x_(k+1)) deg (U ∩ X_k)` of (25.1). -/
@[expose] noncomputable def flagSum [NumberField E] : ℝ :=
  ∑ k ∈ Icc 1 ξ.len, (ξ.x k - ξ.x (k + 1)) * U.metric.degree (U.flagTerm φ ξ k).1

end HermitianLattice

end QL

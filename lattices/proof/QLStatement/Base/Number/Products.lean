/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Quotients

/-! TRUSTED. No machine here. Tensor products and exterior powers of lattices, with the induced metrics (paper 1,
Definition 10.3 (c)). -/

public section

namespace QL

open NumberField Matrix
open scoped ComplexOrder Kronecker

/-- The theorems that the definitions below need; the library proves them. The instance stands in
`QL/Lattice/Hermitian/Product/Facts`. -/
class ProductFacts : Prop where
  fg_tensor : ∀ {E ι κ : Type} [Field E] {X : Submodule (𝓞 E) (ι → E)} {Y : Submodule (𝓞 E) (κ → E)}, X.FG → Y.FG →
    (tensorSpan X Y).FG
  fg_wedge : ∀ {E : Type} [Field E] {δ} {X : Submodule (𝓞 E) (Fin δ → E)}, X.FG → ∀ g, (exteriorPowerModule g X).FG
  fg_pi : ∀ {E J : Type} [Field E] [Fintype J] {σ : J → Type} {X : ∀ j, Submodule (𝓞 E) (σ j → E)}, (∀ j, (X j).FG) →
    (tensorSpanOfFamily X).FG
  posDef_wedge : ∀ {𝕜 : Type} [RCLike 𝕜] {δ} {H : Matrix (Fin δ) (Fin δ) 𝕜}, H.PosDef → ∀ g, (compound g H).PosDef
  posDef_pi : ∀ {𝕜 J : Type} [RCLike 𝕜] [Fintype J] {σ : J → Type} [∀ j, Fintype (σ j)]
    {H : ∀ j, Matrix (σ j) (σ j) 𝕜}, (∀ j, (H j).PosDef) → (tensorMatrixOfFamily H).PosDef

variable {E 𝕜 ι κ J : Type} [Field E] [RCLike 𝕜] {δ : ℕ} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype J] {σ : J → Type} [∀ j, Fintype (σ j)]

/-- The metric of a tensor product. -/
@[expose] def Metric.kron (h : Metric E ι 𝕜) (h' : Metric E κ 𝕜) : Metric E (ι × κ) 𝕜 :=
  ⟨fun v => h.gram v ⊗ₖ h'.gram v, fun v => (h.posDef v).kronecker (h'.posDef v), fun v => by
    rw [h.gram_star, h'.gram_star, kroneckerMap_transpose]⟩

variable [ProductFacts]

/-- The metric of `∧^g`. -/
@[expose] def Metric.wedge (h : Metric E (Fin δ) 𝕜) (g : ℕ) : Metric E (IndexSubset δ g) 𝕜 :=
  ⟨fun v => compound g (h.gram v), fun v => ProductFacts.posDef_wedge (h.posDef v) g,
    fun v => (congrArg _ (h.gram_star v)).trans (compound_transpose ..)⟩

/-- The metric of a tensor product `⨂_j`. -/
@[expose] noncomputable def Metric.pi (h : ∀ j, Metric E (σ j) 𝕜) : Metric E (∀ j, σ j) 𝕜 :=
  ⟨fun v => tensorMatrixOfFamily fun j => (h j).gram v, fun v => ProductFacts.posDef_pi fun j => (h j).posDef v,
    fun v => congrArg tensorMatrixOfFamily (funext fun j => (h j).gram_star v)⟩

/-- Definition 10.3 (c): the tensor product `M ⊗ M'`. -/
@[expose] def HermitianLattice.tensor (M : HermitianLattice E ι 𝕜) (M' : HermitianLattice E κ 𝕜) :
    HermitianLattice E (ι × κ) 𝕜 :=
  ⟨tensorSpan M.carrierModule M'.carrierModule, ProductFacts.fg_tensor M.finitelyGenerated M'.finitelyGenerated,
    M.metric.kron M'.metric⟩

/-- Definition 10.3 (c): the exterior power `∧^g M`. -/
@[expose] def HermitianLattice.wedge (M : HermitianLattice E (Fin δ) 𝕜) (g : ℕ) :
    HermitianLattice E (IndexSubset δ g) 𝕜 :=
  ⟨exteriorPowerModule g M.carrierModule, ProductFacts.fg_wedge M.finitelyGenerated g, M.metric.wedge g⟩

/-- The tensor product `⨂_j M_j` of a finite family of lattices. -/
@[expose] noncomputable def HermitianLattice.pi (M : ∀ j, HermitianLattice E (σ j) 𝕜) :
    HermitianLattice E (∀ j, σ j) 𝕜 :=
  ⟨tensorSpanOfFamily fun j => (M j).carrierModule, ProductFacts.fg_pi fun j => (M j).finitelyGenerated,
    .pi fun j => (M j).metric⟩

end QL

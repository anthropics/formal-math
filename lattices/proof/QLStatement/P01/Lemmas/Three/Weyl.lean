/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Products
public import QLStatement.P01.Slopes
public import QLStatement.P01.Lemmas.Three.Filtration

/-! TRUSTED; no machine here. Paper 1: Weyl modules (Definition 15.10) and the modules of (20.3), for the theorems of
the library that carry the mark `PAPER`. -/

public section

namespace QL

open NumberField

variable {E 𝕜 ι : Type} [Field E] [RCLike 𝕜] {δ : ℕ} [Fintype ι]

section
variable [ProductFacts]

/-- The metric of `⨂_i ∧^(d i)`. -/
@[expose] def Metric.word (h : Metric E (Fin δ) 𝕜) (d : ι → ℕ) : Metric E (Word δ d) 𝕜 :=
  ⟨fun v => wordMat d (h.gram v), (Metric.pi fun i => h.wedge (d i)).posDef,
    fun v => (congrArg _ (h.gram_star v)).trans (wordMat_transpose ..)⟩

/-- Definition 15.10: the lattice `⨂_i ∧^(d i) U`; for `d = ν.len` it is `𝒯_ν(U)`. -/
@[expose] def HermitianLattice.word (U : HermitianLattice E (Fin δ) 𝕜) (d : ι → ℕ) : HermitianLattice E (Word δ d) 𝕜 :=
  ⟨wordMod d fun _ => U.carrierModule, (HermitianLattice.pi fun i => U.wedge (d i)).finitelyGenerated, U.metric.word d⟩

/-- Definition 15.10: the Weyl module `L_ν(U) = 𝒯_ν(U) ∩ V_ν(E)`, with the induced metric `T`. -/
@[expose] def weylLattice [NumberField E] (ν : Shape δ) (U : HermitianLattice E (Fin δ) 𝕜) :
    HermitianLattice E (Tab ν) 𝕜 :=
  (U.word ν.len).sublattice ((U.word ν.len).intersection (V ν E)) (HermitianLattice.intersection_le _ _)

end

/-- Lemma 15.11 (b): `⨂_i ∧^(c_i) W_(c_i)`. -/
@[expose] def flagLine {U : HermitianLattice E (Fin δ) 𝕜} (ν : Shape δ) (W : ℕ → U.Saturated) :
    Submodule (𝓞 E) (Tab ν → E) :=
  wordMod ν.len fun i => (W (ν.len i)).1

/-- Before (20.3): `B = T ∩ X(E)`, where `T = 𝒯(U)` and `X(E) = X ⊗ E`. -/
@[expose] def modIn (T : Submodule (𝓞 E) (ι → E)) (X : Submodule ℚ (ι → ℚ)) : Submodule (𝓞 E) (ι → E) :=
  T ⊓ (extQ E X).restrictScalars (𝓞 E)

variable {𝒜 : Type} [LinearOrder 𝒜] {lam : 𝒜 → Shape δ} (T : Submodule (𝓞 E) (ι → E)) (X : Submodule ℚ (ι → ℚ))
  (R : ∀ α, Matrix (Tab (lam α)) ι ℚ) (α : 𝒜)

/-- Before (20.3): `B_(≤ α) = B ∩ X_(≤ α)(E)`. -/
abbrev modLE : Submodule (𝓞 E) (ι → E) := modIn (modIn T X) (filLE X R α)

/-- Before (20.3): `B_(< α) = B ∩ X_(< α)(E)`. -/
abbrev modLT : Submodule (𝓞 E) (ι → E) := modIn (modIn T X) (filLT X R α)

end QL

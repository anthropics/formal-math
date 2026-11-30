/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Places

/-! TRUSTED. No machine here. The spaces `M_v` and the metrics of paper 1, Definition 10.3. -/

public section

namespace QL

open NumberField

variable {E 𝕜 ι : Type} [Field E] [RCLike 𝕜]

/-- `X_v = X ⊗ E_v`: the real span of `X` at the place `v`. -/
@[expose] noncomputable def realSpan (X : Submodule (𝓞 E) (ι → E)) (v : Place E 𝕜) : Submodule ℝ (ι → 𝕜) :=
  Submodule.span ℝ (atPlace v '' X)

/-- Definition 10.3 (a): a metric on `X`, a family of positive definite forms on the spaces `X_v`, symmetric bilinear if
`v` is real, and Hermitian, linear in the first variable, if `v` is complex. -/
structure IsMetricOn (X : Submodule (𝓞 E) (ι → E))
    (f : ∀ v : InfinitePlace E, realSpan X v.embedding →ₗ[ℝ] realSpan X v.embedding →ₗ[ℝ] ℂ) : Prop where
  real : ∀ v, v.IsReal → ∀ x y, (f v x y).im = 0 ∧ f v x y = f v y x
  herm : ∀ v, v.IsComplex → ∀ x y, star (f v x y) = f v y x
  smul : ∀ v, v.IsComplex → ∀ (c : ℂ) x x' y, x'.1 = c • x.1 → f v x' y = c * f v x y
  pos : ∀ v x, x ≠ 0 → 0 < (f v x x).re

end QL

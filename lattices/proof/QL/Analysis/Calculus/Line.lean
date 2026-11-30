/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import QL.Tactic.Small
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Derivatives along lines -/

public section

namespace QL

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W]
  [NormedSpace 𝕜 W]

theorem hasDerivAt_line (x v : V) (t : 𝕜) : HasDerivAt (fun ξ : 𝕜 => x + ξ • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x

theorem hasDerivAt_along {f : V → W} {x v y : V} {t : 𝕜} (h : DifferentiableAt 𝕜 f y)
    (at_t : y = x + t • v := by simp) : HasDerivAt (fun ξ : 𝕜 => f (x + ξ • v)) (fderiv 𝕜 f y v) t :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq t (hasDerivAt_line x v t) at_t

end QL

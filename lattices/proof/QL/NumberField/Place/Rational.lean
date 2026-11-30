/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.NumberField.Place.Mean

/-! # The number field `ℚ`: its integers and its only place -/

public section

namespace QL

open NumberField

theorem isIntegral_rat {x : ℚ} : IsIntegral ℤ x ↔ ∃ z : ℤ, (z : ℚ) = x := IsIntegrallyClosed.isIntegral_iff

theorem exists_intCast_eq (a : 𝓞 ℚ) : ∃ z : ℤ, (z : 𝓞 ℚ) = a :=
  ⟨_, (eq_intCast Rat.ringOfIntegersEquiv.symm _).symm.trans (Rat.ringOfIntegersEquiv.symm_apply_apply a)⟩

theorem mean_rat (v : Place ℚ) (x : Place ℚ → ℝ) : mean x = x v :=
  (congrArg mean (funext fun w => congrArg x (Subsingleton.elim w v))).trans (mean_const _)

end QL

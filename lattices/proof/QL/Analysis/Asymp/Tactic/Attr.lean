/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Lean.LabelAttribute
public meta import Lean.Meta.Tactic.Simp.RegisterCommand
public import QL.Tactic.Small

/-! # The attributes of the tactic `asymp` -/

public meta section

/-- A comparison `t = r`, `t ≤ r`, `r ≤ t`, `|t - r| ≤ w` or a limit that `asymp` uses at each term of the form `t`. -/
register_label_attr asymp_fact

/-- A lemma that reduces a notion of growth to goals of `asymp`. -/
register_label_attr asymp_goal

/-- A lemma that turns a hypothesis on a notion of growth, its last argument, into facts for `asymp`. -/
register_label_attr asymp_elim

/-- The normal form of `asymp`, with `real_cast`: comparisons in `ℝ`, casts at the atoms, natural logarithms. -/
register_simp_attr asymp_norm

/-- The simplification of constants in `asymp`. -/
register_simp_attr asymp_arith

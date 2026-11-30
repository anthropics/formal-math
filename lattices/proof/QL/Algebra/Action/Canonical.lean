/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Lean.Meta.Tactic.Simp.RegisterCommand
public import QL.Tactic.Small

/-! # The tactic `canonicity` -/

public meta section

/-- A rule that moves the action of a group from the arguments of a construction to its value. -/
register_simp_attr canonical

/-- A construction commutes with the action of a group: the given definitions are unfolded and the action is moved
outward. -/
macro "canonicity" " [" rules:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [canonical, $rules,*] <;> congr!)

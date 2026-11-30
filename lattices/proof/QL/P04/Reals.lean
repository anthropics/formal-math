/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Draw.Quick
public import QLStatement.P04.Reals

/-! # Paper 4: the procedures of the library for real numbers take polynomial time -/

public section

theorem QL.P04.quickReals : QL.P04.QuickReals :=
  ⟨QL.Draw.Reals.quick, .of_rule fun _ _ _ _ => (QL.PolyA.ofNat 2).mul_pi⟩

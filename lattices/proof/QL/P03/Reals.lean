/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Draw.Gaussian.Cont
public import QLStatement.P03.Text.One.Reduction

/-! # Paper 3, Part 1: the approximations of real numbers -/

public section

namespace QL.P03

noncomputable instance : Reals :=
  ⟨fun _ => inferInstance, fun _ => inferInstance, fun _ _ => inferInstance, inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance⟩

end QL.P03

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.HBD17.Lift
public import QLStatement.Cited.Bab16
import QL.Close.Short.FP

/-! # The methods for aligning take polynomial time -/

public section

namespace QL.Bab16

open scoped Sets

theorem methods_quick : Methods.Quick := fun _ _ _ _ _ Γ X Y =>
  have input := Poly.given (x := fun i => (Γ i, X i, Y i))
  ((poly_shapeAuts input.fst input.snd.fst).mk (poly_shapeAlign input.fst input.snd.fst input.snd.snd)).fp

end QL.Bab16

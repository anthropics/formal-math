/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Data.Integral

/-! TRUSTED; no machine here. Paper 1, Remark 1.6 (b), (c). -/

public section

namespace QL.Part1

open Real

/-- The least width that (Width) allows in rank `m`. -/
@[expose] noncomputable def leastWidth (m : ℕ) (ε : ℝ) : ℝ := (√m + √(4 * log (8 / ε))) / √(2 * π)

/-- The entries of the Gram matrix have the greatest common divisor `1`. -/
@[expose] def IsPrimitiveForm {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) : Prop :=
  Finset.univ.gcd (fun p : ι × ι => G p.1 p.2) = 1

end QL.Part1

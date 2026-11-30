/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Vectors
import QL.Comb.Digits
public import PaperDetails.Common.Vectors

/-! # Tuples: padding, blocks -/

public section

namespace QL

variable {α : Type*} {a b n : ℕ}

section
variable [Zero α] {l : List α} {i : Fin n}

theorem padRows_of_lt (h : i < l.length) : padRows n l i = l.get ⟨i, h⟩ := by simp [padRows, h]

theorem padRows_of_le (h : l.length ≤ i) : padRows n l i = 0 := by simp [padRows, h]

@[simp] theorem padRows_length (l : List α) : padRows l.length l = l.get := funext fun i => padRows_of_lt i.2

@[simp] theorem padRows_ofFn (v : Fin n → α) : padRows n (List.ofFn v) = v := funext fun i => by simp [padRows]

end

/-- The blocks of a family that is given by the quotient and the remainder of the number of the coordinate. -/
theorem blockAt_of (f : Fin a → Fin b → α) (i : Fin a) : blockAt (fun p => f p.divNat p.modNat) i = f i :=
  funext fun j => by simp [blockAt]

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Batteries.Data.BitVec.Basic
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Data.Nat.Bitwise

/-! Numbers in binary; pieces of a list; bit vectors as integer vectors. -/

@[expose] public section

namespace QL

/-- The number with the binary digits `l`, the lowest first. -/
def natOfBits (l : List Bool) : ℕ := l.foldr Nat.bit 0

/-- The `k` lowest binary digits of `x`, the lowest first. -/
def lowBits (k x : ℕ) : List Bool := (List.range k).map x.testBit

end QL

namespace List

variable {α : Type*}

/-- The piece number `j`, of `k` members. -/
def chunk (k j : ℕ) (s : List α) : List α := (s.drop (j * k)).take k

end List

namespace QL

/-- A vector in `{0,1}^n` as an integer vector. -/
def binVec {n : ℕ} (z : Fin n → Bool) : Fin n → ℤ := fun j => (z j).toNat

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Nat.Notation

/-! Binary lengths (`bitLen`, `nextPow2`), and the block codec: a string of `k * t` bits read as `t` blocks of `k` bits
and back, for the statements of problems. The machine's own words are cut by `toWords`, at any length. -/

namespace Crypto

/-- Bits to write `a` in binary, at least one: `⌊log₂ a⌋ + 1` (`Nat.size a` for `a > 0`; 1 at 0). -/
@[expose] public def bitLen (a : ℕ) : ℕ := Nat.log2 a + 1

/-- The least power of two above `a`: `2 ^ bitLen a` (2 at 0). -/
public abbrev nextPow2 (a : ℕ) : ℕ := 2 ^ bitLen a

/-- The `t` blocks of `k` bits of `x`: block `i` is bits `[k i, k i + k)`. -/
@[expose] public def blocks {k t : ℕ} (x : BitVec (k * t)) (i : Fin t) : BitVec k := x.extractLsb' (k * i) k

/-! `pack` is a fold so the kernel can evaluate it, and irreducible since unfolding is `t`
frames deep: its meaning is the library's `getLsbD_pack` / `blocks_pack`, not `rfl` -/

/-- `t` words of `w` bits side by side: bit `w i + j` is bit `j` of word `i`; a shift-or fold. -/
@[expose, irreducible] public def pack {w t : ℕ} (y : Fin t → BitVec w) : BitVec (w * t) :=
  go t (Nat.le_refl t) 0 where
  /-- `acc` shifted up by `i` words, with words `i − 1, …, 0` below it. -/
  go : (i : ℕ) → i ≤ t → BitVec (w * t) → BitVec (w * t)
    | 0, _, acc => acc
    | i + 1, h, acc => go i (Nat.le_of_succ_le h) (acc <<< w ||| (y ⟨i, h⟩).setWidth (w * t))

end Crypto

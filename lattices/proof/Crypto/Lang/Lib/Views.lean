/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Laws

/-! # Slices and views of vectors of words as naturals and bit strings -/

namespace Crypto.Lang

variable {m n : ℕ}

public theorem testBit_natOfWords_splice (o : ℕ) {l : ℕ} (h : o + l ≤ n) (x : Fin n → Word) (y : Fin l → Word)
    (i : ℕ) : (natOfWords (splice o x y)).testBit i =
      if 64 * o ≤ i ∧ i < 64 * (o + l) then (natOfWords y).testBit (i - 64 * o) else (natOfWords x).testBit i := by
  simp only [testBit_natOfWords, splice]
  have : 64 * o ≤ i → (i - 64 * o) / 64 = i / 64 - o ∧ (i - 64 * o) % 64 = i % 64 := by index_bound
  grind

@[simp] public theorem slice_zero_wordsOfBits {l : ℕ} (h : 0 + l ≤ n) (v : BitVec m) :
    slice 0 l h (wordsOfBits n v) = wordsOfBits l v := by
  funext j; simp [slice, wordsOfBits]

end Crypto.Lang

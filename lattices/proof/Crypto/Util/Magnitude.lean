/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Order.Lattice.Nat
public import CryptoDefs.Foundations

/-! # Numbers and bounds on numbers -/

namespace Crypto

/-- What a static measure is computed in, besides `+`, `*`, `max` and `min`: the naturals, or upper bounds on them. -/
public class Magnitude (α : Type) where
  num : ℕ → α
  /-- a number that is known to fit a word -/
  short : ℕ → α
  pred : α → α
  pow : α → ℕ → α
  /-- the words that hold so many bits -/
  words : α → α

@[default_instance] public instance : Magnitude ℕ := { num := id, short := id, pred := (· - 1), pow := (· ^ ·), words }

@[simp] public theorem Magnitude.num_nat (n : ℕ) : num n = n := rfl

@[simp] public theorem Magnitude.short_nat (n : ℕ) : short n = n := rfl

@[simp] public theorem Magnitude.pred_nat (n : ℕ) : pred n = n - 1 := rfl

@[simp] public theorem Magnitude.pow_nat (n k : ℕ) : pow n k = n ^ k := rfl

@[simp] public theorem Magnitude.words_nat (n : ℕ) : Magnitude.words n = Crypto.words n := rfl

end Crypto

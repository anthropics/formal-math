/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation

/-! # The order in which the kernel evaluates -/

public section

namespace QL

/-- `f n`, where the kernel evaluates `n` first. -/
abbrev strict {β : Type} (n : ℕ) (f : ℕ → β) : β := n.rec (f 0) fun k _ => f k.succ

@[simp] theorem strict_eq {β : Type} (n : ℕ) (f : ℕ → β) : strict n f = f n := by cases n <;> rfl

/-- `strict` for integers. -/
abbrev strictInt {β : Type} (c : ℤ) (f : ℤ → β) : β :=
  c.casesOn (strict · fun n => f (.ofNat n)) (strict · fun n => f (.negSucc n))

@[simp] theorem strictInt_eq {β : Type} (c : ℤ) (f : ℤ → β) : strictInt c f = f c := by
  cases c <;> simp only [strictInt, strict_eq]

end QL

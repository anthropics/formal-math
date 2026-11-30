/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Programs

/-! Polynomial bounds; a program with the exponents of its bounds. -/

@[expose] public section

namespace QL.Cryptography

open Crypto

/-- Bounded by a polynomial; every polynomial is below one of the form `n ^ c + c`. -/
def PolyBounded (f : ℕ → ℕ) : Prop := ∃ c, ∀ n, f n ≤ n ^ c + c

/-- A program with the exponents of its running time and of its number of coins. -/
structure Code : Type 1 where
  prog : Prog Empty Empty
  C : ℕ
  c : ℕ

namespace Code

variable (P : Code) {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] (x : ∀ i, α i)

/-- The program computes `f i` from `x i`. -/
def Computes (f : ∀ i, β i) : Prop := FPBy P.prog P.C x f

end Code

end QL.Cryptography

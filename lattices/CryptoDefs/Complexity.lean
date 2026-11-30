/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Problem

/-! Worst-case complexity: one program, started with the size `n`, solves a family of problems. It has coins;
it is as good as deterministic if it is classical and succeeds with probability 1. -/

namespace Crypto

variable {Ω Ξ : Type}

/-- Compute `f`, on inputs given as words. -/
public noncomputable abbrev Problem.compute {α : Type} {m : ℕ} (enc : α → List Word) (f : α → BitVec m) :
    Problem Empty Empty :=
  { ar := .empty, Inst := α, input := enc, oracle := nofun, outLen := m, score x _ y := winScore (y = f x) }

variable [DecidableEq Ω] [DecidableEq Ξ] [Fintype Ω] [Fintype Ξ]

/-! The literals of a text may be advice, whose precomputation is not in `time`. 64-bit words: a universe of words is
finite, long addresses cost extra to load or copy, lower bounds may be artifacts -/

/-- `P` solves `A` within `B`, with probability at least `p n` on every instance of size `n`. -/
public structure Prog.Solves (P : Prog (Adjoin Ω) Ξ) (A : ℕ → Problem Ω Ξ) (B : ℕ → Resources) (p : ℕ → ℝ) :
    Prop where
  uses : ∀ n, P.Uses (A n).ar.withCoin [n] (B n) Option.isSome
  success : ∀ n x, p n ≤ (A n).successProb P [n] (B n).time x

end Crypto

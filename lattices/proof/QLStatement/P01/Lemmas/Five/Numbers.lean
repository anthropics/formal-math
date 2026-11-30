/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Run
public import QLStatement.P01.Text.Five.Strings

/-! TRUSTED. The notions of Lemmas 36.2 and 37.15 of paper 1, and the program of 36.2. -/

public section

namespace QL.Adjoint

open Real Pair

/-- The first two sentences of Lemma 36.2 (a); the first three fields are the conditions of Theorem 34.3. -/
structure Params.Valid (r D : ℕ) (μ : List ℕ) (R₁sq Rsq : ℚ) : Prop where
  modulus : ∀ R₂ : ℝ, 0 < R₂ → √R₁sq * R₂ ≤ √Rsq → 8 * √R₁sq * (R₂ / 2 ^ kap Rsq) ≤ 1
  width : 64 / 15 * log (13 * r * √(r + 2 * dd r Rsq)) ≤ π * aSq r Rsq
  number : 8 * dd r Rsq * (r + 2 * dd r Rsq) * exp (π * aSq r Rsq / 32) ≤ nu r Rsq
  sz_le : sz r D μ Rsq ≤ szMax r Rsq
  error_le : √(8 * r * nu r Rsq * exp (-dd r Rsq)) ≤ eps₁ r Rsq / 2
  szMax_le : 2 ^ 7 * (szMax r Rsq : ℝ) ≤ 2 ^ (dd r Rsq / 2 : ℝ)
  lt_two_pow : √(Rsq : ℝ) < 2 ^ (kap Rsq - 1)

/-- The numbers of Definition 36.1. -/
@[expose] def table (r D : ℕ) (μ : List ℕ) (R₁sq Rsq : ℚ) : List ℕ × List ℚ :=
  ([lam r Rsq, kap Rsq, len μ Rsq, dd r Rsq, aSq r Rsq, nu r Rsq, ww r D μ Rsq, ww' r D μ Rsq, muSum D μ Rsq,
    muBar D μ Rsq, sz r D μ Rsq, szMax r Rsq], [sSq r R₁sq Rsq, sStarSq r R₁sq Rsq, eps₁ r Rsq])

/-- Lemma 36.2 (a), last sentence. -/
@[expose] def Parameters (P : Crypto.Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ r D μ R₁sq Rsq β, Params r D μ R₁sq Rsq → r ≤ β → leafCount R₁sq ≤ β → leafCount Rsq ≤ β →
    DeterministicTime P (UnaryNumber.mk r, D, μ, R₁sq, Rsq) ((β + 2) ^ C) (· = table r D μ R₁sq Rsq) ∧
      ∀ x ∈ [lam r Rsq, kap Rsq, dd r Rsq, nu r Rsq], x ≤ (β + 2) ^ C

/-- An algorithm consists of at most `B` executions of circuits, whose sizes `x` satisfy `size x`, and of at most `B`
further steps for each of their operations: it takes `N` steps. Nothing else is asked of the algorithm, so that `N` may
be the number of steps of a run of any program. -/
@[expose] def Executions (B : ℕ) (size : ℕ → Prop) (N : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ B ∧ (∀ x ∈ l, size x) ∧ N ≤ (1 + B) * l.sum

end QL.Adjoint

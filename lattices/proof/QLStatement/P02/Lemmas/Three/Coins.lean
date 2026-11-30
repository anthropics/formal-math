/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.EndsThree
public import QLStatement.P02.Lemmas.Three.Search
public import QLStatement.P02.Lemmas.Three.Tests

/-! TRUSTED. Paper 2, Proposition B.2 as one statement. -/

public section

namespace QL.P02.End

open Common Euclid Real

/-- P02 Proposition B.2; nothing is assumed. The vectors that the algorithms return are rational by their types. The
programs `M`, `Q`, `P`, `P'` are made from the programs that compute the choices. The constants are those of Proposition
22.2 (`c`) and of Proposition 23.1. -/
structure FinitePrecision (𝒢 : GateSet) (M : PolyProg → PolyProg) (Q : Makers → QProg)
    (P P' : Makers → PolyOracleProgram)
    (c c₁ c₂ c₃ : ℕ) : Prop where
  /-- The number `p₁` of Propositions 22.2 and 23.1 is polynomially bounded. -/
  bounded : ∀ {n} (R : Par) (B : List (QVec n)) (ϱ : ℚ), (R.job B ϱ).Ok →
    (R.job B ϱ).j ≤ 300 * (n + R.p + logb 2 (R.m / (R.δ * R.ε * R.α)) + leafCount (B, ϱ))
  /-- It is large enough for Section 21, for the widths `σ₀ ≥ ϱ` of the segments and every rounding `σ'` of `σ⁺`. -/
  meets : ∀ {n} (J : Job n), J.Ok → ∃ b, Enough J.p n J.ε b J.j ∧ ∀ σ₀ σ' : ℚ, J.ϱ ≤ σ₀ →
    σ' ≤ 2 * (√2 * integerSmoothing J.ε * maxGramSchmidtNorm (fam J.B)) → σ' ≤ 2 ^ b * σ₀
  /-- For Section 21 on its own, a polynomially bounded number is large enough. -/
  enough : ∀ {n k m q p b j : ℕ} {X} {O : Over X k q} {S : Setup ℚ n O.k' q} {ε}, S.Ok O m ε →
    300 * (n + p + logb 2 (m / (S.δ * ε * S.α)) + b) ≤ j → Enough p n ε b j
  /-- Lemma 20.3 -/
  solver : AnyComparison 𝒢 M
  /-- Lemma 21.8 and Propositions 21.10 and 21.12, for all numbers and laws that the changes allow -/
  search : ∀ {n k m q p b j} [NeZero q] {X} {O : Over X k q} {S : Setup ℚ n O.k' q} (T : Test k m q p) {μ ε},
    S.Finite μ ε p b j → S.Searches T (drawnBy μ T) ε 2 fun σ₀ σ' => σ' ≤ 2 ^ b * σ₀
  /-- The size of `(σ₀, σ⁺)` is such a number `b`. -/
  size : ∀ σ₀ σ' : ℚ, 0 < σ₀ → σ' ≤ 2 ^ leafCount (σ₀, σ') * σ₀
  /-- Propositions 22.2 and 23.1; the algorithms of the latter are classical -/
  iterate : AnyPrecision 𝒢.Gate Q P P' c c₁ c₂ c₃

end QL.P02.End

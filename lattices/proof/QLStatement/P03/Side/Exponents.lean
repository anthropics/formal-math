/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Solvers

/-! TRUSTED. Paper 3, abstract: the exponents of the factor in Theorem 4.7 and Corollary 18.9. -/

public section

namespace QL.P03

open QL.Common Real

variable (R : Notion)

/-- The parameters `(n, γ)` with `n^c ≤ γ ≤ 2^n`. -/
@[expose] def InFactors (c : ℝ) (n₀ : ℕ) (i : ℕ × ℚ) : Prop := n₀ ≤ i.1 ∧ (i.1 : ℝ) ^ c ≤ i.2 ∧ i.2 ≤ 2 ^ i.1

/-- Assumes nothing but the reduction in the hypothesis. P03, and P02 Section 12.3, last sentence: a reduction to ranks
up to `n + d`, for all `γ ∈ [n^c, 2^n]`, that has an exponent `θ` below `2` (Theorem 4.7) or below `1/2` (Corollary
18.9) gives algorithms in time `n^O(log n)`. The given solver takes instances of one rank `r`, or of all ranks up to
`n + d`. -/
@[expose] def ExponentsStay : Prop :=
  ∀ (a c θ : ℝ) (d n₀ : ℕ), let ranks (i : ℕ × ℚ) (r : ℕ) := 1 ≤ r ∧ r ≤ i.1 + d
    let svp (i : ℕ × ℚ) := SVP i.1 (i.1 ^ a * i.2 ^ θ); let sivp (i : ℕ × ℚ) := SIVP i.1 (i.1 ^ a * i.2 ^ θ)
    ((∃ r : ℕ × ℚ → ℕ, (∀ i, InFactors c n₀ i → ranks i (r i)) ∧
      (θ < 2 ∧ R (InFactors c n₀) svp (fun i => SIVP (r i) i.2) ∨
        θ < 1 / 2 ∧ R (InFactors c n₀) sivp fun i => SVP (r i) i.2)) ∨
      θ < 2 ∧ R (InFactors c n₀) svp (fun i => .all (ranks i) (SIVP · i.2)) ∨
        θ < 1 / 2 ∧ R (InFactors c n₀) sivp fun i => .all (ranks i) (SVP · i.2)) → QuasiPolynomial

end QL.P03

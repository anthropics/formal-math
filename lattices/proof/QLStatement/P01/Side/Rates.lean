/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Abstract

/-! TRUSTED; no machine here. Paper 1: notions for the claims on ranks, moduli and ratios `σ/q` in Remarks 9.2, 12.11,
12.12 and in the text of Sections 9.5, 9.6 and 12.5. -/

public section

namespace QL.Text

open Filter MLWE Real

/-- The two inequalities for `q` in Theorem 9.1. -/
structure Hyp (n q d m : ℕ) (σ : ℝ) : Prop where
  large : 2 * tZero n ^ (d + m) ≤ (q : ℝ) ^ ((d * m : ℝ) / (d + m))
  small : 3 * σ * √((d + m) * n) ≤ (q : ℝ) ^ ((m : ℝ) / (d + m))

/-- The bound for the probability in Theorem 9.1, for `k = d + m`. -/
@[expose] noncomputable def errBound (n k q : ℕ) (B : ℝ) : ℝ := 13 * (3 / 2) ^ k * log (2 * q) * exp (-n / (10 * B ^ 4))

/-- A bound is quasi-polynomial in `n` (Overview, conventions): at most `2^(log^O(1) n)`, for large `n` in the range
`F`. -/
@[expose] def QuasiPoly (F : Filter ℕ) (T : ℕ → ℝ) : Prop := ∃ c : ℕ, ∀ᶠ n in F, T n ≤ 2 ^ (log n ^ c)

/-- `k ≤ log^O(1) n`, for large `n` in the range `F`. -/
@[expose] def PolyLogIn (F : Filter ℕ) (k : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ᶠ n in F, (k n : ℝ) ≤ log n ^ c

end QL.Text

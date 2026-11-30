/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P04.Main
public import QLStatement.P04.Model

/-! TRUSTED. Paper 4: Remark 7.17 and the sentences of the abstract. -/

public section

namespace QL.P04

open Common Euclid

/-- P04 Remark 7.17. Assumes a positive answer to Bost's question, which is open; then the promise `nd_min(L) ≤ d`
suffices in Theorem 7.15 (a). -/
@[expose] def DenseRemark : Prop :=
  BostMultiplicativity → ∀ [Enc ℝ] (P : Par) (O : Oracle P.Query), P.SecondReductionDensest (P.drawnLaw O)

/-- `u = v^(a + o(1))`, for `v > 1` -/
@[expose] def IsPower (u v : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ ε : ℕ → ℝ, Filter.Tendsto ε .atTop (nhds 0) ∧ ∀ᶠ n in .atTop, u n = v n ^ (a + ε n)

namespace End

/-- Assumes a positive answer to Bost's question. P04 Remark 7.17 for the machine of Proposition A.1: the promise
`nd_min(L) ≤ d` suffices. -/
@[expose] def ImplementsDense (P : BitwiseOracleProgram) : Prop := BostMultiplicativity →
  ∀ (x : Numbers) (h : x.Basic) (lg : ℕ), (x.par h lg).Coarse → (x.par h lg).LargeRank →
    x.Decides P ((x.par h lg).ms + 2 ^ lg) (fun L d => minNormalizedDet L ≤ d)
      (fun L d => (x.par h lg).γ * d < minNormalizedDet L) 0.9 0.8

open Real

/-- No assumption. P04 the abstract: for `k, m, p, 1/α ≤ n^c`, GapSVP is decided within `Õ(k n α^(-1/k))`, in time
polynomial in `u`. -/
@[expose] def TildeMin (P : BitwiseOracleProgram) (u : Numbers → ℝ) (c C : ℝ) : Prop :=
  ∀ x : Numbers, x.Basic → x.Bounded c → x.Decides P (u x) (fun L d => successiveMinimum L 1 ≤ d)
    (fun L d => C * log x.n ^ 2 * (x.k * x.n * x.α ^ (-1 / x.k : ℝ)) * d < successiveMinimum L 1) (2 / 3) (2 / 3)

/-- No assumption. P04 the abstract: for the same numbers, the gap problem for `nd_min` is decided within
`Õ(k √n α^(-1/k))`. -/
@[expose] def TildeDet (P : BitwiseOracleProgram) (c C : ℝ) : Prop := ∀ x : Numbers, x.Basic → x.Bounded c →
  x.Decides P (x.n ^ x.k) (fun L d => minNormalizedDet L ≤ d)
    (fun L d => C * log x.n ^ 2 * (x.k * √x.n * x.α ^ (-1 / x.k : ℝ)) * d < minNormalizedDet L) (2 / 3) (2 / 3)

/-- No assumption. P04 the abstract: Regev's scheme in dimension `k(n) n` with modulus `2^n` is IND-CPA secure against
probabilistic polynomial-time adversaries, unless such an algorithm solves GapSVP in infinitely many ranks `n` within a
factor in `G`. The algorithm is `F c V t r` for the program `V` of the adversary, as in `Secure`. -/
@[expose] def SecureUnless (F : ℕ → Crypto.Prog Empty Empty → ℕ → ℕ → PolyOracleProgram) (k : ℕ → ℕ)
    (G : Set (ℕ → ℝ)) : Prop :=
  ∀ (A : ∀ n, Reg09.View (k n * n) (pairCount (k n) n) (2 ^ n) → PMF Bool) V t r,
    Cryptography.PPTBy V t r (ι := Σ n, Reg09.View (k n * n) (pairCount (k n) n) (2 ^ n))
      (fun p => (unary p.1, p.2)) (fun p => A p.1 p.2) →
    (Crypto.Negligible fun n => advantage (rate n (pairCount (k n) n)) (A n)) ∨ ∃ c, ∃ γ ∈ G,
      HaltsOnBases (F c V t r) ∧ ∃ᶠ n in .atTop, SolvesAlone (F c V t r) n (γ n)

end End

end QL.P04

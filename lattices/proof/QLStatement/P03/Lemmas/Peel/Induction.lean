/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Lemmas.Peel.Output

/-! TRUSTED; no machine here. Paper 3, Section 18.1: the notions of the lemmas on Algorithm 18.2. They serve
the algorithm as it is printed and the algorithm under the rules of Appendix B.3, which the programs of Theorems 18.6
and B execute. Nothing is assumed. -/

public section

namespace QL.P03

open P02 Euclid Real
open QL.Common (RandomFunction)
open scoped ENNReal

variable {n : ℕ} {S : Interface} {α : Type}

/-- Every run of `t`, with any oracle, contains at most `N` calls of the kind `c`. -/
@[expose] def CallsAtMost (t : Alg S α) (c : S.Query → Bool) (N : ℕ) : Prop :=
  ∀ O k, ∀ x ∈ (t.run O k [] 0).support, x.history.countP (c ·.1) ≤ N

/-- The numbers `T i = 2^t nd(X)` and the factor `ĝ` in the norm bound for vectors of `X`: as printed, or by the rules
of Appendix B.3. -/
@[expose] def EitherLevels (g g' ĝ : ℚ) (Θ : List (QVec n)) (T : ℕ → ℚ) : Prop :=
  ĝ = g ∧ IdealLevels g g' (latL Θ) T ∨ ĝ = slack * g ∧ T = levelT g g' Θ

/-- The probability that `t Θ` returns `⊥`, for `Θ ∼ ν` and independent answers with the laws `K`. -/
@[expose] noncomputable def meanBot (K : ∀ q, PMF (S.Answer q)) (ν : PMF (QMat n)) (t : QMat n → Alg S (Option α)) :
    ℝ≥0∞ :=
  ∑' Θ, ν Θ * .ofReal ((t Θ).chance (.fresh K) {none})

/-- `ℛ` is an algorithm as in Definition 15.2 in rank `n ≥ 16`, and `ν` is the law of `Θ` under (Perturbed Haar). -/
structure LevelSetting (g g' : ℚ) (A H : EReal) (ℛ : RandomFunction TransQ TransA) (ν : PMF (QMat n)) : Prop where
  rank : 16 ≤ n
  g_ge : 1 ≤ g
  g'_ge : 1 ≤ g'
  transfers : ℛ.Solves (.all (· = n) (Transfer g g' A H)) (1 / 2)
  input : End.Perturbed ν

/-- The hypotheses of Proposition 18.4 (a). -/
@[expose] def BaseFit (n : ℕ) (g : ℝ) (A H : EReal) : Prop :=
  (logb 2 g + 2 : ℝ) ≤ H ∧ (n * (logb 2 g + 1.01) : ℝ) ≤ A

/-- The left side of P03 (18.1). -/
@[expose] noncomputable def PeelPar.fit (P : PeelPar n) : ℝ :=
  P.j₁ + 1 / 2 * P.r₁ * exp (-(P.j₁ / P.r₁) + 1 / (rstar P.nb - 1)) + 3 / 2 * rstar P.nb

/-- The hypotheses of Proposition 18.4 (b), with `G = w - a_*`, `H₀ = h + G + 1.01` and (18.1). -/
structure Fit (P : PeelPar n) (g g' : ℝ) (A H : EReal) : Prop where
  G : logb 2 (2 * omega P.nb * √P.nb) ≤ P.w - astar g g'
  H : (logb 2 g + (P.w - astar g g') + 1.01 : ℝ) ≤ H
  w : logb 2 g + (P.w - astar g g') + 1.01 ≤ 2 * P.w - cZero
  fit : (P.fit * (logb 2 g + (P.w - astar g g') + 1.01) : ℝ) ≤ A

/-- No assumption. P03 Proposition 18.4 (b) under the rules of Appendix B.3, where `W = 4^w` is rational. For the
probability `𝒜` may use coins and `ℛ`, as in the proof of Theorem 18.6; for the count of its runs a run is a call. The
first clause bounds the probability of the output `⊥`. -/
@[expose] def PeelLevelByRules : Prop :=
  ∀ [SivpMethods] n (P : PeelPar n) (W : ℚ) g g' A H ℛ (ν : PMF (QMat n)), LevelSetting g g' A H ℛ ν → P.Valid →
    0 < W → P.w = logb 2 W / 2 → Fit P g g' A H →
    let alg (S : Interface) [Common.Coins S] (R : _ → _ → Alg S _) (𝒜 : ∀ r, QMat r → Alg S _) (Θ : QMat n) :=
      hermite R g g' (slack * g) g' (2 * n) (fun B i => (roundDesk P W (cols Θ) B i).peel (ratSubs 𝒜 W) P)
        (levelT g g' (cols Θ)) (cols Θ)
    (∀ 𝒜, SolvesSivpWith ℛ 𝒜 P.γ P.r₁ →
      meanBot (besideBits ℛ) ν (alg TransAsk (transVia (5 * n)) 𝒜) ≤ .ofReal 0.01) ∧
    let S := TransAsk ⊞ .fn (Σ r, QMat r) fun q => Option (Fin q.1 → QVec q.1)
    letI : Common.Coins S := ⟨fun m => (Common.toss m).inl⟩
    ∀ Θ, Common.HasIndependentColumns Θ → CallsAtMost
      (alg S (fun B T => (transVia (5 * n) B T).inl) (fun r M => .ask (S := S) (.inr ⟨r, M⟩)) Θ) Sum.isRight (n ^ 2)

end QL.P03

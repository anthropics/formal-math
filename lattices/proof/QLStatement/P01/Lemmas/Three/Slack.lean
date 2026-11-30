/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Maps

/-! TRUSTED; no machine here. The bootstrap argument of paper 1 (Section 16). Nothing is assumed.

Functions on shapes are total; the hypotheses of Lemmas 16.8 and 16.9 read them at shapes with at most D columns. -/

public section

open Real Finset

namespace QL.Boot

open Shape

/-! ## The parameters (Section 16.2) -/

/-- (16.2), for all N ≥ 1, δ ≥ 2 and l ≥ 1. -/
@[expose] def CRoot (Cz Cc : ℝ) : Prop := ∀ N δ l : ℕ, 1 ≤ N → 2 ≤ δ → 1 ≤ l →
  cErr Cc N δ (2 * l) / 2 + cphi N / 2 + theta0 N + zErr Cz δ l ≤ cErr Cc N δ l ∧
    log 4 + δ ^ 2 / 2 * log (1 + l) ≤ cErr Cc N δ l

/-- (16.3), for all N ≥ 1, δ ≥ 2, 0 < η ≤ 1 and m_c ≃ x. -/
@[expose] def CExponent (Cc Cm : ℝ) : Prop := ∀ (N δ : ℕ) (η : ℝ) (mc : ℕ), 1 ≤ N → 2 ≤ δ → 0 < η → η ≤ 1 →
  Near mc (mcBound Cm N δ η) → cErr Cc N δ mc ≤ η * mc / 8 ∧ δ ^ 2 ≤ mc

/-- The absolute constants of Section 16.2: C_z, C_c, the constant in the bound for c_Q, C_m, C_M. -/
structure Consts where
  (Cz Cc CQ Cm CM : ℝ)

/-- Section 16.2: the numbers for given N, δ and η. The paper has a power of two N and a rational η; here N ≥ 1 is any
integer and η any real number. -/
structure Setting (K : Consts) (N δ : ℕ) (η : ℝ) where
  /-- The exponent m_c of the certificate. -/
  mc : ℕ
  /-- The number M. -/
  M : ℕ
  /-- The number c_Q. -/
  cQ : ℝ
  one_le_N : 1 ≤ N
  two_le_δ : 2 ≤ δ
  η_pos : 0 < η
  η_le_one : η ≤ 1
  mc_near : Near mc (mcBound K.Cm N δ η)
  M_near : Near M (exp (K.CM * bigL N δ η))
  cQ_nonneg : 0 ≤ cQ
  cQ_le : cQ ≤ K.CQ * (log (2 * N) + δ ^ 2 + log (log (16 * tau δ * M : ℕ)))

namespace Setting

variable {K : Consts} {N δ : ℕ} {η : ℝ} (P : Setting K N δ η)

/-- D = 16 τ M. -/
@[expose] def D : ℕ := 16 * tau δ * P.M

/-- A_* = η / (4 τ). -/
@[expose] noncomputable def Astar (_ : Setting K N δ η) : ℝ := η / (4 * tau δ)

/-- z(l). -/
@[expose] noncomputable def z (_ : Setting K N δ η) (l : ℕ) : ℝ := zErr K.Cz δ l

/-- c(l). -/
@[expose] noncomputable def c (_ : Setting K N δ η) (l : ℕ) : ℝ := cErr K.Cc N δ l

/-- The assertions (a) and (b) of Lemma 16.4 for the number C. -/
structure Large (C : ℝ) : Prop where
  log_M : C * (bigL N δ η + P.cQ) ≤ log P.M
  mc_le : P.mc ≤ P.M
  log_D : log P.D ≤ 2 * log P.M
  sum_le : P.c P.D + cphi N + P.cQ ≤ log P.M ^ 2
  root : δ ^ 3 * log P.M ^ 4 ≤ η * (P.M : ℝ) ^ (1 / 4 : ℝ)

/-- The coefficients w_α = w g j α, for M < m = 2j ≤ D, with (16.5). -/
@[expose] def Weights (w : ℕ → ℕ → Shape δ → ℝ) : Prop := ∀ g j, 0 < g → g < δ → P.M < 2 * j → 2 * j ≤ P.D →
  (∀ α ∈ Pset δ g j, 0 < w g j α) ∧ WeightBound δ g j (w g j)

/-! ## Functions on shapes (Sections 16.2 to 16.4) -/

/-- Definition 16.5: H satisfies (Shape bound) for A and p. That p is concave with p(0) = 0 is a hypothesis of the
theorems that use it. -/
structure Slack (p : ℕ → ℝ) (H : Shape δ → ℝ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  le : ∀ ν : Shape δ, ν.IsReduced → ν ≠ 0 → ν.cols ≤ P.D → H ν ≤ 2 * ν.eval p + A * ν.f + P.c ν.cols

/-- The standing assumption of Section 16.3 on H: H(0) = 0 and (16.6). -/
structure RankOne (p : ℕ → ℝ) (H : Shape δ → ℝ) : Prop where
  zero : H 0 = 0
  le : ∀ μ : Shape δ, μ.cols ≤ P.D → 1 ≤ μ.mult δ → H μ ≤ H μ.reduced + 2 * μ.mult δ * p δ + cphi N

/-- (16.8): A' = (1 - 1/(2τ)) A. -/
@[expose] noncomputable def A' (_ : Setting K N δ η) (A : ℝ) : ℝ := (1 - 1 / (2 * tau δ)) * A

/-- Lemma 16.9: Ā = (1 - 1/(4τ)) A. -/
@[expose] noncomputable def Abar (_ : Setting K N δ η) (A : ℝ) : ℝ := (1 - 1 / (4 * tau δ)) * A

/-- (16.8): B_g(i) = 2 i p(g) + A' t_g i + A M / 2 + c(M). -/
@[expose] noncomputable def B (p : ℕ → ℝ) (A : ℝ) (g i : ℕ) : ℝ :=
  2 * i * p g + P.A' A * tg δ g * i + A * P.M / 2 + P.c P.M

/-- (16.10) at one index i. -/
structure GBound (p : ℕ → ℝ) (A : ℝ) (g : ℕ) (γ : ℕ → ℝ) (i : ℕ) : Prop where
  even : i ≤ P.M ∨ Even i → γ i ≤ P.B p A g i
  all : γ i ≤ P.B p A g i + A / 2 + P.c 1

/-- H(0) = 0 and the four properties of Proposition 16.6. There are finitely many shapes λ ≤ 2ν (`Shape.finite_Iic`). -/
structure Properties (p : ℕ → ℝ) (w : ℕ → ℕ → Shape δ → ℝ) (H : Shape δ → ℝ) : Prop where
  zero : H 0 = 0
  add : ∀ ν ν', H (ν + ν') ≤ H ν + H ν'
  one : ∀ k : ℕ, 1 ≤ k → H (k • ω δ δ) ≤ 2 * k * p δ + cphi N
  root : ∀ ν : Shape δ, 1 ≤ ν.cols → 2 * ν.cols ≤ P.D →
    H ν ≤ (⨆ μ : Set.Iic (2 • ν), H μ) / 2 + theta0 N + P.z ν.cols
  weighted : ∀ g j, 0 < g → g < δ → P.M < 2 * j → 2 * j ≤ P.D → H ((2 * j) • ω δ g) ≤
    max (2 * (2 * j : ℕ) * p g) (log (∑ α ∈ Pset δ g j, w g j α * exp (H (nuOf g (2 * j) α) / 2))) + P.cQ + 2

end Setting

/-- The constants are chosen as in Section 16.2; C = 32 C_c + 160 is large enough for the estimates in which
Lemma 16.4 is used. That they can be chosen so is `exists_good`; the signs give a `Setting` for all `N`, `δ`, `η`
(`nonempty_setting`). -/
structure Consts.Good (K : Consts) : Prop where
  Cz_pos : 0 < K.Cz
  Cc_pos : 0 < K.Cc
  CQ_nonneg : 0 ≤ K.CQ
  one_le_Cm : 1 ≤ K.Cm
  CM_nonneg : 0 ≤ K.CM
  root : CRoot K.Cz K.Cc
  exponent : CExponent K.Cc K.Cm
  large : ∀ (N δ : ℕ) (η : ℝ) (P : Setting K N δ η), P.Large (32 * K.Cc + 160)

end QL.Boot

/-! ## The constants of the algorithm (Remark 23.7; the others are in `Three/Numbers`) -/

namespace QL.Const

/-- C_z, in z(l) (Proposition 21.14). -/
def Cz : ℕ := 6

/-- The constant in (22.1). -/
def CQ : ℕ := 22 * CTheta

/-- The constants of Section 16.2, as they are used from Section 17 on. -/
@[expose] noncomputable def boot : Boot.Consts := ⟨Cz, Cc, CQ, Cm, CM⟩

end QL.Const

/-- The parameters N ≥ 1, δ ≥ 2 and 0 < η ≤ 1 of Section 16.2; there N is moreover a power of two. -/
@[expose] def QL.Approx.ParOk (p : ℕ × ℕ × ℚ) : Prop := 1 ≤ p.1 ∧ 2 ≤ p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 ≤ 1

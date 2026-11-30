/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Data
public import QLStatement.P01.Lemmas.Descent.Round
public import QLStatement.P01.Lemmas.Descent.Relaxed
public import QLStatement.P01.PartThree

/-! TRUSTED. No machine here. Definition 17.11, Proposition 17.14 and Theorem 17.16 of paper 1 on the texts of the
algorithms. Nothing is assumed. -/

public section

namespace QL

open Matrix NumberField Shape Alg Real Boot

namespace Part3

variable [Facts] [Apps] [Pow2Rule]

section Stages

open Approx

variable {k δ : ℕ} (U : LatData (EN k) (Fin δ)) (η : ℚ) (P : Setting Const.boot (2 ^ k) δ η)

/-- The table `O` holds majorized forms as in (Rank one) of Proposition 17.9, for `1 ≤ l ≤ D`. -/
@[expose] def RankOneForms (O : (kitOf U η).Tab P.D) : Prop := ∀ l : ℕ, 1 ≤ l → l ≤ P.D →
  (U.weylN _).IsMajorized (O.get (l • ω δ δ)) ∧ MForm.logBound (O.get (l • ω δ δ)) ≤ 2 * l * U.lat.deg + cphi (2 ^ k)

/-- Definition 17.11: `C` is a family of majorized forms. -/
@[expose] def IsFamily (C : (kitOf U η).Tab P.D) : Prop :=
  ∀ ν : Shape δ, ν.IsReduced → ν ≠ 0 → ν.cols ≤ P.D → (U.weylN ν).IsMajorized (C.get ν)

/-- Definition 17.11: the logarithm of the bound of `𝒞(λ)`, which for `λ = λ° + l ω_δ` with `l ≥ 1` is the product of
`𝒞(λ°)` and the form of (Rank one). At the shape `0` the table has the form `(1, 1, 1)`. -/
@[expose] noncomputable def familyBound (O C : (kitOf U η).Tab P.D) (μ : Shape δ) : ℝ :=
  if μ.IsReduced then MForm.logBound (C.get μ)
  else (MForm.prod (C.get μ.reduced) (O.get (μ.mult δ • ω δ δ)) ((ssAdd _ _).map Int.cast)).logBound

/-- Definition 17.11: a family that satisfies (Shape bound) for `A` and `p`. -/
structure HasSlack (O : (kitOf U η).Tab P.D) (p : ℕ → ℝ) (A : ℝ) (C : (kitOf U η).Tab P.D) : Prop where
  family : IsFamily U η P C
  slack : P.Slack p (familyBound U η P O C) A

/-- Proposition 17.14, for the numbers `P` of Section 16.2. The calls of the first stage are executions of the
improvement procedure, those of the second stage are square-root steps. Of `𝒲` only `0, U ∈ 𝒲` is asked. The last clause
bounds `Ω_in - Ω_sum`. -/
@[expose] def TwoStages : Prop :=
  ∀ (O C : (kitOf U η).Tab P.D) (W : List U.Sub) (A : ℚ), U.hold ⊥ ∈ W → U.hold ⊤ ∈ W → P.Astar ≤ A →
    let p := U.lat.polygonOf (U.lat.satSet W)
    let descents : AllowedAnswers (kitOf U η).descSig := fun q => (descentCall U η q).Out ⊤
    RankOneForms U η P O → HasSlack U η P O p A C →
    (firstStage P.M O C W A).Sure descents (Sum.elim
      (fun G => (∀ g i, 0 < g → g < δ → 1 ≤ i → i ≤ P.D → (U.weylN _).IsMajorized (G.get (i • ω δ g)) ∧
          P.GBound p A g (fun i => MForm.logBound (G.get (i • ω δ g))) i) ∧
        (secondStage O C G).Sure (fun q => (rootCall U η q).Out ⊤) (HasSlack U η P O p (P.Abar A)))
      fun Y : U.Sub => IsStep U Y.span ∧ Y.span ≠ ⊥ ∧ Y.span ≠ ⊤ ∧
        p (Module.finrank (EN k) Y.span) < U.lat.metric.degree (U.lat.intersection Y.span)) ∧
    (firstStage P.M O C W A).Asks descents fun q =>
      MForm.logBound q.2.1 - log q.2.2.2 ≤ A + P.c 2 + P.cQ + 2

/-- Theorem 17.16, with `C₀` for the constant in Theorem 14.1 (b), (c). -/
structure Relaxes (C₀ C : ℕ) : Prop where
  /-- with (17.5) -/
  outputs : (approx U η).Sure ⊤ fun o => Approximates C₀ U η o ∧
    log o.a ≤ 2 * U.lat.polygonOf (U.lat.satSet o.𝒲) 1 + 1 + 4 * theta0 (2 ^ k) + Const.Cc * δ ^ 2
  /-- the number of outer iterations -/
  outer : ∀ l o, (approx U η).Logs ⊤ l o → ∀ β : ℕ, bits (U, η) ≤ β →
    l.count (stagesAt, .enter) ≤ C * δ ^ 2 * log (2 * β / η)
  /-- the number of executions of the first stage that return a saturated submodule -/
  found : ∀ l o, (approx U η).Logs ⊤ l o → l.count (stagesAt, .again) ≤ δ - 1
  /-- the number `D` -/
  columns : log (DOf (2 ^ k) δ η) ≤ C * (log (2 * 2 ^ k) + δ ^ 2 + log (1 / η))

end Stages

/-- Theorem 17.16 and Proposition 17.14; `c_Q = 22 log Θ`. -/
@[expose] def Relaxation (C₀ C : ℕ) : Prop :=
  ∀ k δ (U : LatData (EN k) (Fin δ)), 2 ≤ δ → ∀ η : ℚ, 0 < η → η ≤ 1 → Relaxes U η C₀ C ∧
    ∃ P : Setting Const.boot (2 ^ k) δ η, P.M = Approx.MOf (2 ^ k) δ η ∧
      P.cQ = 22 * log (Approx.par k δ η).Θ ∧ TwoStages U η P

end Part3

end QL

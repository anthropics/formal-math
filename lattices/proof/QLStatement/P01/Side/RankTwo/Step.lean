/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Gauss.Oracle
public import QLStatement.P01.Side.RankTwo.Text
public import QLStatement.P01.Lemmas.Three.Row
public import QLStatement.Base.Tie.Text.Calls

/-! TRUSTED; no machine here. Paper 1, Examples 18.4 and 18.5: the improvement step in rank two over `ℤ`. Nothing is
assumed. With the number `Θ` of `P : Par`: `r = Θ¹¹`, `e^{2ϰ} = Θ⁴`, `𝗄 = r Θ`. -/

public section

namespace QL.Rank2

open Matrix NumberField Shape Square Descent Alg RankTwo Real Tower Part3

variable [Facts] [Apps] [Pow2Rule] (U : LatData (EN 0) (Fin 2)) (P : Par)

/-! ## The lattice `(ℤ², 𝔤)` of item 3 -/

/-- Example 18.4, item 3, for a shortest nonzero vector `b = b_1` of `(ℤ², 𝔤)`, `𝔤 = r (z₁ - t z₂)² + z₂²/r`. The answer
`a` is computed by Gauss reduction (Construction 23.4 for `N = 1`). -/
structure Plane (t : EN 0) (b : Fin 2 → ℤ) : Prop where
  form : (P.Θ ^ 4)⁻¹ ≤ val (gram (P.Θ ^ 11) (tr t)) b b → (rankTwo 0 (P.exactQuery t)).Sure ⊤ fun a => ∃ H, a = .inl H ∧
    (P.exactQuery t).lat.IsIntegralForm H ∧ TotLe (((2 * P.Θ ^ 4 : ℚ) : EN 0) • gram (P.Θ ^ 11) t) H ∧
    TotLe H (((6 * P.Θ ^ 4 : ℚ) : EN 0) • gram (P.Θ ^ 11) t)
  line : val (gram (P.Θ ^ 11) (tr t)) b b < (P.Θ ^ 4)⁻¹ → (rankTwo 0 (P.exactQuery t)).Sure ⊤ fun a => ∃ S, a = .inr S ∧
    (P.exactQuery t).lat.intersection S = .span (ON 0) {fun i => (b i : EN 0)} ∧
    log (P.Θ ^ 4) / 2 < (P.exactQuery t).lat.metric.degree (.span (ON 0) {fun i => (b i : EN 0)})
  near : val (gram (P.Θ ^ 11) (tr t)) b b < (P.Θ ^ 4)⁻¹ → 0 < |b 1| ∧
    |(b 1 : ℝ)| ≤ √(P.Θ ^ 11) * exp (-(log (P.Θ ^ 4) / 2)) ∧
    |(tr t : ℝ) - b 0 / b 1| ≤ (√(P.Θ ^ 11))⁻¹ * exp (-(log (P.Θ ^ 4) / 2)) / |(b 1 : ℝ)|

/-! ## An output `(q, χ, G)` of items 1 and 2 -/

variable {j : ℕ} (c : MForm (EN 0) (SST (row (2 * j)))) (cs : Forms)
  (q G : Matrix (SST (row (2 * j))) (SST (row (2 * j))) (EN 0)) (χ : SST (row (2 * j)) → EN 0)

/-- Example 18.4, item 1, with `ψ = χ/I` and `Q = Q_ψ`, and the first sentence of item 2. -/
structure Functional (ψ : SST (row (2 * j)) → EN 0) (Q : Matrix (SST (row (2 * j))) (SST (row (2 * j))) (EN 0)) :
    Prop where
  rounding : ((L U (2 * j)).rounding c (objects U j).lift₀ (L U j).T (bigI P c / 4)
    ((bigI P c : EN 0) • (objects U j).psi₀)).Out ⊤ χ
  integral : ∀ y ∈ (L U (2 * j)).carrierModule, ∃ n : ℤ, χ ⬝ᵥ y = n
  values : ∀ v, ∀ x : SST (row (2 * j)) → ℝ, (fun i => (x i : ℂ)) ∈ (L U (2 * j)).P v →
    3 / 4 * bigI P c ≤ |atPlace v χ ⬝ᵥ x| ∧ |atPlace v χ ⬝ᵥ x| ≤ 5 / 4 * bigI P c
  between : TotLe (((9 / 16 : ℚ) : EN 0) • (L U (2 * j)).T) Q ∧ TotLe Q (((25 / 16 : ℚ) : EN 0) • (L U (2 * j)).T)
  flags : ∀ (v : Place (EN 0)) p, IsFlagSS _ p → complexBilin (Q.map v) p p = complexValue (atPlace v ψ) p ^ 2
  component : ∀ u, HasComponents ((lam P c : EN 0) • (Q - sqf ψ)) u → u 0 = 0
  square : ((1 / (P.Θ ^ 11 * P.Θ) ^ 2 : ℚ) : EN 0) • sqf χ = (lam P c : EN 0) • sqf ψ

/-- Example 18.4, item 2. -/
structure Quadric : Prop where
  roundings : FromRoundings U P c cs q χ
  symm : q.IsSymm
  values : ∀ x ∈ (L U (2 * j)).carrierModule, ∀ y ∈ (L U (2 * j)).carrierModule, ∃ n : ℤ, x ⬝ᵥ q *ᵥ y = n
  flags : ∀ (v : Place (EN 0)) p, IsFlagSS _ p → complexBilin (q.map v) p p = 0
  metric : TotPos (formK P q χ) ∧
    TotLe (((lam P c / 2 ^ 4 / (2 * j + 1) : ℚ) : EN 0) • (L U (2 * j)).T) (formK P q χ)
  majorant : TotPos G ∧ ∀ v : Place (EN 0), ((G.map v)⁻¹ * (formK P q χ).map v).trace ≤ 1 ∧
    ∀ p ∈ (L U (2 * j)).P v, hermitianProduct (G.map v) p ≤ P.Θ * lam P c

/-- Example 18.4, items 3 and 4, for the objects `d` of Definition 22.7; `d.f ξ` is `f`, `d.circ ξ` is `ξ°`, and
`d.pull ξ 𝔥` is `𝔥 ∘ f`. -/
structure Sampling (d : Descent.Pair 0 (SST (row (2 * j)))) : Prop where
  data : d = ⟨q, χ, P.Θ ^ 11 * P.Θ, P.Θ ^ 11, (2 ^ 7 : EN 0) • G⟩ ∧ d.Valid (L U (2 * j)).toHermitianLattice
  metric : ∀ ξ, d.circ ξ = ξ - d.t ξ • χ ∧ d.pull ξ (gram (P.Θ ^ 11) (d.t ξ)) =
    ((P.Θ ^ 11 : ℚ) : EN 0) • sqf (d.circ ξ) + ((1 / P.Θ ^ 11 : ℚ) : EN 0) • sqf χ
  test : ∀ ξ, (objects U j).SampleTest P.Θ (lamRoot P.Θ c) d ξ → ∀ v, ∀ p ∈ (L U (2 * j)).P v,
    ‖complexValue (atPlace v (d.circ ξ)) p‖ ≤ P.Θ * lamRoot P.Θ c
  form : ∀ ξ ∈ dualModule (L U (2 * j)).carrierModule, (objects U j).SampleTest P.Θ (lamRoot P.Θ c) d ξ → ∀ H,
    (rankTwo 0 (P.exactQuery (d.t ξ))).Out ⊤ (.inl H) →
    TotLe (((1 / (P.Θ ^ 11 * P.Θ) ^ 2 : ℚ) : EN 0) • sqf χ) (d.pull ξ H) ∧
    (L U (2 * j)).IsIntegralForm (q + d.pull ξ H) ∧ ∀ J,
      ((objects U j).afterAnswer (under := .of U) P (lamRoot P.Θ c) c d G J ξ (d.circ ξ) (P.exactQuery (d.t ξ))
        (.inl H)).Sure ⊤
        fun o => ∃ G',
        o = .inr (.inl ⟨q + d.pull ξ H, G', c.s / P.Θ ^ 2⟩) ∧
        (L U (2 * j)).IsMajorized ⟨q + d.pull ξ H, G', c.s / P.Θ ^ 2⟩
  compare : √(2 / 9 * P.Θ ^ 11 * P.Θ ^ 4) ≤ P.Θ ^ 11 * P.Θ ∧ TotLe (formK P q χ) (formH P q χ)
  rare : (∀ y ∈ (L U (2 * j)).carrierModule, y ≠ 0 → 1 ≤ tr (y ⬝ᵥ formH P q χ *ᵥ y)) → ∃ pos : TotPos d.Φ,
    (dualModLaw (L U (2 * j)).carrierModule (.ofE d.Φ pos) 0).prob
      {ξ | ∃ S, (rankTwo 0 (P.exactQuery (d.t ξ))).Out ⊤ (.inr S)} ≤ 1 / 8

/-- Example 18.4, for its data; `e^Ω = Θ⁻²² s`. For a Gaussian oracle the expected number of calls and rounds is
finite. -/
structure DescentStep : Prop where
  out : (step U P c cs).Sure ⊤ (Sum.elim (fun c' => (L U (2 * j)).IsMajorized c' ∧ c'.s = c.s / P.Θ ^ 2) fun S =>
    moduleRank (U.lat.intersection S) = 1 ∧
      log (c.s / P.Θ ^ 22) ≤ 2 * (2 * j) * U.lat.metric.degree (U.lat.intersection S))
  ends : Ends gauss (step U P c cs)
  numbers : Near (lamRoot P.Θ c) √(P.Θ * (c.s / P.Θ ^ 22)) ∧ ∀ a (h : a ≤ 2 * j) (he : Even a), 2 ≤ a →
    Near (rho U P cs h he) (√P.Θ * eps (2 * j) a * √(cs (nu (2 * j) a)).s)
  psi₀ : ∀ ψ, ψ = (objects U j).psi₀ ↔ ∀ x, ψ ⬝ᵥ pw (2 * j) x = pw j x ⬝ᵥ (L U j).T *ᵥ pw j x
  items : (quadText U P c cs).Sure ⊤ fun (q, χ, G) =>
    Functional U P c χ ((bigI P c : EN 0)⁻¹ • χ) ((objects U j).Q ((bigI P c : EN 0)⁻¹ • χ)) ∧
    Quadric U P c cs q G χ ∧ Sampling U P c q G χ (pairOf P.Θ q χ G)
  plane : ∀ t, (∃ b, IsShortest (gram (P.Θ ^ 11) (tr t)) b) ∧
    ∀ b, IsShortest (gram (P.Θ ^ 11) (tr t)) b → Plane P t b

/-! ## Example 18.5 -/

/-- The chain of inequalities in Example 18.5, for `y ∈ Σ` and the largest `a ≥ 1` with `z = R_a(y ⊗ y) ≠ 0`;
`x = φ_a(z, z)`, and `T`, `K`, `H'` are the values of these forms at `y`. -/
structure Largest {a : ℕ} (h : a ≤ 2 * j) (z : SST (nu (2 * j) a) → EN 0) (x T K H' : ℚ) : Prop where
  even : Even a
  mem : z ∈ (Sigma U (2 * j) a).carrierModule
  integer : ∃ n : ℤ, 0 < n ∧ x = n
  norm : x ≤ eps (2 * j) a * √(cs (nu (2 * j) a)).s * √x * T
  forms : rho U P cs h even * T ≤ K ∧ K ≤ H'
  squares : x ≤ (rho U P cs h even * T) ^ 2 ∧ (rho U P cs h even * T) ^ 2 ≤ H' ^ 2

/-- What Example 18.5 says of a primitive vector `y = y_0` with `H'(y, y) < 1`. -/
structure Short (d : Descent.Pair 0 (SST (row (2 * j)))) (y : SST (row (2 * j)) → EN 0) : Prop where
  pure : ∀ a (h : a ≤ 2 * j), 1 ≤ a → R (EN 0) h *ᵥ tensorOfTwo y y = 0
  power : ∃ w, IsPrimitive U.lat w ∧ (y = pw (2 * j) w ∨ y = -pw (2 * j) w)
  lines : ∀ ξ ∈ dualModule (L U (2 * j)).carrierModule, (objects U j).SampleTest P.Θ (lamRoot P.Θ c) d ξ → ∀ S,
    (rankTwo 0 (P.exactQuery (d.t ξ))).Out ⊤ (.inr S) → d.f ξ *ᵥ y ∈ (P.exactQuery (d.t ξ)).lat.intersection S ∧
    (∃ z, ![z, 1] ∈ S.span) ∧ ∀ z, ![z, 1] ∈ S.span → (ξ - z • χ) ⬝ᵥ y = 0 ∧
      ∀ x, d.f ξ *ᵥ x ∈ S.span ↔ (ξ - z • χ) ⬝ᵥ x = 0
  /-- the space `J` of the common solutions of the equations found so far contains `y`; with a further equation it is
  the line `ℚ y` as soon as its dimension is at most one -/
  equations : ∀ H, Reach ⊤ ((objects U j).trial (under := .of U) P P.exactQuery (lamRoot P.Θ c) c d G)
    ((objects U j).L.data.written ⊤) H → let J := (objects U j).L.data.read H
    y ∈ J ∧ ∀ ξ ∈ dualModule (L U (2 * j)).carrierModule, (objects U j).SampleTest P.Θ (lamRoot P.Θ c) d ξ → ∀ S,
      (rankTwo 0 (P.exactQuery (d.t ξ))).Out ⊤ (.inr S) → Module.finrank (EN 0) (d.cut J ξ (slope S.span)) ≤ 1 →
      d.cut J ξ (slope S.span) = .span (EN 0) {y}
  determined : ∀ w, IsPrimitive U.lat w → y = pw (2 * j) w ∨ y = -pw (2 * j) w →
    (trials U P c d G).Sure ⊤ (Sum.elim ⊤ fun S => U.lat.intersection S = .span (ON 0) {w})

/-- Example 18.5, for an output `(q, χ, G)` of items 1 and 2 of Example 18.4. -/
structure ShortVectors : Prop where
  largest : ∀ y ∈ (L U (2 * j)).carrierModule, ∀ a (h : a ≤ 2 * j) z,
    1 ≤ a → z = R (EN 0) h *ᵥ tensorOfTwo y y → z ≠ 0 →
    (∀ b (hb : b ≤ 2 * j), a < b → R (EN 0) hb *ᵥ tensorOfTwo y y = 0) →
    Largest U P cs h z (tr (z ⬝ᵥ (cs (nu (2 * j) a)).φ *ᵥ z)) (tr (y ⬝ᵥ (L U (2 * j)).T *ᵥ y))
      (tr (y ⬝ᵥ formK P q χ *ᵥ y)) (tr (y ⬝ᵥ formH P q χ *ᵥ y))
  short : ∀ y, IsPrimitive (L U (2 * j)).toHermitianLattice y → tr (y ⬝ᵥ formH P q χ *ᵥ y) < 1 →
    Short U P c G χ (pairOf P.Θ q χ G) y
  samples : ((trials U P c (pairOf P.Θ q χ G) G).answer (rankTwo 0)).Expects gauss sampCalls 0 0 (16 * (2 * j + 1))

/-- The text before Example 18.2, Examples 18.4 and 18.5. The hypotheses can be met. -/
structure StepExamples : Prop where
  large : ∀ P η M j, Setup P η M j → (P.Θ : ℝ) ^ 22 ≤ M
  step : ∀ P j c cs η M, StepInput (j := j) U P c cs η M → DescentStep U P c cs ∧
    (∃ o, (quadText U P c cs).Out ⊤ o) ∧ (quadText U P c cs).Sure ⊤ fun (q, χ, G) => ShortVectors U P c cs q G χ
  inputs : ∀ (η : ℚ) j, 0 < η → η ≤ 1 → Approx.MOf 1 2 η < 2 * j → 2 * j ≤ 16 * Approx.MOf 1 2 η →
    ∃ c cs, StepInput (j := j) U (Approx.par 0 2 η) c cs η (Approx.MOf 1 2 η)

end QL.Rank2

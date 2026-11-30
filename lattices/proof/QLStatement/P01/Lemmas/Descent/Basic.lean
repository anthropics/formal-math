/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Slopes
public import QLStatement.P01.Lemmas.Descent.Data
public import QLStatement.P01.Lemmas.Descent.Oracles
public import QLStatement.P01.Lemmas.Descent.Pair
public import QLStatement.P01.Lemmas.Descent.Round

/-! TRUSTED; no machine here. The results of Section 22 of paper 1 on its algorithms. Nothing is assumed. -/

public section

namespace QL.Descent

open Matrix NumberField Module Alg RankTwo Shape Square Real Part3
open scoped ENNReal MatrixOrder

variable [Part3.Facts] [Part3.Apps] [Pow2Rule]

/-- Convention 22.3: `0 < g < δ` and `4 ≤ m = 2j ≤ D`, with the numbers `Θ` and `a_0` for `N = 2^k`, `δ` and `D`. -/
structure Scene where
  (k δ g j D : ℕ)
  U : LatData (EN k) (Fin δ)
  P : Par
  mem : g ∈ Set.Ioo 0 δ
  four_le : 4 ≤ 2 * j
  le : 2 * j ≤ D
  numbers : P.For k δ D

namespace Scene

variable (x : Scene)

/-- The indices of the coordinates of `Σ = L_(m,g)`. -/
abbrev I : Type := SST ((2 * x.j) • ω x.δ x.g)

/-- The objects of Convention 21.12 for `Σ`. -/
noncomputable abbrev C := calculus x.U x.mem x.j

noncomputable instance : Under x.k x.I (Fin x.δ) := .of x.U

/-- Forms on the `Σ_α`. -/
abbrev Forms : Type := ∀ α : AlphaEven x.mem (2 * x.j), MForm (EN x.k) (SST α.1.nu)

/-- Lemma 22.17; `𝒮²` is `ord 2`. -/
@[expose] def Reference : Prop :=
  ∀ ψ, AbsLe (x.C.lift₀ (ψ - x.C.psi₀)) (((1 / 4 : ℚ) : EN x.k) • x.C.L'.T) →
    TotLe (((9 / 16 : ℚ) : EN x.k) • x.C.L.T) (x.C.Q ψ) ∧ TotLe (x.C.Q ψ) (((25 / 16 : ℚ) : EN x.k) • x.C.L.T) ∧
    x.C.Q ψ - sqf ψ ∈ x.C.ord 2 ∧ ∀ v, (∀ p ∈ x.C.L.P v, ‖complexValue (atPlace v ψ) p‖ ≤ 5 / 4) ∧
      ∀ p : x.I → ℝ, (fun i => (p i : ℂ)) ∈ x.C.L.P v → 3 / 4 ≤ |atPlace v ψ ⬝ᵥ p|

/-- Lemma 22.18, with the exponent `e` in its last sentence; the forms `A` and `pr_*(B - A)` of the test are returned
with the `f_i`. The only calls are those for random bits. -/
@[expose] def Sketches (e : ℕ) : Prop :=
  ∀ (b : ℚ) (B : Matrix x.I x.I (EN x.k)) (n : ℕ), 0 < b → TotLe 0 B → TotLe B ((b : EN x.k) • x.C.L.T) →
    Near n (x.P.Θ ^ (1 / 4 : ℝ)) →
    (x.C.sketch n b B).Sure ⊤ (fun o => (x.C.IsSketch b B o.1 ∧ o.2 = (meanSq o.1, x.C.proj (B - meanSq o.1))) ∧
      ∀ i, bits (o.1 i) ≤ bits (x.C.L.data, b) ^ e) ∧
    (x.C.sketch n b B).Asks ⊤ (·.isRight) ∧ (x.C.sketch n b B).Expects gauss 0 1 0 2

/-- Proposition 22.19. -/
@[expose] def LowRanks : Prop :=
  ∀ lam F Ψ K₀ (cs : x.Forms) ρ, x.C.LowIn x.P.Θ lam F Ψ K₀ cs ρ →
    Computes (x.C.lowRank x.P.Θ lam F Ψ K₀ cs ρ) fun o => x.C.IsLowRank x.P.Θ lam F Ψ K₀ o.1 o.2

variable (c : MForm (EN x.k) x.I) (cs : x.Forms)

/-- Proposition 22.6, for `μ = λ^(1/2)`. -/
structure Quadrics (μ : ℚ) : Prop where
  /-- `λ^(1/2) ≃ (Θ e^Ω)^(1/2)` -/
  root : Near μ √(x.P.Θ * expOmega x.P.Θ c)
  /-- `Θ e^Ω ≤ λ ≤ 16 Θ e^Ω` -/
  bounds : x.P.Θ * expOmega x.P.Θ c ≤ μ ^ 2 ∧ μ ^ 2 ≤ 16 * (x.P.Θ * expOmega x.P.Θ c)
  /-- (a) to (c) -/
  computes : Computes (x.C.quadric x.P.Θ μ c cs) fun o => x.C.IsQuadric x.P.Θ μ o.1 o.2.1 o.2.2

section Trials

variable (μ : ℚ) (d : Pair x.k x.I) (G : Matrix x.I x.I (EN x.k))

/-- A trial, for the HNF basis `H` of `Σ ∩ J`. -/
noncomputable abbrev trial (H : List (List ℤ)) := x.C.trial x.P x.P.query μ c d G H

open Classical in
/-- For Gaussian sampling oracles and correct rank-two oracles, after every history, a trial ends with a `bad`
result with probability at most `ε`. -/
@[expose] def Fails (H : List (List ℤ)) (bad : List (List ℤ) ⊕ Result x.k x.I (Fin x.δ) → Prop) (ε : ℝ≥0∞) : Prop :=
  (x.trial c μ d G H).Expects (gaussTwo x.P.a₀) 0 0 (fun o => if bad o then 1 else 0) ε

/-- Lemma 22.12, for the law `𝒟` of Definition 22.7. Here and below `r = Θ¹¹` and `λ = μ²`. -/
structure SampleFacts (𝒟 : PMF (dualModule x.C.L.carrierModule)) : Prop where
  /-- (a) -/
  data : d.Valid x.C.L.toHermitianLattice
  norms : ∀ v, supForm (x.C.L.P v) (d.Φ'.map v) ≤ 2 ^ 7 * 2 ^ x.k * x.P.Θ * μ ^ 2 ∧
    v d.uu ≤ 1 / (2 ^ x.k * (x.P.Θ ^ 11) ^ 2)
  /-- (b) -/
  call : ∀ H, (x.trial c μ d G H).Asks ⊤ (Sum.elim (· = .inl (d.inst x.C.L.toHermitianLattice)) ⊤)
  law : (d.inst x.C.L.toHermitianLattice).Valid ∧
    ∀ A : Set (x.I → EN x.k), (d.inst x.C.L.toHermitianLattice).law.prob {y | x.C.L.ofCoords y ∈ A} =
      𝒟.prob {ξ | ↑ξ ∈ A}
  /-- (c) -/
  test : 𝒟.prob {ξ | ¬x.C.SampleTest x.P.Θ μ d ξ} ≤ 1 / 2 ^ 4
  /-- (d); `ν` is the law of the answer of the sampling oracle, given the history -/
  events : ∀ A, data.Determined A → ∀ ν, (d.inst x.C.L.toHermitianLattice).Close ν →
    ν.prob {y | d.reduce (x.C.L.ofCoords y) ∈ A} ≤ 𝒟.prob {ξ | ↑ξ ∈ A} + 1 / 8

/-- Lemma 22.13. -/
structure Divides : Prop where
  /-- (a) -/
  norms : ∀ ξ, x.C.SampleTest x.P.Θ μ d ξ → ∀ v, supFun (x.C.L.P v) (atPlace v (d.circ ξ)) ≤ (x.P.Θ * μ : ℚ)
  metrics : ∀ ξ, TotLe (((2 / 3 : ℚ) : EN x.k) • d.g ξ) (x.P.query (d.t ξ)).gram ∧
    TotLe (x.P.query (d.t ξ)).gram (((3 / 2 : ℚ) : EN x.k) • d.g ξ)
  /-- (b), the hypotheses of Proposition 22.8 (a) that do not depend on the trial: on `a = 3/2 a_0 Θ⁴`, `Υ = 5/4 I`,
  `Υ'' = 3 r Θ² λ` and `(G, Θ λ)` -/
  given : 1 ≤ 3 / 2 * x.P.a₀ * x.P.Θ ^ 4 ∧
    (∀ v, supFun (x.C.L.P v) (atPlace v d.χ) ≤ (5 / 4 * (x.P.Θ ^ 12 * μ) : ℚ)) ∧
    d.r * (x.P.Θ * μ) ^ 2 + (5 / 4 * (x.P.Θ ^ 12 * μ)) ^ 2 / d.r ≤ 3 * x.P.Θ ^ 11 * x.P.Θ ^ 2 * μ ^ 2 ∧
    x.C.L.TraceCond (fun v => d.K.map v) G (x.P.Θ * μ ^ 2)
  /-- (b), the other hypotheses and the bound -/
  form : ∀ ξ ∈ dualModule x.C.L.carrierModule, x.C.SampleTest x.P.Θ μ d ξ → ∀ 𝔥, (x.P.query (d.t ξ)).IsForm x.P.a₀ 𝔥 →
    x.C.Between x.P.Θ d ξ 𝔥 (3 / 2 * x.P.a₀ * x.P.Θ ^ 4) ∧ x.C.L.IsMajorized (x.P.pullback μ d G ξ (d.circ ξ) 𝔥) ∧
    4 * (x.P.pullback μ d G ξ (d.circ ξ) 𝔥).s ≤ c.s / x.P.Θ ^ 2
  /-- (c) -/
  line : ∀ J, x.C.LineTest (expOmega x.P.Θ c) J (x.C.L.intersection J) →
    (∀ z, z ∈ x.C.L.intersection J ↔ yM _ (EN x.k) *ᵥ z ∈ wordMod _ fun _ => (x.C.sub J).1) ∧
      moduleRank (x.C.sub J).1 = x.g ∧
    2 * ((2 * x.j : ℕ) * x.U.lat.metric.degree (x.C.sub J).1) = 2 * x.C.L.metric.degree (x.C.L.intersection J) ∧
    log (expOmega x.P.Θ c) ≤ 2 * x.C.L.metric.degree (x.C.L.intersection J)

/-- Lemma 22.14; its hypothesis is the last one of `Pair.NoLine`. -/
@[expose] def WithoutLine (H' : Metric (EN x.k) x.I) : Prop :=
  (∀ Y : x.C.L.Saturated, moduleRank Y.1 = 1 → H'.degree Y.1 ≤ 0) →
    ∀ H, x.Fails c μ d G H (fun o => ¬∃ c', o = .inr (.inl c')) 2⁻¹

/-- Lemma 22.15, for the line `Y_0 = Σ ∩ E y`; `Υ'' = 3 r Θ² λ`. -/
structure WithLine (y : x.I → EN x.k) : Prop where
  /-- (1) -/
  pure : x.C.Pure y
  degree : log (3 * x.P.Θ ^ 11 * x.P.Θ ^ 2 * μ ^ 2 * exp (-2 * kappa' x.P.Θ)) <
      2 * x.C.L.metric.degree (x.C.L.intersection (.span _ {y})) ∧
    log (expOmega x.P.Θ c) ≤ log (3 * x.P.Θ ^ 11 * x.P.Θ ^ 2 * μ ^ 2 * exp (-2 * kappa' x.P.Θ))
  /-- (2) -/
  image : ∀ ξ ∈ dualModule x.C.L.carrierModule, x.C.SampleTest x.P.Θ μ d ξ → ∀ ℓ, (x.P.query (d.t ξ)).IsLine ℓ →
    d.f ξ *ᵥ y ∈ ℓ
  stays : ∀ H, y ∈ x.C.L.data.read H → 2 ≤ finrank (EN x.k) (x.C.L.data.read H) → (x.trial c μ d G H).Sure ⊤
    (Sum.elim (fun H₁ => y ∈ x.C.L.data.read H₁ ∧ 2 ≤ finrank (EN x.k) (x.C.L.data.read H₁) ∧
      x.C.L.data.read H₁ ≤ x.C.L.data.read H) ⊤)
  throughout : ∀ H, Reach ⊤ (x.trial c μ d G) (x.C.L.data.written ⊤) H →
    y ∈ x.C.L.data.read H ∧ 2 ≤ finrank (EN x.k) (x.C.L.data.read H)
  returns : ∀ J : Submodule (EN x.k) (x.I → EN x.k), y ∈ J → finrank (EN x.k) J ≤ 1 →
    (x.C.afterLine x.P c (x.C.L.data.written J) J).Sure ⊤ fun o => ∃ W, o = .inr (.inr W)
  /-- (3) -/
  progress : ∀ H, y ∈ x.C.L.data.read H → 2 ≤ finrank (EN x.k) (x.C.L.data.read H) →
    x.Fails c μ d G H (fun o => ∃ H₁, o = .inl H₁ ∧
      ¬finrank (EN x.k) (x.C.L.data.read H₁) < finrank (EN x.k) (x.C.L.data.read H)) (15 / 16)

/-- What holds after part 1 of Construction 22.10: Lemmas 22.12 to 22.15, for `H' = q + 2 χ²/𝗄'²`, and the second
assertion of Proposition 22.11. -/
structure Trials : Prop where
  /-- the text before Lemma 22.12: `𝗄'² = 2/9 r Θ⁴ = I² e^(2ϰ')/Υ''`, `ϰ' ≥ 0` and `𝗄' ≤ 𝗄` -/
  numbers : kk' x.P.Θ ^ 2 = 2 / 9 * x.P.Θ ^ 11 * x.P.Θ ^ 4 ∧
    kk' x.P.Θ ^ 2 = (x.P.Θ ^ 12 * μ) ^ 2 * exp (2 * kappa' x.P.Θ) / (3 * x.P.Θ ^ 11 * x.P.Θ ^ 2 * μ ^ 2) ∧
    0 ≤ kappa' x.P.Θ ∧ kk' x.P.Θ ≤ d.kk
  samples : ∃ pos : TotPos d.Φ, x.SampleFacts c μ d G (dualModLaw x.C.L.carrierModule (.ofE d.Φ pos) 0)
  divides : x.Divides c μ d G
  /-- not printed: a trial makes at most two calls and rounds on average, so that it ends -/
  short : ∀ H, (x.trial c μ d G H).Expects (gaussTwo x.P.a₀) 1 1 0 2
  /-- the metric `H' ≥ K` and the two cases -/
  cases : ∃ H' : Metric (EN x.k) x.I, (∀ v, H'.gram v = d.q.map v + (2 / kk' x.P.Θ ^ 2) • sqf (atPlace v d.χ)) ∧
    (∀ v : Place (EN x.k), d.K.map v ≤ H'.gram v) ∧ x.WithoutLine c μ d G H' ∧
    ∀ y ≠ 0, 0 < H'.degree (x.C.L.intersection (.span _ {y})) → x.WithLine c μ d G y
  /-- Proposition 22.11, second assertion; each round of this loop is one trial -/
  number : (loop (x.trial c μ d G) (x.C.L.data.written ⊤)).Expects (gaussTwo x.P.a₀) 0 1 0 (16 * Fintype.card x.I)

end Trials

/-- What holds for an input of an improvement step (Definition 22.5). -/
structure Steps : Prop where
  quadrics : x.Quadrics c cs (lamRoot x.P.Θ c)
  /-- Proposition 22.11, first assertion; the second is `Trials.number` -/
  out : (x.C.descentStep x.P x.P.query cs c).Sure ⊤ (x.C.StepOut x.P c)
  trials : (x.C.quadric x.P.Θ (lamRoot x.P.Θ c) c cs).Sure ⊤ fun o =>
    x.Trials c (lamRoot x.P.Θ c) (pairOf x.P.Θ o.1 o.2.1 o.2.2) o.2.2

/-- Theorem 22.4, with (Improvement) of Proposition 17.9, for `y = e^(Ω_sum)` and `c_Q = 22 log Θ`. A round of the loop
makes at most one improvement step; `s i` is the form after `i` rounds. -/
structure Descends (cs : ∀ α : Pset x.δ x.g x.j, MForm (EN x.k) (SST (nuOf x.g (2 * x.j) α.1))) (y : ℚ) : Prop where
  /-- (Improvement), the outputs -/
  out : (descentOn x.U x.P x.g x.j c cs y).Sure ⊤ (x.C.DescentOut x.P y)
  /-- the number of improvement steps -/
  steps : ∀ (n : ℕ) (s : ℕ → MForm (EN x.k) x.I), (c.normalizationText x.C.L.T : Alg (Two (EN x.k)) _).Out ⊤ (s 0) →
    (∀ i < n, (x.C.descentRound x.P (onEven x.mem cs) y (s i)).Out ⊤ (.inl (s (i + 1)))) →
    (n + 1 : ℝ) ≤ 2 + max 0 (c.logBound - log y)
  /-- `r` and `e^(2ϰ)` depend on `N`, `δ` and `D` only; the bits are those of the lattice and of `e^(2ϰ)` -/
  calls : (descentOn x.U x.P x.g x.j c cs y).Asks ⊤ (Sum.elim ⊤ fun q => q.r = x.P.Θ ^ 11 ∧ q.x = x.P.Θ ^ 4 ∧
    (q.bits : ℝ) ≤ 2 ^ 10 * 2 ^ x.k * (2 ^ x.k + 22 * log x.P.Θ))

end Scene

/-- The results of Section 22 on its algorithms, with the constant `e` of Lemma 22.18. The sentences of (Improvement) on
`c_Q` and the `w_α` are in the marked theorem `descent_rule`; (22.1) is `Const.cQ_le`. -/
structure Results (e : ℕ) : Prop where
  /-- the objects of Convention 21.12 are those that the algorithms compute (Lemma D.1 (b)) -/
  objects : ∀ (x : Scene) 𝒞, (calculusText x.U x.mem x.j : Alg (Two (EN x.k)) _).Out ⊤ 𝒞 ↔ 𝒞 = x.C
  /-- 22.17 -/
  reference : ∀ x : Scene, x.Reference
  /-- 22.18 -/
  sketches : ∀ x : Scene, x.Sketches e
  /-- 22.19 -/
  lowRanks : ∀ x : Scene, x.LowRanks
  /-- 22.6 and 22.11 to 22.15 -/
  steps : ∀ (x : Scene) c cs, x.C.StepIn x.P.Θ c cs → x.Steps c cs
  /-- 22.4 -/
  descends : ∀ (x : Scene) c cs y, Input x.U x.D x.g x.j c cs y → x.Descends c cs y

end QL.Descent

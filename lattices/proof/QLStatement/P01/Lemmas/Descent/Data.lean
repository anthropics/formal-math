/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Three.Descent
public import QLStatement.P01.Lemmas.Descent.Sampling
public import QLStatement.P01.Lemmas.Descent.Filtered

/-! TRUSTED. No machine here. Inputs, outputs and tests of the algorithms of Section 22 of paper 1.

The numbers of Definition 22.2 and Proposition 22.6 are written out: `r = Θ¹¹`, `e^{2ϰ} = Θ⁴`, `e^{c_Q} = Θ²²`,
`𝗄 = r Θ = Θ¹²` and `I = r Θ λ^{1/2} = Θ¹² μ` for `μ = λ^{1/2}`. -/

public section

namespace QL.Descent

open Matrix NumberField Module RankTwo Shape Square Real
open scoped MatrixOrder

/-! ## The numbers -/

/-- `ϰ' = ϰ - log(3/2)/2`, where `e^{2ϰ} = Θ⁴` (the display before Lemma 22.12). -/
@[expose] noncomputable def kappa' (Θ : ℚ) : ℝ := Real.log (Θ ^ 4) / 2 - Real.log (3 / 2) / 2

/-- `𝗄'`, with `𝗄'² = 2/9 r Θ⁴` (the display before Lemma 22.12). -/
@[expose] noncomputable def kk' (Θ : ℚ) : ℝ := √(2 / 9 * Θ ^ 11 * Θ ^ 4)

variable (P : Par) in
/-- Definition 22.2 and Definition 17.7: `Θ ≃ Δ^{C_Θ}` and `a_0 ≃ C_a Θ_0(N)⁴`. -/
structure Par.For (k δ D : ℕ) : Prop where
  theta : Near P.Θ (Delta (2 ^ k) δ D ^ Const.CTheta)
  a₀ : Near P.a₀ (Const.Ca * Theta0 (2 ^ k : ℕ) (2 ^ k : ℕ) ^ 4)

/-- The number `ε = 2⁻⁷/c_*` of the proof of Lemma 22.18. -/
@[expose] noncomputable def epsSk (cStar : ℝ) : ℝ := 1 / (2 ^ 7 * cStar)

/-- Definition 22.2: the lower bounds for the power of two `Θ` that the proofs of Section 22 use (the bound
`Θ ≥ 2^(δ²) a₀` is in `large_of_root`), and `a₀ ≥ 1`. `N` is the degree of the field, `t = t_g`, `R = rk Σ`, `nZ` and
`cStar` are the numbers of Proposition 21.13, `a₀` that of Definition 17.7. -/
structure Large (N t R nZ : ℕ) (cStar a₀ Θ : ℝ) : Prop where
  pow : IsPow2 Θ
  one_le_a₀ : 1 ≤ a₀
  /-- Lemma 22.13 (b) -/
  a₀_le : a₀ ≤ Θ
  /-- Lemma 22.12 (a), Lemma 22.14, and all absolute bounds -/
  field : 2 ^ 32 * (N : ℝ) ^ 2 ≤ Θ
  /-- Lemma 22.12 (c) -/
  tail : 2 ^ (2 * t) * log (80 * N * nZ) * N * (2 ^ 7 * N) ≤ Θ
  /-- Proposition 22.19, Step 2; Proposition 22.6, Step 2 -/
  round : Theta0 N nZ ≤ √Θ
  /-- Proposition 22.6, Step 1 -/
  chi : 4 * 2 ^ t * Theta0 N nZ ≤ Θ
  /-- Proposition 22.19, Step 1 -/
  proj : 64 * cStar ≤ Θ
  /-- Proposition 22.19, Step 3 -/
  rounds : 100 * logb 2 (4 * Θ * R) ≤ √Θ
  /-- Lemma 22.18, Step 3 -/
  signs : ∀ n : ℕ, Θ ^ (1 / 4 : ℝ) ≤ n →
    2 * N * nZ * n * exp (-n / 2 ^ (2 * t + 6)) + 4 * N * nZ * exp (-(epsSk cStar ^ 2 * n) / 32) ≤ 1 / 2

namespace Calculus

section
variable {E : Type} [Field E] [NumberField E] {ι ι' υ 𝒜 : Type} {κ : 𝒜 → Type} [Fintype ι] [Fintype ι'] [Fintype υ]
  [∀ α, Fintype (κ α)] [Fintype 𝒜] [LinearOrder 𝒜] (C : Calculus E ι ι' υ 𝒜 κ)

/-- `𝒮^e` (Convention 21.12). -/
@[expose] noncomputable def ord (e : ℕ) : Submodule E (Matrix ι ι E) := C.fil.on {α | e ≤ C.size α}

/-- `𝒮^{e_*}` (Convention 21.12). -/
noncomputable abbrev high : Submodule E (Matrix ι ι E) := C.ord (eStar C.t)

/-- The coefficients `w_α` (Definition 21.10), for the data `C`; for shapes they are `wOf`. -/
@[expose] def w (α : 𝒜) : ℚ := if C.size α < eStar C.t then C.eps α else (3 * C.j) ^ C.t * C.eps α

/-- The saturated submodule `W` with `Σ ∩ J = (∧^g W)^{⊗ m}` (Construction 22.10, 2 (e)). -/
@[expose] noncomputable def sub (J : Submodule E (ι → E)) : C.U.Saturated := C.U.saturatedCut (C.under J)

end

variable [DegreeFacts] {k : ℕ} {ι ι' υ 𝒜 : Type} {κ : 𝒜 → Type} [Fintype ι] [Fintype ι'] [Fintype υ]
  [∀ α, Fintype (κ α)] [Fintype 𝒜] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [DecidableEq ι']
  [∀ α, DecidableEq (κ α)] (C : Calculus (EN k) ι ι' υ 𝒜 κ)

/-! ## Lemma 22.18, Propositions 22.19 and 22.6 -/

/-- The output of Lemma 22.18. -/
structure IsSketch {n : ℕ} (b : ℚ) (B : Matrix ι ι (EN k)) (f : Fin n → ι → EN k) : Prop where
  sup_le : ∀ v, supForm (C.L.P v) ((meanSq f).map v) ≤ n * b
  near : ∀ v : Place (EN k), NormLe (C.L.T.map v) ((C.proj (B - meanSq f)).map v) (b / 2 ^ 5)

/-- The hypotheses of Proposition 22.19. -/
structure LowIn (Θ lam : ℚ) (F Ψ K₀ : Matrix ι ι (EN k)) (cs : ∀ α, MForm (EN k) (κ α)) (ρ : 𝒜 → ℚ) : Prop where
  lam_pos : 0 < lam
  F_symm : F.IsSymm
  F_val : C.L.HasIntegralValues F
  Ψ_symm : Ψ.IsSymm
  K₀_symm : K₀.IsSymm
  mem : F + Ψ - K₀ ∈ C.high
  lo : TotLe (((lam / 2 : ℚ) : EN k) • C.L.T) K₀
  hi : TotLe K₀ (((2 * lam : ℚ) : EN k) • C.L.T)
  maj : ∀ α ∈ C.highSet, (C.fil.L α).IsMajorized (cs α)
  le_ρ : ∀ α ∈ C.highSet, √Θ * C.eps α * √(cs α).s ≤ ρ α
  sum_le : 2 * ∑ α ∈ C.highSet, ρ α ≤ C.lam₀ lam

/-- The output of Proposition 22.19, with `K = F' + Ψ`. -/
structure IsLowRank (Θ lam : ℚ) (F Ψ K₀ F' G : Matrix ι ι (EN k)) : Prop where
  val : C.L.HasIntegralValues F'
  sub_mem : F' - F ∈ C.high
  pos : TotPos (F' + Ψ)
  lo : TotLe ((C.lam₀ lam : EN k) • C.L.T) (F' + Ψ)
  mem : F' + Ψ - K₀ ∈ C.high
  trace : C.L.TraceCond (fun v => (F' + Ψ).map v) G (Θ * lam)

/-- Majorized forms on the `Σ_α`, `α ∈ 𝒫_j`, whose bounds have logarithms that satisfy (17.3) with `x` on the right. -/
structure Pieces (cs : ∀ α, MForm (EN k) (κ α)) (x : ℚ) : Prop where
  maj : ∀ α, α ≠ ⊥ → (C.fil.L α).IsMajorized (cs α)
  sum_le : ∑ α with α ≠ ⊥, C.w α * Real.exp ((cs α).logBound / 2) ≤ x

/-- Definition 22.5: an input of an improvement step. -/
structure StepIn (Θ : ℚ) (c : MForm (EN k) ι) (cs : ∀ α, MForm (EN k) (κ α)) : Prop extends
    C.Pieces cs (expOmega Θ c) where
  majL : C.L.IsMajorized c
  pow : IsPow2 c.s

/-- The output of Proposition 22.6, for `μ = λ^{1/2}`, `I = Θ¹² μ` and `K = q + χ²/𝗄²`. In (c) the line `𝔠 y₀` is
`Σ ∩ E y₀`. -/
structure IsQuadric (Θ μ : ℚ) (q : Matrix ι ι (EN k)) (χ : ι → EN k) (G : Matrix ι ι (EN k)) : Prop where
  symm : q.IsSymm
  val : C.L.HasIntegralValues q
  mem : χ ∈ dualModule C.L.carrierModule
  pos : TotPos (q + chiSq Θ χ)
  /-- (a) -/
  flag : ∀ y, C.IsFlag y → y ⬝ᵥ q *ᵥ y = 0
  sup_le : ∀ v, supFun (C.L.P v) (atPlace v χ) ≤ 5 / 4 * (Θ ^ 12 * μ)
  le_abs : ∀ v, ∀ x : ι → ℝ, (fun i => (x i : ℂ)) ∈ C.L.P v → 3 / 4 * (Θ ^ 12 * μ) ≤ |atPlace v χ ⬝ᵥ x|
  /-- (b) -/
  trace : C.L.TraceCond (fun v => (q + chiSq Θ χ).map v) G (Θ * μ ^ 2)
  /-- (c) -/
  lines : ∀ y, y ≠ 0 → 0 < (Metric.ofE _ pos).degree (C.L.intersection (.span _ {y})) → C.Pure y

/-! ## The tests of a trial; the outputs of the improvement step and of the improvement procedure -/

/-- `F = 𝔥 ∘ f` is an `𝓞`-valued symmetric form with `χ²/𝗄² ≤ F ≤ a 𝔤_ξ ∘ f`, as in Proposition 22.8 (a). -/
structure Between (Θ : ℚ) (d : Pair k ι) (ξ : ι → EN k) (𝔥 : Matrix (Fin 2) (Fin 2) (EN k)) (a : ℚ) : Prop where
  valued : C.L.HasIntegralValues (d.pull ξ 𝔥)
  symm : (d.pull ξ 𝔥).IsSymm
  lower : TotLe (chiSq Θ d.χ) (d.pull ξ 𝔥)
  upper : TotLe (d.pull ξ 𝔥) ((a : EN k) • d.pull ξ (d.g ξ))

/-- The test 2 (b) of Construction 22.10: `± ι_0(ξ°) ≤ Θ λ^{1/2} T'`. -/
@[expose] def SampleTest (Θ μ : ℚ) (d : Pair k ι) (ξ : ι → EN k) : Prop :=
  AbsLe (C.lift₀ (d.circ ξ)) (((Θ * μ : ℚ) : EN k) • C.L'.T)

/-- The tests 2 (e) of Construction 22.10 for `Y = Σ ∩ J`, whose span is `J`, and `x = e^Ω`: `Y` is a line `𝔠 y_0` with
`2 deg_T Y ≥ Ω`, and `R_α(y_0 ⊗ y_0) = 0` for `α ∈ 𝒫_j`. -/
structure LineTest [Enumeration ι] (x : ℚ) (J : Submodule (EN k) (ι → EN k)) (Y : Submodule (𝓞 (EN k)) (ι → EN k)) :
    Prop where
  finrank_eq : finrank (EN k) J = 1
  le_deg : expDeg C.L.T Y * x ^ 2 ^ k ≤ 1
  basis : C.Pure ((C.L.data.rows (C.L.data.written J)).headD 0)

/-- `W = U ∩ S` is a saturated submodule of rank `g` with `2 m deg W ≥ log x`. -/
@[expose] def Found (x : ℚ) (S : Submodule (EN k) (υ → EN k)) : Prop :=
  moduleRank (C.U.saturatedCut S).1 = C.g ∧ Real.log x ≤ 2 * (2 * C.j : ℕ) * C.U.metric.degree (C.U.saturatedCut S).1

variable [Enumeration ι] [Enc ι] [under : Under k ι υ] (P : Par) (x : ℚ)

/-- The outputs of Proposition 22.11. -/
@[expose] def StepOut (c : MForm (EN k) ι) : Result k ι υ → Prop :=
  Sum.elim (fun c' => C.L.IsMajorized c' ∧ Normalized C.L c' ∧ c'.s = c.s / P.Θ ^ 2) (C.Found (expOmega P.Θ c))

/-- The outputs in (Improvement) of Proposition 17.9, with `c_Q = 22 log Θ`. -/
@[expose] def DescentOut : Result k ι υ → Prop :=
  Sum.elim (fun c' => C.L.IsMajorized c' ∧ Normalized C.L c' ∧ c'.logBound ≤ Real.log x + 22 * Real.log P.Θ) (C.Found x)

end Calculus

variable [WeylFacts] [FlagFacts] [DegreeFacts] [Part3.Apps] [Pow2Rule] {k δ : ℕ} (U : LatData (EN k) (Fin δ))

/-- The input of the improvement procedure in (Improvement) of Proposition 17.9, with (17.3), in terms of shapes; for
the objects of Convention 21.12 the same is `Calculus.Pieces`. -/
structure Input (D g j : ℕ) (c : MForm (EN k) (SST ((2 * j) • ω δ g)))
    (cs : ∀ α : Pset δ g j, MForm (EN k) (SST (nuOf g (2 * j) α.1))) (x : ℚ) : Prop where
  mem : g ∈ Set.Ioo 0 δ
  four_le : 4 ≤ 2 * j
  le : 2 * j ≤ D
  maj : (U.weylN _).IsMajorized c
  pieces : ∀ α, (U.weylN _).IsMajorized (cs α)
  pow : IsPow2 x
  hyp : ∑ α : Pset δ g j, wOf δ g j (fun α => epsNear δ g (2 * j) α) α * exp ((cs α).logBound / 2) ≤ x

end QL.Descent

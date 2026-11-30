/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Lemmas.Notions
public import QLStatement.P03.Text.One.Estimation

/-! TRUSTED. Paper 3: the estimators of Definition 11.2, their finite-precision versions, Lemma A.2. Nothing is
assumed. -/

public section

namespace QL.P03

open MeasureTheory ProbabilityTheory Real Matrix
open scoped InnerProductSpace

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {J : ℕ}

/-- The Rayleigh distribution with scale parameter `(2π)^(-1/2)`. -/
@[expose] noncomputable def rayleigh : Measure ℝ :=
  (volume.restrict (Set.Ici 0)).withDensity fun x => .ofReal (2 * π * x * exp (-π * x ^ 2))

/-- The distribution of the index: `Pr[j = i] = |α_i| / (i C_J)` (indices from 0). -/
@[expose] noncomputable def indexLaw (J : ℕ) : Measure (Fin J) :=
  ∑ i, ENNReal.ofReal (indexProb J i) • Measure.dirac i

/-- The random variables of Definition 11.2. -/
abbrev Draw (V : Type) (J : ℕ) : Type := Vars ℝ V (Fin J)

/-- A uniform bit. -/
noncomputable abbrev coin : Measure Bool := uniformOn Set.univ

/-- The joint distribution of `ϱ, y, ς₁`; the value `y = 1`, of probability zero, is left out. -/
noncomputable abbrev signLaw : Measure ((ℝ × ℝ) × Bool) := (rayleigh.prod (volume.restrict (Set.Ico 0 1))).prod coin

variable (V J) in
/-- The joint distribution of `ξ`; `ϱ', ς₂`; `ς₃, j`. -/
noncomputable abbrev restLaw : Measure (V × (ℝ × Bool) × Bool × Fin J) :=
  (gaussianMeasure V 1).prod ((rayleigh.prod coin).prod (coin.prod (indexLaw J)))

variable (V J) in
/-- The joint distribution of all variables: they are independent. -/
@[expose] noncomputable def drawLaw : Measure (Draw V J) := signLaw.prod (restLaw V J)

namespace Draw

variable (d : Draw V J)

/-- `σ = ς₁ y ϱ` -/
@[expose] def σ : ℝ := sgnB d.s₁ * d.y * d.ϱ

/-- `ξ^μ = ξ + (ς₂ ϱ' - ⟪ξ, μ⟫) μ` -/
@[expose] noncomputable def ξμ (μ : V) : V := d.ξ + (sgnB d.s₂ * d.ϱ' - ⟪d.ξ, μ⟫_ℝ) • μ

end Draw

/-- P03 Definition 11.2: an estimator queries `f` at `point d`; its value is `value d χ` for the answer `χ`. -/
structure Estimator (V : Type) (J : ℕ) : Type where
  point : Draw V J → V
  value : Draw V J → Bool → ℤ

/-- The expectation of the value. -/
@[expose] noncomputable def Estimator.mean (E : Estimator V J) (f : V → ℝ) : ℝ :=
  ∫ d, ∫ χ, (E.value d χ : ℝ) ∂answerLaw f (E.point d) ∂drawLaw V J

/-- P03 (Gradient). -/
@[expose] noncomputable def gradEst (ζ μ : V) : Estimator V J :=
  ⟨fun d => d.σ • ζ + d.ξμ μ, fun d χ => sgnB d.s₁ * sgnB d.s₂ * sgnB χ⟩

/-- P03 (Extrapolation); for `g = false` with `1` in place of all `ϑ_j`. -/
@[expose] noncomputable def extraEst (g : Bool) (t ζ : V) : Estimator V J :=
  ⟨fun d => ((sgnB d.s₃ * ((d.j : ℕ) + 1 : ℕ) : ℤ) : ℝ) • t + d.σ • ζ + √(vth g J d.j) • d.ξ,
    fun d χ => sgnB d.s₃ * SignType.sign (alpha J d.j) * sgnB d.s₁ * sgnB χ⟩

end

variable {n : ℕ}

namespace Est

variable (e : Est n)

/-- The space `V_ψ`. -/
abbrev V : Type := e.ψ.V e.B e.τ2

/-- The estimator, for the target `t` in the case of (Extrapolation). -/
@[expose] noncomputable def ideal (t : e.V) : Estimator e.V e.J :=
  match e.kind with
  | .inl μ => gradEst (e.ψ.zeta e.B e.τ2 e.w) (‖e.ψ.pt e.B e.τ2 μ‖⁻¹ • e.ψ.pt e.B e.τ2 μ)
  | .inr (g, _) => extraEst g t (e.ψ.zeta e.B e.τ2 e.w)

/-- The hypotheses of Lemma A.2. -/
structure Valid (p : ℕ) (t : e.V) : Prop where
  data : Data e.B e.τ2
  bounded : Bounded e.B e.τ2 e.ψ e.hψ
  J : 1 ≤ e.J
  h : 1 ≤ e.h
  lower : 0.45 ≤ ‖e.ψ.zeta e.B e.τ2 e.w‖ ^ 2
  upper : ‖e.ψ.zeta e.B e.τ2 e.w‖ ^ 2 ≤ 0.5
  kind : e.kind.elim (· ≠ 0) fun x => ∀ i, |x.2 i - Sp.co t i| ≤ 2⁻¹ ^ hOne n p e.J e.h e.hψ

end Est

/-- The grid point on which `𝒟` is run for a query to `a_ψ` at `x`, with the uniform point `z'` (Section 11.1). -/
@[expose] noncomputable def Rep.gridAt (ψ : Rep ℚ n) {G : Matrix (Fin ψ.k) (Fin ψ.k) ℝ} (p : ℕ) (x : Sp G)
    (z : Fin (n - ψ.k) → ℝ) : Grid p n :=
  roundP p (ψ.invT.map (↑) *ᵥ glue ψ.k (Sp.co x) z)

/-- P03 Definition A.1: `F` is a finite-precision version with error probability `ε` of the estimator `E`. -/
@[expose] def IsFinite {B τ2 J} (ψ : Rep ℚ n) (p : ℕ) (E : Estimator (ψ.V B τ2) J) (F : CoinMap (Shot (Grid p n)))
    (ε : ℝ) : Prop :=
  F.Near (fun s x => s.1 = ψ.gridAt p (E.point x.1) x.2 ∧ ∀ χ, sgnB (s.sign χ) = E.value x.1 χ)
    ((drawLaw _ J).prod (cube _)) ε

/-- P03 Lemma A.2. The program is given the objects `e` and `p` of Definition A.1 and the bits `ω`; `t` is the exact
target; `C` and `d` are the degrees of the polynomials for the time and for the length of `ω`. -/
@[expose] def FiniteVersions (V : Crypto.Prog Empty Empty) (C d : ℕ) : Prop := PolyTime V C ∧ ∃ _ : Reals,
  ∀ (n p : ℕ) (e : Est n) (t : e.V), e.Valid p t →
    IsFinite e.ψ p (e.ideal t) (e.finite p) (2⁻¹ ^ e.h) ∧
    (e.finite p).len ≤ ((bitsOf (e, UnaryNumber.mk p)).length + 2) ^ d ∧
    ∀ ω, MapsBy V C (e, UnaryNumber.mk p, ω) (e.finiteText p ω) ∧ Maps V C (e, UnaryNumber.mk p, ω) ((e.finite p).run ω)

end QL.P03

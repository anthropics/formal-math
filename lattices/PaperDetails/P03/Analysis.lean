/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P03.Acceptance
public import PaperDetails.P03.Torus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Batteries.Data.BitVec.Basic
public import Mathlib.Data.FinEnum

/-! Paper 3, Sections 7 to 10 and 13.3: gradients, the decoding algorithm with real numbers, and entropy.
`gaussianMeasure V s` is the continuous Gaussian `ν_s`. -/

@[expose] public section

namespace QL.P03

open Matrix MeasureTheory Real Filter
open ProbabilityTheory Module
open scoped InnerProductSpace

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {m : ℕ}

/-- `F_t = F * ν_(√t)` -/
noncomputable def gaussianConvolution (t : ℝ) (F : V → ℝ) (x : V) : ℝ := ∫ z, F (x - z) ∂gaussianMeasure V √t

/-- `f^ζ(x) = ∫ f(x + s ζ) w(s) ds` with `w(s) = sgn(s) ν₁((|s|, ∞))` (Definition 7.2). -/
noncomputable def lineIntegral (f : V → ℝ) (ζ x : V) : ℝ :=
  ∫ s : ℝ, f (x + s • ζ) * (s.sign * (gaussianMeasure ℝ 1).real (Set.Ioi |s|))

/-- `g_f(ζ) = ∇(f^ζ * ν₁)(0)` (Definition 7.2). -/
noncomputable def lineGradient (f : V → ℝ) (ζ : V) : V := gradient (gaussianConvolution 1 (lineIntegral f ζ)) 0

/-- The map `G` with the rows `g_f(ζ₁), …, g_f(ζ_m)`. -/
noncomputable def gradientMap (f : V → ℝ) (ζ : Fin m → V) (u : V) : EuclideanSpace ℝ (Fin m) :=
  .toLp 2 fun i => ⟪lineGradient f (ζ i), u⟫_ℝ

/-- A system of gradients with parameter `θ` for `f` (Definition 8.5). The `i`-th row of `Ĝ` is `Ĝ* 𝐞_i`, and the last
clause bounds the Frobenius norm of `Ĝ - G`. -/
def IsGradientSystem (f : V → ℝ) (θ : ℝ) (ζ : Fin m → V) (Ĝ : V →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) : Prop :=
  0 < θ ∧ (∀ i, 0.45 ≤ ‖ζ i‖ ^ 2 ∧ ‖ζ i‖ ^ 2 ≤ 0.5) ∧ (∀ x, 3 / 4 * θ * ‖x‖ ≤ ‖Ĝ x‖) ∧
    √(∑ i, ‖Ĝ.adjoint (.single i 1) - lineGradient f (ζ i)‖ ^ 2) ≤ θ / 400

/-- The weight `α_j` of Lemma 9.2 for the nodes `w_i = (i / 2J)²`, `1 ≤ i ≤ J`. -/
noncomputable def extrapolationWeight (J j : ℕ) : ℝ :=
  let w (i : ℕ) : ℝ := (i / (2 * J)) ^ 2
  (1 - w j ^ 2) * ∏ i ∈ (Finset.Icc 1 J).erase j, w i * (1 - w i * w j) / (w i - w j)

/-- The vector of the extrapolated central differences `∑ α_j / 2j · (F_(ϑ_j)(j u) - F_(ϑ_j)(-j u))` of the functions
`F = f^(ζ_i)` (Definition 9.3). -/
noncomputable def centralDifferences (ϑ : ℕ → ℝ) (J : ℕ) (f : V → ℝ) (ζ : Fin m → V) (u : V) :
    EuclideanSpace ℝ (Fin m) :=
  .toLp 2 fun i => ∑ j ∈ Finset.Icc 1 J, extrapolationWeight J j / (2 * j) *
    (gaussianConvolution (ϑ j) (lineIntegral f (ζ i)) ((j : ℝ) • u) -
      gaussianConvolution (ϑ j) (lineIntegral f (ζ i)) (-((j : ℝ) • u)))

/-- `Y^g`, for Gaussian vectors: `ϑ_j = 1 - j²/4J²`. -/
noncomputable def gaussianDifferences (J : ℕ) : (V → ℝ) → (Fin m → V) → V → EuclideanSpace ℝ (Fin m) :=
  centralDifferences (fun j => 1 - j ^ 2 / (4 * J ^ 2)) J

/-- `Y^w`, for the worst case: `ϑ_j = 1`. -/
noncomputable def worstCaseDifferences (J : ℕ) : (V → ℝ) → (Fin m → V) → V → EuclideanSpace ℝ (Fin m) :=
  centralDifferences (fun _ => 1) J

/-- The pseudoinverse `Ĝ⁺ = (Ĝ* Ĝ)⁻¹ Ĝ*`. -/
noncomputable def pseudoinverse (Ĝ : V →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (Y : EuclideanSpace ℝ (Fin m)) : V :=
  Ring.inverse (Ĝ.adjoint ∘ₗ Ĝ : End ℝ V) (Ĝ.adjoint Y)

variable (f : V → ℝ) (θ : ℝ) (ζ : Fin m → V) (Ĝ : V →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (J : ℕ)

/-- The two inequalities (10.2) for an error vector `u`; `r = 1 / 2J`. -/
def IsGoodError (u : V) : Prop :=
  ‖gaussianDifferences J f ζ u - gradientMap f ζ u‖ ≤ 1 / 4 * θ * (1 / (2 * J)) ∧
    ‖gradientMap f ζ u - Ĝ u‖ ≤ 1 / 4 * θ * (1 / (2 * J))

/-- `z₀, …, z_N` are the points of steps 1 and 2 of Algorithm 10.2 on the target `t`, in a run whose estimates `Ŷ` are
accurate: each is within `θ r / 8` of the vector that it estimates. -/
def IsAccurateDecodingRun (N : ℕ) (t : V) (z : ℕ → V) : Prop :=
  (∃ Ŷ, ‖Ŷ - gaussianDifferences J f ζ t‖ ≤ 1 / 8 * θ * (1 / (2 * J)) ∧ z 0 = pseudoinverse Ĝ Ŷ) ∧
  ∀ i < N, ∃ Ŷ, ‖Ŷ - worstCaseDifferences J f ζ ((2 ^ i : ℝ) • (t - z i))‖ ≤ 1 / 8 * θ * (1 / (2 * J)) ∧
    z (i + 1) = z i + (2 ^ i : ℝ)⁻¹ • pseudoinverse Ĝ Ŷ

/-- The setting of Section 10: `(c_j)` is a basis of `V`, of dimension `k ≥ 1`, and generates the lattice `M`; `f` is
an acceptance function on `V/M*` with the system of gradients `(ζ; Ĝ)`; the integer `J ≥ 1` satisfies (10.1). -/
def IsDecodingSetting {k : ℕ} (c : Basis (Fin k) ℝ V) : Prop :=
  1 ≤ k ∧ IsAcceptanceFunction f ∧ (∀ v ∈ Euclid.dual (spannedLattice c), ∀ x, f (x + v) = f x) ∧
    IsGradientSystem f θ ζ Ĝ ∧ 1 ≤ J ∧ (J.factorial : ℝ) ^ 2 / (2 * J) ^ (2 * J) ≤ θ / (70 * √m)

end

section
variable {n : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}

/-- The differential entropy `-∫ ϖ ln ϖ dz` of a measure with the density `ϖ`. It is read only for continuous positive
densities, for which the integral exists. -/
noncomputable def differentialEntropy (dz μ : Measure (QuotientTorus L)) : ℝ :=
  -∫ z, (μ.rnDeriv dz z).toReal * log (μ.rnDeriv dz z).toReal ∂dz

/-- The Kullback–Leibler divergence `∫ ϖ ln (ϖ / ϖ') dz` of measures with the densities `ϖ`, `ϖ'`. It is read only for
continuous positive densities. -/
noncomputable def relativeEntropy (dz μ μ' : Measure (QuotientTorus L)) : ℝ :=
  ∫ z, (μ.rnDeriv dz z).toReal * log ((μ.rnDeriv dz z).toReal / (μ'.rnDeriv dz z).toReal) ∂dz

end

end QL.P03

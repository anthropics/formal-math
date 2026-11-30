/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P04.Model
public import QLStatement.Base.Math.RealMatrix

/-! TRUSTED; no machine here. Paper 4: notions that the lemmas of Sections 2, 4, 6, 7 and A.4 read. -/

public section

namespace QL.P04

open MeasureTheory Matrix Metric Real
open scoped MatrixOrder

/-- Section 2.1: `√Σ ≥ η_ε(L)`, for a lattice `L` and a positive definite `Σ`. -/
@[expose] def Smooths {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : V →L[ℝ] V) (ε : ℝ)
    (L : Submodule ℤ V) : Prop := ∑' w : ((Euclid.dual L : Set V) \ {0} : Set V), exp (-π * inner ℝ w.1 (S w)) ≤ ε

section
variable {ι : Type} [Fintype ι]

/-- The derivative `∂_v^j a(x)`. -/
@[expose] noncomputable def dirD {V : Type} [AddCommGroup V] [Module ℝ V] (j : ℕ) (a : V → ℝ) (x v : V) : ℝ :=
  iteratedDeriv j (fun ξ : ℝ => a (x + ξ • v)) 0

/-- `u(x) = E P(x + g)` for a Gaussian vector `g` of width 1. -/
@[expose] noncomputable def average (P : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∫ g, P (x + g) ∂Measure.pi fun _ => Common.realGaussian 1

/-- The extension `u(z) = ∫ P(y) ρ(y - z) dy` to complex arguments. -/
@[expose]
noncomputable def averageC (P : (ι → ℝ) → ℝ) (z : ι → ℂ) : ℂ := ∫ y, P y * Complex.exp (-π * ∑ i, (y i - z i) ^ 2)

end

/-- `a(x) = E φ(x + σ A^(-1/2) G; A, ζ)` for independent `A ∼ 𝒲_R(e² I_n)`, `G` of width 1 and `ζ ∼ μ`, with the widths
`e` and `σ` of block `l - 1`; `μ` is a probability distribution and `l ≥ 1`. -/
@[expose]
def Par.Represents (P : Par) (l : ℕ) {f : ℕ} (a : Matrix (Fin P.n) (Fin f) ℝ → ℝ) {Z : Type} [MeasurableSpace Z]
    (μ : Measure Z) (φ : Matrix (Fin P.n) (Fin f) ℝ × Matrix (Fin P.n) (Fin P.n) ℝ × Z → ℝ) : Prop :=
  Measurable φ ∧ (∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ x, a x =
    ∫ y, φ (x + (P.σ (l - 1) : ℝ) • ((CFC.sqrt y.1)⁻¹ * y.2.1), y.1, y.2.2)
      ∂(wishartLaw P.R ((P.e (l - 1) : ℝ) ^ 2 • 1)).prod ((gaussMat (Fin P.n) (Fin f)).prod μ)

/-- The gradient: the matrix of the partial derivatives. -/
@[expose]
noncomputable def grad {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (a : Matrix ι κ ℝ → ℝ) (x : Matrix ι κ ℝ) :
    Matrix ι κ ℝ := .of fun i j => dirD 1 a x (single i j 1)

/-- The assertions of Lemma 4.8; `abs_le` is the bound on the strip at `ξ = 0`. -/
structure Analytic {ι κ : Type} [Fintype ι] [Fintype κ] (a : Matrix ι κ ℝ → ℝ) : Prop where
  strip : ∀ x v, frob v = 1 → ∃ (U : ℂ → ℂ) (w : ℝ), 1 < w ∧ DifferentiableOn ℂ U {ξ | |ξ.im| < w} ∧
    (∀ ξ : ℝ, U ξ = a (x + ξ • v)) ∧ ∀ ξ : ℂ, |ξ.im| ≤ 1 → ‖U ξ‖ ≤ 2
  deriv : ∀ x v, frob v = 1 → ∀ j, |dirD j a x v| ≤ 2 * j.factorial
  contDiff : ContDiff ℝ 2 fun v => a (Matrix.ofPairs v)
  abs_le : ∀ x, |a x| ≤ 2

/-- The nodes `δ_i`. -/
@[expose] noncomputable def node (J i : ℕ) : ℝ := i ^ 2 / (4 * J ^ 2)

/-- The coefficients `ν_i`. -/
@[expose] noncomputable def weight (J i : ℕ) : ℝ :=
  (-1) ^ (i + 1) * (8 * J ^ 2 / i ^ 2) * (J.factorial ^ 2 / ((J - i).factorial * (J + i).factorial))

/-- `ψ` is holomorphic on the disk `|ξ| < 1/2`, has real values at real numbers, and `|ψ| ≤ c`. -/
structure OnDisk (c : ℝ) (ψ : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ ψ (ball 0 (1 / 2))
  real : ∀ x : ℝ, |x| < 1 / 2 → (ψ x).im = 0
  bound : ∀ ξ ∈ ball (0 : ℂ) (1 / 2), ‖ψ ξ‖ ≤ c

/-- `‖P w‖ ≥ (3/2) ‖w‖` for `w ∈ 𝒜^⊥`. -/
@[expose] def Expands {ι : Type} [Fintype ι] (P : Matrix ι ι ℝ) (𝒜 : Submodule ℝ (ι → ℝ)) : Prop :=
  ∀ w, (∀ a ∈ 𝒜, a ⬝ᵥ w = 0) → 3 / 2 * norm₂ w ≤ norm₂ (P *ᵥ w)

/-- `φ_c(N̄)` -/
@[expose] noncomputable def phi {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (N : Matrix ι ι ℝ) : ℝ :=
  log (1 + c • N⁻¹).det

/-- The multiple of `2^(-P)` that is nearest to `y`. -/
@[expose] noncomputable def roundP (P : ℕ) (y : ℝ) : ℝ := round (2 ^ P * y) / 2 ^ P

end QL.P04

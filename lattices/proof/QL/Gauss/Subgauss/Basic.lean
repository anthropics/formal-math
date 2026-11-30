/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.TwoSteps
import QL.Prob.Pmf.Mean
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # Subgaussian random vectors, also up to a factor; linear images -/

public section

namespace QL

section
open Real MeasureTheory
open scoped InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {α : Type}

/-- The random vector `X` is subgaussian with parameter `s`. The notion has its meaning for measurable `X`. -/
@[expose] def Subgauss {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → F) (s : ℝ) : Prop :=
  ∀ a : F, ∫⁻ ω, ENNReal.ofReal (exp (2 * π * ⟪a, X ω⟫_ℝ)) ∂P ≤ ENNReal.ofReal (exp (π * s ^ 2 * ‖a‖ ^ 2))

/-- The same on a discrete probability space. -/
@[expose] def PSubgauss (μ : PMF α) (X : α → F) (s : ℝ) : Prop := @Subgauss F _ _ α ⊤ (@PMF.toMeasure α ⊤ μ) X s

end

open Real MeasureTheory
open scoped InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {α : Type} {s : ℝ}

/-- `X` is subgaussian with parameter `s` up to the factor `B` (`δ`-subgaussian for `B = e^δ` [MP12]). -/
@[expose] def SubgaussUpTo {Ω : Type} [MeasurableSpace Ω] (B : ℝ) (P : Measure Ω) (X : Ω → F) (s : ℝ) : Prop :=
  ∀ a : F, ∫⁻ ω, ENNReal.ofReal (exp (2 * π * ⟪a, X ω⟫_ℝ)) ∂P ≤ ENNReal.ofReal (B * exp (π * s ^ 2 * ‖a‖ ^ 2))

/-- The same on a discrete probability space. -/
@[expose] def PSubgaussUpTo (B : ℝ) (μ : PMF α) (X : α → F) (s : ℝ) : Prop :=
  @SubgaussUpTo F _ _ α ⊤ B (@PMF.toMeasure α ⊤ μ) X s

theorem subgaussUpTo_one {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → F} :
    SubgaussUpTo 1 P X s ↔ Subgauss P X s := by simp only [SubgaussUpTo, Subgauss, one_mul]

alias ⟨SubgaussUpTo.one, Subgauss.upTo⟩ := subgaussUpTo_one

theorem psubgaussUpTo_one {μ : PMF α} {X : α → F} : PSubgaussUpTo 1 μ X s ↔ PSubgauss μ X s :=
  @subgaussUpTo_one F _ _ s α ⊤ _ X

alias ⟨PSubgaussUpTo.one, PSubgauss.upTo⟩ := psubgaussUpTo_one

theorem psubgaussUpTo_iff {B : ℝ} {μ : PMF α} {X : α → F} : PSubgaussUpTo B μ X s ↔ ∀ a : F,
    ∑' x, μ x * .ofReal (exp (2 * π * ⟪a, X x⟫_ℝ)) ≤ .ofReal (B * exp (π * s ^ 2 * ‖a‖ ^ 2)) := by
  simp only [PSubgaussUpTo, SubgaussUpTo, @PMF.lintegral_toMeasure α ⊤]

theorem psubgauss_iff {μ : PMF α} {X : α → F} : PSubgauss μ X s ↔ ∀ a : F,
    ∑' x, μ x * .ofReal (exp (2 * π * ⟪a, X x⟫_ℝ)) ≤ .ofReal (exp (π * s ^ 2 * ‖a‖ ^ 2)) := by
  simp only [← psubgaussUpTo_one, psubgaussUpTo_iff, one_mul]

theorem PSubgaussUpTo.of_hasSum {B : ℝ} {μ : PMF α} {X : α → F}
    (h : ∀ a : F, ∃ m ≤ B * exp (π * s ^ 2 * ‖a‖ ^ 2), HasSum (fun x => μ.real x * exp (2 * π * ⟪a, X x⟫_ℝ)) m) :
    PSubgaussUpTo B μ X s := psubgaussUpTo_iff.2 fun a =>
  have ⟨_, le, sum⟩ := h a
  (PMF.tsum_mul_ofReal (fun _ => (exp_pos _).le) sum).le.trans (ENNReal.ofReal_le_ofReal le)

variable [FiniteDimensional ℝ F]

namespace SubgaussUpTo

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → F} {B : ℝ}
  (h : SubgaussUpTo B P X s)
include h

omit [FiniteDimensional ℝ F] in
theorem one_le : 1 ≤ B := by simpa using h 0

/-- The image under a linear map of norm at most `c`. -/
theorem comp {F' : Type} [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] (Φ : F →ₗ[ℝ] F')
    {c : ℝ} (hΦ : ∀ x, ‖Φ x‖ ≤ c * ‖x‖) : SubgaussUpTo B P (fun ω => Φ (X ω)) (c * s) := fun a => by
  have hB := h.one_le
  simp only [← Φ.adjoint_inner_left]
  refine (h _).trans (ENNReal.ofReal_le_ofReal ?_)
  have schwarz := (real_inner_le_norm a _).trans (mul_le_mul_of_nonneg_left (hΦ (Φ.adjoint a)) (norm_nonneg a))
  rw [← Φ.adjoint_inner_left, real_inner_self_eq_norm_sq] at schwarz
  have : ‖Φ.adjoint a‖ ^ 2 ≤ (c * ‖a‖) ^ 2 := by nlinarith [sq_nonneg (‖Φ.adjoint a‖ - c * ‖a‖)]
  gcongr B * exp ?_
  exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring)

omit [IsProbabilityMeasure P] in
/-- The component in a subspace. -/
theorem proj (V : Submodule ℝ F) : SubgaussUpTo B P (fun ω => V.orthogonalProjectionOnto (X ω)) s := fun a => by
  simpa only [V.inner_orthogonalProjectionOnto_eq_of_mem_left, ← Submodule.norm_coe] using h a

end SubgaussUpTo

end QL

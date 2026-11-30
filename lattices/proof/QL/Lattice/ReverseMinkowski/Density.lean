/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Op.Covariance
public import QL.Gauss.Subgauss.Basic
public import QL.Analysis.Fourier.Exp
import QL.Gauss.Subgauss.LogConcave
import QL.Lattice.Torus.Density
import QL.Lattice.Torus.Character

/-! # The density `ρ_A(x) / (det Γ · ρ_A(Γ + x))`

The first part of the proof of [LRR26, Theorem 1.1]. -/

public section

namespace QL.ReverseMinkowski

open Real MeasureTheory Operator Euclid
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Γ : Submodule ℤ V} {A : Op V}

/-- `f(x) = ρ_A(x) / (det Γ · ρ_A(Γ + x))` -/
private noncomputable def density (Γ : Submodule ℤ V) (A : Op V) (x : V) : ℝ :=
  (covolume Γ)⁻¹ * (rhoOp A x / rhoOpCoset A Γ x)

private theorem density_neg (x : V) : density Γ A (-x) = density Γ A x := by
  have weight (y : V) : rhoOp A (-y) = rhoOp A y := by rw [rhoOp, qf_neg_right, rhoOp]
  have mass : rhoOpCoset A Γ (-x) = rhoOpCoset A Γ x := by
    rw [rhoOpCoset, ← (Equiv.neg Γ).tsum_eq]
    exact tsum_congr fun v => by rw [← weight, Equiv.neg_apply, Submodule.coe_neg, ← neg_add, neg_neg]
  rw [density, weight, mass, density]

variable [FiniteDimensional ℝ V]

section
variable (h : IsDiscreteLattice Γ) (hA : IsPositiveDefinite A)
include h hA

private theorem density_pos (x : V) : 0 < density Γ A x :=
  mul_pos (inv_pos.2 h.covol_pos) (div_pos (rhoOp_pos A x) (rhoOpCoset_pos h hA x))

/-- The sum over every coset is `1 / det Γ`, as the denominator is periodic. -/
private theorem hasSum_density (y : V) : HasSum (fun v : Γ => density Γ A (v + y)) (covolume Γ)⁻¹ := by
  have periodic (v : Γ) : rhoOpCoset A Γ (v + y) = rhoOpCoset A Γ y :=
    add_comm y v ▸ periodic_tsum (rhoOp A) v v.2 y
  have shares := ((summable_rhoOp h hA y).hasSum.div_const (rhoOpCoset A Γ y)).mul_left (covolume Γ)⁻¹
  rw [← rhoOpCoset, div_self (rhoOpCoset_pos h hA y).ne', mul_one] at shares
  simpa only [density, periodic] using shares

/-- [LRR26, (3.3) and (3.4)]: the density is `2π/e`-strongly log-concave. -/
private theorem strongConvexOn_density (cov : ∀ a, 1 / (2 * π * exp 1) * ‖a‖ ^ 2 ≤ cosetVar A Γ 0 (inv A a)) :
    StrongConvexOn Set.univ (2 * π / exp 1) fun x => -log (density Γ A x) := by
  have quotient := strongConvexOn_neg_log_div h hA cov
  rw [show 4 * π ^ 2 * (1 / (2 * π * exp 1)) = 2 * π / exp 1 by field] at quotient
  have shift (x : V) : -log (density Γ A x) = -log (rhoOp A x / rhoOpCoset A Γ x) + log (covolume Γ) := by
    rw [density, log_mul (inv_pos.2 h.covol_pos).ne' (div_pos (rhoOp_pos A x) (rhoOpCoset_pos h hA x)).ne', log_inv]
    ring
  rw [strongConvexOn_iff_convex] at quotient ⊢
  simpa only [shift, add_sub_right_comm] using! quotient.add_const (log (covolume Γ))

variable [MeasurableSpace V] [BorelSpace V]

omit hA in
private theorem measurable_density : Measurable (density Γ A) := by
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have mass : Measurable (rhoOpCoset A Γ) := Measurable.tsum fun v => by fun_prop
  unfold density
  fun_prop

/-- [LRR26, Lemma 2.6] for this density. -/
private theorem map_pr_density [IsZLattice ℝ Γ] :
    (volume.withDensity fun x => .ofReal (density Γ A x)).map (pr Γ) = haar Γ := by
  rw [map_pr_withDensity_ofReal (measurable_density h) (fun x => (density_pos h hA x).le)
    fun y => (hasSum_density h hA y).summable]
  simp only [(hasSum_density h hA _).tsum_eq, mul_inv_cancel₀ h.covol_pos.ne', ENNReal.ofReal_one]
  exact withDensity_one

end

variable [MeasurableSpace V] [BorelSpace V]

/-- What the proof of [LRR26, Lemma 4.3] uses of the log-concave lift of Theorem 1.1 for the dual of `L`: the vector is
`√(e/2π)`-subgaussian (Corollary 1.5; `Subgauss` measures widths, with the factor `√(2π)`), and the characters of
the nonzero points of `L` have mean zero. For `L` of full rank the latter says that the vector is uniform modulo `L*`
(`map_pr_eq_haar_iff`). -/
structure IsLift (L : Submodule ℤ V) (μ : Measure V) : Prop where
  prob : IsProbabilityMeasure μ
  subgauss : Subgauss μ id √(exp 1)
  integral_ee : ∀ w ∈ L, w ≠ 0 → ∫ x, ee ⟪w, x⟫_ℝ ∂μ = 0

/-- The law with the density `f` is a lift: it is uniform modulo `Γ`, and it is subgaussian as `f` is even and strongly
log-concave. -/
theorem exists_isLift_dual (h : IsDiscreteLattice Γ) (full : linearSpan Γ = ⊤) (hA : IsPositiveDefinite A)
    (cov : ∀ a, 1 / (2 * π * exp 1) * ‖a‖ ^ 2 ≤ cosetVar A Γ 0 (inv A a)) : ∃ μ, IsLift (dual Γ) μ := by
  have : IsZLattice ℝ Γ := ⟨full⟩
  have uniform := map_pr_density h hA
  have total : ∫⁻ x, ENNReal.ofReal (density Γ A x) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← Set.preimage_univ (f := pr Γ),
      ← Measure.map_apply measurable_pr .univ, uniform, measure_univ]
  have prob : IsProbabilityMeasure (volume.withDensity fun x => .ofReal (density Γ A x)) :=
    ⟨by rw [withDensity_apply _ .univ, setLIntegral_univ, total]⟩
  have subgauss := subgauss_of_strongConvexOn (measurable_density h) (density_pos h hA) density_neg total
    (by positivity) (strongConvexOn_density h hA cov)
  rw [show 2 * π / (2 * π / exp 1) = exp 1 by field] at subgauss
  exact ⟨_, prob, subgauss, by simpa only [ee_eq_exp] using map_pr_eq_haar_iff.1 uniform⟩

end QL.ReverseMinkowski

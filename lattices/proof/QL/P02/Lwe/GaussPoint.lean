/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P02.Hidden
public import QL.Lattice.Gauss.Tail.Width
import QL.Lattice.Euclid.Closed
import Mathlib.Analysis.Real.Pi.Bounds
public import QLStatement.P02.Lemmas.Three.Response
public import QL.Gauss.Subgauss.Discrete
import QL.Prob.Measure.Density
import QL.Lattice.Gauss.Tail.Subgauss
import QL.Gauss.Family.Haar
public import QL.Gauss.Family.Sum
import QL.Gauss.Subgauss.Tail
import QL.Gauss.Subgauss.Moments

/-! # Gaussian samples from closed subgroups (text after Definition 20.4; tools for Proposition 20.9) -/

public section

namespace QL.P02

open Euclid Module InnerProductSpace Real Submodule MeasureTheory

variable {E : Type} [NormedAddCommGroup E] {G : AddSubgroup E}

theorem IsGaussPoint.ae_mem [MeasurableSpace E] [BorelSpace E] {ν : Measure E} (hG : IsClosed (G : Set E))
    (h : IsGaussPoint G ν) : ∀ᵐ x ∂ν, x ∈ G := by
  obtain ⟨-, m, -, rfl⟩ := h
  refine withDensity_absolutelyContinuous _ _ ?_
  exact (ae_map_iff measurable_subtype_coe.aemeasurable hG.measurableSet).2 (.of_forall fun x => x.2)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- PAPER. P02 Section 20: a closed subgroup is the orthogonal sum of a subspace and a lattice. -/
theorem exists_orthogonal_sum (hG : IsClosed (G : Set E)) :
    ∃ (W : Submodule ℝ E) (Γ : Submodule ℤ E), IsDiscreteLattice Γ ∧
    (∀ x ∈ W, x ∈ G) ∧ (∀ x, x ∈ Γ ↔ x ∈ G ∧ x ∈ Wᗮ) ∧ ∀ x ∈ G, x - W.starProjection x ∈ Γ :=
  ⟨lineality G, _, discrete_inf_orthogonal_lineality hG, fun _ => mem_of_mem_lineality, fun _ => Iff.rfl, fun x hx =>
    ⟨G.sub_mem hx (mem_of_mem_lineality (starProjection_apply_mem _ x)), sub_starProjection_mem_orthogonal x⟩⟩

/-! ## Moments -/

/-- On a coset `a + Γ` with `a ⟂ Γ` the discrete Gaussian is a translate of that of `Γ`. -/
private theorem cosetLaw_orth {Γ : Submodule ℤ E} (h : IsDiscreteLattice Γ) {a γ : E} (hγ : γ ∈ Γ)
    (ha : a ∈ (linearSpan Γ)ᗮ) :
    cosetLaw Γ 1 (a + γ) = (cosetLaw Γ 1 0).map (· + a) := PMF.ext_real fun z => by
  rw [cosetLaw_add_mem h one_pos hγ, ← PMF.pr_singleton, ← PMF.pr_singleton, PMF.pr_map, ← PMF.ex_indicator_one,
    ← PMF.ex_indicator_one]
  exact (congrArg (cosetLaw Γ 1 · |>.expectation _) (zero_add a)).symm.trans
    (ex_cosetLaw_add h one_pos (zero_mem _) ha _)

variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E} (hG : IsClosed (G : Set E)) (h : IsGaussPoint G ν)
include h

omit [FiniteDimensional ℝ E] in
/-- The exponential moment in a direction `y₀ + y₁`, where `y₀` lies in `G` and is orthogonal to `y₁`. -/
private theorem IsGaussPoint.lintegral_exp_add {y₀ y₁ : E} (mem : y₀ ∈ G) (orth : ⟪y₁, y₀⟫_ℝ = 0) :
    ∫⁻ g, .ofReal (exp (2 * π * ⟪y₀ + y₁, g⟫_ℝ)) ∂ν =
      .ofReal (exp (π * ‖y₀‖ ^ 2)) * ∫⁻ g, .ofReal (exp (2 * π * ⟪y₁, g⟫_ℝ)) ∂ν := by
  obtain ⟨-, m, hm, rfl⟩ := h
  have unfold (y : E) :
      ∫⁻ g, .ofReal (exp (2 * π * ⟪y, g⟫_ℝ)) ∂(m.map (↑)).withDensity (fun x => .ofReal (gaussianWeight 1 x)) =
      ∫⁻ g : G, .ofReal (gaussianWeight 1 (g : E) * exp (2 * π * ⟪y, (g : E)⟫_ℝ)) ∂m := by
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
      lintegral_map (by fun_prop) measurable_subtype_coe]
    simp only [Pi.mul_apply, ENNReal.ofReal_mul (gaussianWeight_pos _ _).le]
  rw [unfold, unfold, ← lintegral_add_right_eq_self _ (⟨y₀, mem⟩ : G), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun g => ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  simp only [gaussianWeight, ← exp_add, AddSubgroup.coe_add, norm_add_sq_real, inner_add_left, inner_add_right, orth,
    real_inner_self_eq_norm_sq, real_inner_comm (g : E) y₀]
  congr 2
  ring

include hG

/-- Exponential moments: along the subspace by translation, along the lattice by Fact 2.3 (c). -/
theorem IsGaussPoint.subgauss : Subgauss ν (fun g => g) 1 := fun y => by
  obtain ⟨W, Γ, hΓ, sub, lat, sum⟩ := exists_orthogonal_sum hG
  have := h.1
  have perp {y : E} (hy : y ∈ Wᗮ) : ∫⁻ g, .ofReal (exp (2 * π * ⟪y, g⟫_ℝ)) ∂ν ≤ .ofReal (exp (π * ‖y‖ ^ 2)) := by
    have cond := (h.condGauss (N := Γ) fun x hx => ((lat x).1 hx).1).lintegral_eq hΓ
      (φ := fun g => .ofReal (exp (2 * π * ⟪y, g⟫_ℝ))) (ψ := fun _ => 1) (by fun_prop) measurable_const fun _ _ _ => rfl
    simp only [mul_one] at cond
    refine cond.trans_le (lintegral_le_const ?_)
    filter_upwards [h.ae_mem hG] with x hx
    have ha : W.starProjection x ∈ W := W.starProjection_apply_mem x
    have orth : W.starProjection x ∈ (linearSpan Γ)ᗮ :=
      orthogonal_le (span_le.2 fun z hz => ((lat z).1 hz).2) (W.le_orthogonal_orthogonal ha)
    rw [← add_sub_cancel (W.starProjection x) x, cosetLaw_orth hΓ (sum x hx) orth, PMF.lintegral_toMeasure,
      PMF.tsum_map_mul]
    simpa [inner_add_right, inner_left_of_mem_orthogonal ha hy] using psubgauss_iff.1 (subgauss_cosetLaw hΓ one_pos) y
  have m₀ : W.starProjection y ∈ W := W.starProjection_apply_mem y
  have m₁ : y - W.starProjection y ∈ Wᗮ := W.sub_starProjection_mem_orthogonal y
  have orth := inner_left_of_mem_orthogonal m₀ m₁
  generalize W.starProjection y = y₀ at *
  obtain ⟨y₁, rfl⟩ : ∃ y₁, y = y₀ + y₁ := ⟨y - y₀, by simp⟩
  rw [add_sub_cancel_left] at m₁ orth
  rw [h.lintegral_exp_add (sub _ m₀) orth, norm_add_sq_real, real_inner_comm, orth, one_pow, mul_one, mul_zero,
    add_zero, mul_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  gcongr
  exact perp m₁

omit hG h in
/-- PAPER. The second moments in P02 Definition 20.4 and Lemma 20.5 exist. -/
theorem IsGaussPoint.integrable_norm_sq (hG : IsClosed (G : Set E)) (h : IsGaussPoint G ν) :
    Integrable (fun g => ‖g‖ ^ 2) ν :=
  have := h.1
  ((h.subgauss hG).integral_norm_pow_le aemeasurable_id' one_pos (W := ⊤) (by simp)).1.1

omit hG h in
/-- PAPER. P02, after Definition 20.4: the moment bounds of Fact 2.3 (c) for `s = 1` hold for Gaussian samples from
closed subgroups, with the dimension of the span in place of `r`. -/
theorem IsGaussPoint.moments (hG : IsClosed (G : Set E)) (h : IsGaussPoint G ν) (y : E) :
    Integrable (fun g => ‖g‖ ^ 4) ν ∧ ∫ g, ⟪g, y⟫_ℝ ^ 2 ∂ν ≤ ‖y‖ ^ 2 / (2 * π) ∧
      ∫ g, ⟪g, y⟫_ℝ ^ 4 ∂ν ≤ 0.235 * ‖y‖ ^ 4 ∧ ∫ g, ‖g‖ ^ 2 ∂ν ≤ finrank ℝ (span ℝ (G : Set E)) / (2 * π) ∧
      ∫ g, ‖g‖ ^ 4 ∂ν ≤ 0.235 * finrank ℝ (span ℝ (G : Set E)) ^ 2 ∧
      Integrable (fun g => exp (2 * π * ⟪g, y⟫_ℝ)) ν ∧ ∫ g, exp (2 * π * ⟪g, y⟫_ℝ) ∂ν ≤ exp (π * ‖y‖ ^ 2) ∧
      Integrable (fun g => exp (π * ‖g‖ ^ 2 / 2)) ν ∧
      ∫ g, exp (π * ‖g‖ ^ 2 / 2) ∂ν ≤ √2 ^ finrank ℝ (span ℝ (G : Set E)) := by
  have := h.1
  have sub := h.subgauss hG
  have inSpan : ∀ᵐ g ∂ν, g ∈ span ℝ (G : Set E) := (h.ae_mem hG).mono fun _ hx => subset_span hx
  obtain ⟨two, four⟩ := sub.integral_norm_pow_le aemeasurable_id' one_pos inSpan
  have mgf := sub.integral_exp_le aemeasurable_id' y
  exact ⟨four.1, by simpa using sub.integral_inner_sq_le aemeasurable_id' y,
    by simpa using sub.integral_inner_pow_four_le aemeasurable_id' one_pos y, by simpa using two.2,
    by simpa using four.2, mgf.1, by simpa using mgf.2,
    by simpa using sub.integral_exp_norm_sq_le aemeasurable_id' one_pos inSpan⟩

end QL.P02

/-! ## Gaussian densities on groups that are embedded into Euclidean spaces -/

namespace QL.P02

open InnerProductSpace Real MeasureTheory Topology
open scoped ENNReal

variable {V V' A : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup V']
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [MeasurableSpace A] [BorelSpace A] (μ : Measure A)
  [μ.IsAddHaarMeasure] {φ : A →+ V} (hφ : IsClosedEmbedding φ)
include hφ

private theorem exists_haar : ∃ e : A ≃ᵐ φ.range, (∀ a, (e a : V) = φ a) ∧ (μ.map e).IsAddHaarMeasure := by
  have : BorelSpace φ.range := Subtype.borelSpace (φ.range : Set V)
  let e : A ≃ₜ+ φ.range := { hφ.isEmbedding.toHomeomorph with map_add' a b := Subtype.ext (φ.map_add a b) }
  exact ⟨e.toHomeomorph.toMeasurableEquiv, fun _ => rfl, e.isAddHaarMeasure_map μ⟩

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [InnerProductSpace ℝ V']

theorem isGaussPoint_map : IsGaussPoint φ.range ((μ.tilted fun a => -π * ‖φ a‖ ^ 2).map φ) := by
  obtain ⟨e, he, haar⟩ := exists_haar μ hφ
  have meas := hφ.continuous.measurable
  have int := (gaussFinite_haar hφ μ).integrable 1 one_pos
  simp only [gaussianWeight_one] at int
  have := isProbabilityMeasure_tilted int
  refine ⟨inferInstance, ENNReal.ofReal (∫ a, exp (-π * ‖φ a‖ ^ 2) ∂μ)⁻¹ • μ.map e,
    .smul _ (by simpa using integral_exp_pos int) ENNReal.ofReal_ne_top, ?_⟩
  rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable, Measure.map_map measurable_subtype_coe e.measurable,
    show Subtype.val ∘ e = φ from funext he, withDensity_smul_measure, ← withDensity_smul _ (by fun_prop),
    ← map_withDensity_comp μ meas (by fun_prop), Measure.tilted]
  congr with a
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), gaussianWeight_one, div_eq_inv_mul]

omit [MeasurableSpace V] [BorelSpace V] in
/-- Continuity of second moments, by dominated convergence. -/
theorem continuous_integral_tilted {M : ℝ → V →L[ℝ] V'} (hM : Continuous M) (inj : ∀ t, Function.Injective (M t))
    {Φ : A → ℝ} (hΦ : Measurable Φ) (h01 : ∀ y, Φ y ∈ Set.Icc 0 1) {f : V' → ℝ} (hf : Continuous f) (mild : Mild f) :
    Continuous fun t => ∫ a, Φ a * f (M t (φ a)) ∂μ.tilted fun a => -π * ‖M t (φ a)‖ ^ 2 := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have := hφ.continuous
  have finite := gaussFinite_haar hφ μ
  have family : GaussFamily 0 (fun t y => ‖M t y‖ ^ 2) t := by
    simpa only [add_zero] using
      GaussFamily.normSq (c := fun _ => 0) (contDiff_zero.2 hM).contDiffAt contDiffAt_const (inj t)
  have mass := (family.contDiffAt_integral finite .one).continuousAt
  have bound (a x) : ‖Φ a * f x‖ ≤ ‖f x‖ :=
    (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) ((norm_of_nonneg (h01 a).1).trans_le (h01 a).2))
  have growth (δ) (hδ : 0 < δ) : ∃ C, ∀ᶠ t' in 𝓝 t, ∀ a, ‖Φ a * f (M t' (φ a))‖ ≤ C * exp (δ * ‖φ a‖ ^ 2) :=
    have ⟨C, near⟩ := mild.eventually_le hM.continuousAt δ hδ
    ⟨C, near.mono fun _ le a => (bound ..).trans (le _)⟩
  have weighted := family.continuousAt_integral finite (fun _ => hΦ.aestronglyMeasurable.mul (by fun_prop))
    (fun _ => by fun_prop) growth
  simp only [smul_eq_mul, mul_one] at mass weighted
  simp only [integral_tilted, div_eq_inv_mul, smul_eq_mul, mul_assoc _⁻¹, integral_const_mul]
  exact (mass.inv₀ (family.integral_pos finite).ne').mul weighted

end QL.P02

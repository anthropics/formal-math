/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Measure.Kernel
import QL.P03.Quotient.Accept
public import QLStatement.P03.Lemmas.Pairs
import QL.Lattice.Gauss.Op.Conv
import QL.Lattice.Gauss.Law.Image
public import QL.Prob.Distance.Proportional
import QL.Lattice.Smoothing.Smooth
import QL.Prob.Laws.Avg
import QL.Num.Logs.Basic
import QL.Prob.Measure.Density
import QL.Lattice.Torus.Density
public import QLStatement.Base.Math.Mixture

/-! # Paper 3, Section 16.2: the max-log distance; discrete Gaussians with a random center -/

public section

namespace QL.P03

open Euclid MeasureTheory Real Module
open scoped ENNReal Pointwise

/-! ## Distributions that depend on a random point -/

section
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

variable (μ : Measure α) (ν : Measure β)

/-- A distribution that is invariant under the maps `f (·, b)`. -/
theorem eq_bind_of_invariant [SFinite μ] [IsProbabilityMeasure ν] {f : α × β → α} (hf : Measurable f)
    (h : ∀ b, μ.map (fun a => f (a, b)) = μ) : μ = μ.bind fun a => ν.map fun b => f (a, b) := by
  simp [← Measure.bind_map_comm μ ν hf, h]

end

/-! ## The max-log distance -/

section
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ ν : Measure α} {ε : ℝ}

theorem MaxLog.le (h : MaxLog μ ν ε) : μ ≤ ENNReal.ofReal (exp ε) • ν := by
  obtain ⟨κ, f, g, -, -, f0, g0, rfl, rfl, near⟩ := h
  rw [smul_withDensity_ofReal (exp_pos _).le]
  exact withDensity_ofReal_mono fun x => by logs [f0 x, g0 x, (abs_le.1 (near x)).2]

private theorem real_le {c : ℝ} (hc : 0 ≤ c) [IsFiniteMeasure ν] (h : μ ≤ ENNReal.ofReal c • ν) (B : Set α) :
    μ.real B ≤ c * ν.real B := by
  have real := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) (h B)
  rwa [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at real

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The density of `μ` with respect to `ν` lies between `e^(-ε)` and `e^ε`. -/
private theorem maxLog_of_le (h : μ ≤ ENNReal.ofReal (exp ε) • ν) (h' : ν ≤ ENNReal.ofReal (exp ε) • μ) :
    MaxLog μ ν ε := by
  have hε : 0 ≤ ε := by simpa using real_le (exp_pos ε).le h Set.univ
  have ac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul h
  have hd : Measurable (μ.rnDeriv ν) := μ.measurable_rnDeriv ν
  have lower : (fun _ => ENNReal.ofReal (exp (-ε))) ≤ᵐ[ν] μ.rnDeriv ν := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun B _ _ => ?_
    rw [Measure.setLIntegral_rnDeriv ac, setLIntegral_const]
    refine (mul_le_mul_right (h' B) _).trans_eq ?_
    rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    simp
  let f (x : α) : ℝ := max (exp (-ε)) (min (exp ε) (μ.rnDeriv ν x).toReal)
  have pos (x : α) : 0 < f x := lt_max_of_lt_left (exp_pos _)
  refine ⟨ν, f, fun _ => 1, by fun_prop, measurable_const, pos, fun _ => one_pos, ?_, by simp, fun x => ?_⟩
  · conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ ac]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_le_of_le_smul h, lower] with x upper lower
    have finite : μ.rnDeriv ν x ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top upper
    simp only [f]
    rw [min_eq_right (ENNReal.toReal_le_of_le_ofReal (exp_pos _).le upper),
      max_eq_right ((ENNReal.ofReal_le_iff_le_toReal finite).1 lower), ENNReal.ofReal_toReal finite]
  · rw [log_one, sub_zero, abs_le, le_log_iff_exp_le (pos x), log_le_iff_le_exp (pos x)]
    exact ⟨le_max_left .., max_le (exp_le_exp.2 (by linarith)) (min_le_left ..)⟩

theorem maxLog_of_proportional (h : Proportional (nearRatio ε) μ ν) (h0 : 0 < ε) (h1 : ε < 1) :
    MaxLog μ ν (eps₂ ε) := by
  have ⟨le, ge⟩ := h.measure_le_smul h0.le h1
  rw [← exp_log (div_pos (by linarith) (by linarith))] at le ge
  exact maxLog_of_le le ge

theorem MaxLog.tv_le (h : MaxLog μ ν ε) : μ.totalVariation ν ≤ 1 - exp (-ε) :=
  Measure.tv_le_of_mul_real_le μ ν fun B _ => by
    rw [sub_sub_cancel, exp_neg, inv_mul_le_iff₀ (exp_pos ε)]
    exact real_le (exp_pos ε).le h.le B

theorem MaxLog.tv_le_two_mul (h : MaxLog μ ν (eps₂ ε)) (h0 : 0 < ε) (h1 : ε < 1) : μ.totalVariation ν ≤ 2 * ε := by
  refine h.tv_le.trans ?_
  rw [eps₂, exp_neg, exp_log (div_pos (by linarith) (by linarith)), inv_div, sub_le_comm, le_div_iff₀ (by linarith)]
  nlinarith

end

/-! ## Discrete Gaussians -/

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Y : Submodule ℤ V} {s : ℝ}

theorem latticeGaussian_add (h : IsDiscreteLattice Y) (hs : 0 < s) (c : V) (y : Y) :
    latticeGaussian Y s (c + y) = (latticeGaussian Y s c).map (· + y) := by
  rw [latticeGaussian, ← gaussianLaw_map_equiv (Equiv.addRight y) (gaussSummable_lattice h hs (c + y)), latticeGaussian]
  simp

theorem map_smul_latticeGaussian (h : IsDiscreteLattice Y) (hs : 0 < s) {a : ℝ} (ha : 0 < a) (c : V) :
    (latticeGaussian Y s c).map (fun z : Y => a • (z : V)) = (latticeGaussian (a • Y) (a * s) (a • c)).map (↑) := by
  have shifted := congrArg (PMF.map (· + a • c)) (map_smul_cosetLaw h hs ha (-c))
  simpa [cosetLaw_eq, PMF.map_comp, Function.comp_def] using shifted

variable [MeasurableSpace V]

/-- The distribution of the difference of the point and the center. -/
@[expose] noncomputable def offset (Y : Submodule ℤ V) (s : ℝ) (c : V) : Measure V := (cosetLaw Y s (-c)).toMeasure

instance (c : V) : IsProbabilityMeasure (offset Y s c) := PMF.toMeasure.isProbabilityMeasure _

theorem per_offset (h : IsDiscreteLattice Y) (hs : 0 < s) : Periodic Y (offset Y s) := fun y hy c => by
  rw [offset, neg_add, cosetLaw_add_mem h hs (neg_mem hy), offset]

variable [BorelSpace V]

/-- The distribution depends measurably on the center, for every width. -/
theorem measurable_toMeasure_latticeGaussian (h : IsDiscreteLattice Y) (s : ℝ) :
    Measurable fun c => (latticeGaussian Y s c).toMeasure := by
  have : Countable Y := countable_of_Lindelof_of_discrete
  rcases eq_or_ne s 0 with rfl | hs
  · simp [latticeGaussian]
  · simpa only [latticeGaussian, sq_abs] using PMF.Meas.toMeasure (measurable_latticeGaussian h (abs_pos.2 hs))

/-- A function of the center and of the point. -/
theorem measurable_map_latticeGaussian (h : IsDiscreteLattice Y) (s : ℝ) {α β : Type} [MeasurableSpace α]
    [MeasurableSpace β] {c : α → V} (hc : Measurable c) {f : α → Y → β} (hf : ∀ z, Measurable (f · z)) :
    Measurable fun a => (latticeGaussian Y s (c a)).toMeasure.map (f a) := by
  have : Countable Y := countable_of_Lindelof_of_discrete
  have mass (z : Y) : Measurable fun a => latticeGaussian Y s (c a) z := by
    simpa only [Function.comp_def, PMF.toMeasure_apply_singleton _ _ (.singleton z)] using
      ((Measure.measurable_coe (.singleton z)).comp (measurable_toMeasure_latticeGaussian h s)).comp hc
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [← PMF.mix_dirac, PMF.map_mix _ _ (Measurable.of_discrete (f := f _)), PMF.mix_apply _ _ hB,
    Measure.map_dirac' (Measurable.of_discrete (f := f _))]
  exact .tsum fun z => (mass z).mul ((Measure.measurable_coe hB).comp (Measure.measurable_dirac.comp (hf z)))

theorem offset_eq (h : IsDiscreteLattice Y) (s : ℝ) (c : V) :
    offset Y s c = (latticeGaussian Y s c).toMeasure.map fun z : Y => (z : V) - c := by
  have : Countable Y := countable_of_Lindelof_of_discrete
  simp only [offset, cosetLaw_eq, neg_neg, sub_eq_add_neg, PMF.toMeasure_map _ _ Measurable.of_discrete]

theorem measurable_offset (h : IsDiscreteLattice Y) (s : ℝ) : Measurable (offset Y s) := by
  rw [funext (offset_eq h s)]
  exact measurable_map_latticeGaussian h s measurable_id fun _ => by fun_prop

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {X Y : Submodule ℤ V} {s ε : ℝ}

/-! ## Uniform points modulo a lattice -/

theorem bind_unif_add {α : Type} [MeasurableSpace α] {K : V → Measure α} (h : IsFullRankLattice X)
    (hK : Measurable K) (per : Periodic X K) (y : V) : ((unif X).bind fun z => K (z + y)) = (unif X).bind K :=
  congrArg Measure.join (h.map_unif_add hK per y)

theorem bind_unif_of_le {α : Type} [MeasurableSpace α] {K : V → Measure α} (h : IsFullRankLattice X)
    (h' : IsFullRankLattice Y) (le : X ≤ Y) (hK : Measurable K) (per : Periodic Y K) :
    (unif X).bind K = (unif Y).bind K := by
  have := h.isProbabilityMeasure_unif
  have := h'.isProbabilityMeasure_unif
  have inX (b : V) : ((unif X).bind fun a => K (a + b)) = (unif X).bind K :=
    bind_unif_add h hK (fun y hy => per y (le hy)) b
  have inY (a : V) : ((unif Y).bind fun b => K (a + b)) = (unif Y).bind K := by
    simpa only [add_comm a] using bind_unif_add h' hK per a
  simpa [inX, inY] using (Measure.bind_comm (μ := unif X) (ν := unif Y) (f := fun x y => K (x + y))
    (hK.fun_comp measurable_add)).symm

/-- Unfolding. -/
theorem lintegral_tsum_unif (h : IsFullRankLattice Y) {φ : V → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ c, ∑' z : Y, φ (z - c) ∂unif Y = .ofReal (covolume Y)⁻¹ * ∫⁻ ω, φ ω := by
  obtain ⟨_, _⟩ := h.isZLattice
  have pos := h.isLattice.covol_pos
  have reflected : Measurable fun ω => φ (-ω) := hφ.comp measurable_neg
  rw [← lintegral_neg_eq_self φ, lintegral_eq_haar (L := Y) reflected, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ pos.ne', ENNReal.ofReal_one, one_mul, ← h.map_pr_unif,
    lintegral_map ((periodic_tsum fun ω => φ (-ω)).measurable_out (by fun_prop)) measurable_pr]
  refine lintegral_congr fun c => .trans ?_ ((periodic_tsum fun ω => φ (-ω)).out c).symm
  rw [← (Equiv.neg Y).tsum_eq]
  simp [sub_eq_add_neg, add_comm]

/-! ## Random centers -/

variable (h : IsFullRankLattice Y) (hs : 0 < s)
include h hs

/-- For a uniform center, the density of the difference is a constant times `ρ_s(ω) / ρ_s(Y + ω)`. -/
private theorem bind_unif_offset : (unif Y).bind (offset Y s) =
    volume.withDensity fun ω => .ofReal ((covolume Y)⁻¹ * (gaussianWeight s ω / rhoCoset s Y ω)) := by
  have hφ : Measurable fun ω => ENNReal.ofReal (gaussianWeight s ω / rhoCoset s Y ω) :=
    ((continuous_gaussianWeight s).measurable.div (measurable_rhoCoset h.isLattice s)).ennreal_ofReal
  ext B hB
  simp only [ENNReal.ofReal_mul (inv_pos.2 h.isLattice.covol_pos).le]
  rw [Measure.bind_apply hB (measurable_offset h.isLattice s).aemeasurable, withDensity_apply _ hB,
    lintegral_const_mul _ hφ, ← lintegral_indicator hB, ← lintegral_tsum_unif h (hφ.indicator hB)]
  refine lintegral_congr fun c => ?_
  rw [offset, ← lintegral_indicator_one hB, lintegral_cosetLaw h.isLattice hs]
  refine tsum_congr fun z => ?_
  rw [← rhoCoset_add_mem z.2, neg_add_eq_sub, ← sub_eq_add_neg, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos (rhoCoset_pos h.isLattice hs _)]
  by_cases hz : (z : V) - c ∈ B <;> simp [hz]

variable (h0 : 0 < ε) (h1 : ε < 1) (smooth : smoothingParameter ε Y ≤ s)
include h0 h1 smooth

/-- Proof of P03 Lemma 16.2, a Gaussian center; `maxLog_of_proportional` gives the max-log distance `ϵ₂`. -/
theorem proportional_bind_gauss : Proportional (nearRatio ε)
    ((gaussianMeasure V s).bind fun c => (latticeGaussian Y s c).toMeasure)
    (latticeGaussian Y (√2 * s) 0).toMeasure := by
  have := h.isLattice
  have : Countable Y := countable_of_Lindelof_of_discrete
  have near := proportional_lintegral_latticeGaussian h.isLattice hs s
    (nearConst_rhoCoset h.isLattice h.top hs ((flatness_le_iff h.isLattice hs h0).2 smooth)) h1 0
  rw [← two_mul, sqrt_mul zero_le_two, sqrt_sq hs.le] at near
  rw [← PMF.toMeasure_avg _ (measurable_latticeGaussian h.isLattice hs)]
  exact (near.congr (by simp [PMF.avg_apply _ (measurable_latticeGaussian h.isLattice hs)]) fun _ => rfl).toMeasure

/-- Proof of P03 Lemma 16.2, a uniform center. -/
theorem proportional_bind_offset : Proportional (nearRatio ε) ((unif Y).bind (offset Y s)) (gaussianMeasure V s) := by
  have vol : 0 < covolume Y := h.isLattice.covol_pos
  have flat := nearConst_rhoCoset h.isLattice h.top hs ((flatness_le_iff h.isLattice hs h0).2 smooth)
  rw [bind_unif_offset h hs, gaussMeasure_eq_withDensity hs]
  have denominator : Proportional (nearRatio ε)
      (fun ω => .ofReal ((covolume Y)⁻¹ * (gaussianWeight s ω / rhoCoset s Y ω)))
      fun ω => .ofReal (gaussianWeight s ω) := (Proportional.ofReal_of_eq (inv_pos.2 vol) fun _ => rfl).one_trans
    (flat.proportional_div h1 _)
  exact (denominator.trans_one (.ofReal_of_eq (pow_pos hs (finrank ℝ V)) fun _ => by field)).withDensity _

end QL.P03

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Lemmas.Estimators
import QL.Analysis.Asymp.Tactic.Rules
import QL.P03.Extrapolate.Extra
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Gaussian.Fernique
import QL.P03.ExtrapolateWeights
public import QL.P02.Background.Nu
import QL.P03.Quotient.Gradient
import QL.Num.Logs.Basic
import QL.Prob.Measure.Density
import QL.Prob.Measure.Interval

/-! # Paper 3, Section 11.2: the estimators of Definition 11.2 -/

public section

namespace QL.P03

open P02 MeasureTheory ProbabilityTheory Real Filter
open scoped InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {J : ℕ} {f : V → ℝ} {ζ μ t : V}

omit [BorelSpace V] in
/-- Given the random variables, the answer is `1` with probability `f(point)`. -/
theorem Estimator.mean_eq (E : Estimator V J) (hf : IsAcceptanceFunction f) :
    E.mean f = ∫ d, (E.value d true * f (E.point d) + E.value d false * (1 - f (E.point d))) ∂drawLaw V J := by
  simp only [Estimator.mean, integral_answerLaw (hf.nonneg _) (hf.le_one _)]

/-! ## The variables -/

private theorem rayleigh_eq :
    rayleigh = (volume.restrict (Set.Ioi 0)).withDensity fun x => .ofReal (2 * (π * |x| * exp (-π * x ^ 2))) := by
  rw [rayleigh, ← restrict_Ioi_eq_restrict_Ici]
  refine withDensity_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
  simp only [abs_of_pos hx, mul_assoc]

private theorem integral_rayleigh (g : ℝ → ℝ) :
    ∫ x, g x ∂rayleigh = ∫ x in Set.Ioi 0, 2 * π * x * exp (-π * x ^ 2) * g x := by
  rw [rayleigh_eq, integral_withDensity_ofReal (by fun_prop) fun _ => by positivity]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [abs_of_pos hx, smul_eq_mul]
  ring

/-- PAPER. P03 Definition 11.2, first sentence: `Pr[ϱ > x] = e^(-π x²)`. -/
theorem rayleigh_Ioi {x : ℝ} (hx : 0 ≤ x) : rayleigh.real (Set.Ioi x) = exp (-π * x ^ 2) := by
  have deriv (t : ℝ) : HasDerivAt (fun t => -exp (-π * t ^ 2)) (2 * π * t * exp (-π * t ^ 2)) t := by
    convert ((hasDerivAt_pow 2 t).const_mul (-π)).exp.neg using 1
    ring
  have limit : Tendsto (fun t : ℝ => -exp (-π * t ^ 2)) atTop (𝓝 (-0)) := by asymp
  have nonneg (t : ℝ) (ht : x < t) : 0 ≤ 2 * π * t * exp (-π * t ^ 2) := by
    have := hx.trans ht.le
    positivity
  rw [← integral_indicator_one measurableSet_Ioi, integral_rayleigh]
  simp only [← Set.indicator_mul_right _ (fun t => 2 * π * t * exp (-π * t ^ 2)), Pi.one_apply, mul_one]
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right hx,
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => deriv t) nonneg limit]
  simp

instance : IsProbabilityMeasure rayleigh := by
  have mass := rayleigh_Ioi le_rfl
  rw [measureReal_def, rayleigh_eq, withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_self] at mass
  constructor
  rw [rayleigh_eq, withDensity_apply _ .univ, Measure.restrict_univ, ← ENNReal.toReal_eq_one_iff, mass]
  simp

/-- PAPER. P03 Definition 11.2, first sentence: a Rayleigh variable has the distribution of the norm of a vector with
distribution `ν_1` on `ℝ²`. -/
theorem map_norm_gaussMeasure : (gaussianMeasure (Vec (Fin 2)) 1).map (‖·‖) = rayleigh := by
  ext A hA
  rw [← measureReal_eq_measureReal_iff, ← integral_indicator_one hA, ← integral_indicator_one hA, integral_rayleigh,
    integral_map (by fun_prop) ((measurable_one.indicator hA).aestronglyMeasurable), integral_gaussianMeasure_one,
    integral_fun_norm_addHaar volume fun r => exp (-π * r ^ 2) • A.indicator 1 r, measureReal_def,
    EuclideanSpace.volume_ball_fin_two]
  simp [← integral_const_mul, pi_pos.le, mul_assoc]

theorem indexLaw_singleton (j : Fin J) :
    indexLaw J {j} = .ofReal (|alpha J j| / (((j : ℕ) + 1) * cJ J)) := by
  simp [indexLaw, indexProb, Pi.single_apply]

theorem isProbabilityMeasure_indexLaw (hJ : 1 ≤ J) : IsProbabilityMeasure (indexLaw J) := by
  have h : (0 : ℝ) < cJ J := by exact_mod_cast cJ_pos hJ
  refine ⟨?_⟩
  simp only [indexLaw, indexProb, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  push_cast
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, ENNReal.ofReal_eq_one]
  simp only [← div_div, ← Finset.sum_div]
  rw [div_eq_one_iff_eq h.ne', cJ]
  norm_cast

theorem isProbabilityMeasure_drawLaw (hJ : 1 ≤ J) : IsProbabilityMeasure (drawLaw V J) := by
  have := isProbabilityMeasure_indexLaw hJ
  unfold drawLaw
  infer_instance

@[simp] theorem abs_sgnB (b : Bool) : |(sgnB b : ℝ)| = 1 := by cases b <;> simp [sgnB]

private theorem sgnB_true : sgnB true = 1 := rfl

private theorem sgnB_false : sgnB false = -1 := rfl

@[fun_prop] private theorem measurable_sgnB : Measurable sgnB := .of_discrete

@[fun_prop] private theorem measurable_intCast : Measurable (Int.cast : ℤ → ℝ) := .of_discrete

/-- The point and the values are measurable, and the values are signs. -/
structure Estimator.Signed (E : Estimator V J) : Prop where
  point : Measurable E.point
  value : ∀ χ, Measurable (E.value · χ)
  abs : ∀ d χ, |(E.value d χ : ℝ)| = 1

theorem signed_gradEst : (gradEst (J := J) ζ μ).Signed where
  point := by
    unfold gradEst Draw.σ Draw.ξμ
    fun_prop
  value χ := by
    unfold gradEst
    fun_prop
  abs := by simp [gradEst, abs_mul]

private theorem abs_sign_alpha (j : Fin J) : |((SignType.sign (alpha J j) : ℤ) : ℝ)| = 1 := by
  rcases (alpha_ne_zero j).lt_or_gt with h | h <;> simp [h]

private theorem measurable_comp_index {V α : Type} [MeasurableSpace V] [MeasurableSpace α] (g : Fin J → α) :
    Measurable fun d : Draw V J => g d.j :=
  Measurable.of_discrete.comp (by fun_prop)

theorem signed_extraEst (g : Bool) : (extraEst (J := J) g t ζ).Signed where
  point := by
    have := measurable_comp_index (V := V) fun j : Fin J => (((j : ℕ) + 1 : ℕ) : ℤ)
    unfold extraEst Draw.σ
    fun_prop
  value χ := by
    have := measurable_comp_index (V := V) fun j => (SignType.sign (alpha J j) : ℤ)
    unfold extraEst
    fun_prop
  abs d χ := by simp only [extraEst, Int.cast_mul, abs_mul, abs_sgnB, abs_sign_alpha, mul_one]

theorem le_vth (g : Bool) (j : Fin J) : (3 / 4 : ℝ) ≤ vth g J j := by
  cases g
  · norm_num [vth]
  · simpa [vth] using (Rat.cast_le (K := ℝ)).2 (le_vartheta j).1

theorem vth_le_one (g : Bool) (j : Fin J) : (vth g J j : ℝ) ≤ 1 := by
  cases g
  · simp [vth]
  · exact_mod_cast (le_vartheta j).2.le

/-! ## The sign `ς₁` -/

private theorem coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by simp [uniformOn_univ]

/-- Given `ϱ = x`, the variable `y ϱ` is uniform in `[0, x]`. -/
private theorem map_mul_unif {x : ℝ} (hx : 0 < x) :
    (volume.restrict (Set.Ico 0 1)).map (· * x) = ENNReal.ofReal x⁻¹ • volume.restrict (Set.Ioo 0 x) := by
  rw [restrict_Ioo_eq_restrict_Icc, restrict_Ico_eq_restrict_Icc, ← abs_of_pos (inv_pos.2 hx), ← Measure.restrict_smul,
    ← map_volume_mul_right hx.ne', Measure.restrict_map (by fun_prop) measurableSet_Icc,
    Set.preimage_mul_const_Icc₀ _ _ hx, zero_div, div_self hx.ne']

/-- The joint density of `ϱ = x` and `y ϱ = s` is `2π e^(-π x²)` for `0 < s < x`. -/
private theorem density_mul_unif {A : Set ℝ} (hA : MeasurableSet A) {x : ℝ} (hx : 0 < x) :
    .ofReal (2 * (π * |x| * exp (-π * x ^ 2))) * volume.restrict (Set.Ico 0 1) ((· * x) ⁻¹' A) =
      .ofReal ((1 : ℝ)⁻¹ ^ Module.finrank ℝ ℝ * gaussianWeight 1 x) *
        (.ofReal (2 * π) * ((volume.restrict (Set.Ioi 0)).restrict A) (Set.Iio x)) := by
  have restrict : ((volume.restrict (Set.Ioi 0)).restrict A) (Set.Iio x) = volume.restrict (Set.Ioo 0 x) A := by
    rw [Measure.restrict_apply measurableSet_Iio, Measure.restrict_apply (measurableSet_Iio.inter hA),
      Measure.restrict_apply hA, ← Set.Ioi_inter_Iio]
    ac_rfl
  rw [← Measure.map_apply (measurable_mul_const x) hA, map_mul_unif hx, restrict, Measure.smul_apply, smul_eq_mul,
    ← mul_assoc, ← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul' (by positivity), abs_of_pos hx]
  congr 2
  simp [gaussianWeight, field]

/-- `y ϱ` has density `2π |w|` on the positive axis. -/
private theorem map_mul : (rayleigh.prod (volume.restrict (Set.Ico 0 1))).map (fun p => p.2 * p.1) =
    (volume.restrict (Set.Ioi 0)).withDensity fun s => .ofReal (2 * (π * |wt s|)) := by
  ext A hA
  let onA := (volume.restrict (Set.Ioi (0 : ℝ))).restrict A
  let half := (gaussianMeasure ℝ 1).restrict (Set.Ioi (0 : ℝ))
  have below : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := measurableSet_lt measurable_snd measurable_fst
  have section_onA : Measurable fun x => onA (Set.Iio x) := measurable_measure_prodMk_left below
  have preimage : MeasurableSet ((fun p : ℝ × ℝ => p.2 * p.1) ⁻¹' A) := hA.preimage (by fun_prop)
  have half_eq : half = (volume.restrict (Set.Ioi 0)).withDensity
      fun x => .ofReal ((1 : ℝ)⁻¹ ^ Module.finrank ℝ ℝ * gaussianWeight 1 x) := by
    rw [← restrict_withDensity measurableSet_Ioi, ← gaussianMeasure_eq_withDensity_inv one_pos]
  have tail {s : ℝ} (hs : 0 < s) : .ofReal (2 * π) * half (Set.Ioi s) = .ofReal (2 * (π * |wt s|)) := by
    simp only [half, Measure.restrict_apply measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_left hs.le, wt,
      sign_of_pos hs, abs_of_pos hs, one_mul, abs_of_nonneg measureReal_nonneg, ← mul_assoc]
    rw [ENNReal.ofReal_mul (p := 2 * π) (by positivity), ofReal_measureReal]
  calc _ = ∫⁻ x, .ofReal (2 * π) * onA (Set.Iio x) ∂half := by
        rw [Measure.map_apply (by fun_prop) hA, Measure.prod_apply preimage, rayleigh_eq, half_eq,
          lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (measurable_measure_prodMk_left preimage),
          lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (section_onA.const_mul _)]
        exact setLIntegral_congr_fun measurableSet_Ioi fun x hx => density_mul_unif hA hx
    _ = .ofReal (2 * π) * ∫⁻ s, half (Set.Ioi s) ∂onA := by
        rw [lintegral_const_mul _ section_onA]
        exact congrArg _ ((Measure.prod_apply below).symm.trans (Measure.prod_apply_symm below))
    _ = _ := by
        rw [withDensity_apply _ hA, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr_ae (ae_restrict_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun s => tail))

section
variable {h : ℝ → ℝ} {m : Measure ℝ} (hm : m = (volume.restrict (Set.Ioi 0)).withDensity fun x => .ofReal (2 * h x))
  (hh : Measurable h) (he : ∀ s, h (-s) = h s)
include hm hh he

/-- A positive variable with density `2 h`, `h` even, times an independent sign has density `h`. -/
private theorem map_signed : (m.prod coin).map (fun p : ℝ × Bool => sgnB p.2 * p.1) =
    volume.withDensity fun x => .ofReal (h x) := by
  subst hm
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  have reflect := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage measurableSet_Iio
    (s := Set.Iio 0) (f := fun x => .ofReal (h x) * G x) (by fun_prop)
  rw [lintegral_map hG (by fun_prop), lintegral_prod_symm' _ (by fun_prop), lintegral_fintype, Fintype.sum_bool,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hG,
    ← lintegral_add_compl (μ := volume) _ (measurableSet_Ioi (a := 0)), Set.compl_Ioi, ← restrict_Iio_eq_restrict_Iic,
    coin_singleton, coin_singleton]
  simp only [he, Set.neg_preimage, Set.neg_Iio, neg_zero] at reflect
  have cancel (a : ENNReal) : 2 * a * 2⁻¹ = a := by rw [mul_right_comm, ENNReal.mul_inv_cancel, one_mul] <;> simp
  simp [← reflect, sgnB, mul_assoc (2 : ENNReal) (.ofReal _), lintegral_const_mul', cancel]

/-- The independent sign is the sign of the product. -/
private theorem integral_signed {G : ℝ → ℝ} (hG : Measurable G) (h0 : ∀ s, 0 ≤ h s) :
    ∫ p : ℝ × Bool, sgnB p.2 * G (sgnB p.2 * p.1) ∂m.prod coin = ∫ s, h s * s.sign * G s := by
  have hs := measurable_sign
  have hp : ∀ᵐ x ∂m, 0 < x := hm ▸ withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ioi)
  calc _ = ∫ p : ℝ × Bool, (sgnB p.2 * p.1).sign * G (sgnB p.2 * p.1) ∂m.prod coin := by
        refine integral_congr_ae ((Measure.quasiMeasurePreserving_fst.ae hp).mono fun ⟨x, b⟩ hp => ?_)
        cases b <;> simp [sgnB, sign_neg, sign_of_pos hp]
    _ = _ := by
        rw [← integral_map (f := fun s => s.sign * G s) (by fun_prop) (by fun_prop), map_signed hm hh he,
          integral_withDensity_ofReal hh h0]
        simp only [smul_eq_mul, mul_assoc]

end

/-- PAPER. P03 Lemma 11.3, proof: `σ = ς₁ y ϱ` has density `π |w|` on `ℝ`. -/
theorem map_σ :
    signLaw.map (fun q => (sgnB q.2 * q.1.2 * q.1.1 : ℝ)) = volume.withDensity fun s => .ofReal (π * |wt s|) := by
  have hw : Measurable wt := measurable_wt
  rw [← map_signed map_mul (by fun_prop) fun s => by rw [wt_neg, abs_neg], ← Measure.map_id (μ := coin),
    Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, Prod.map, id, mul_assoc]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- The sign `2χ - 1` of the answer to a query at `z` has the expectation `2 f(z) - 1`. -/
private theorem integral_sgnB (hf : IsAcceptanceFunction f) (z : V) : ∫ χ, (sgnB χ : ℝ) ∂answerLaw f z =
    2 * f z - 1 := by
  rw [integral_answerLaw (hf.nonneg _) (hf.le_one _)]
  simp only [sgnB_true, sgnB_false]
  push_cast
  ring

omit [FiniteDimensional ℝ V] in
/-- PAPER. P03 Equation 11.2; `q = ((ϱ, y), ς₁)`, and `χ` is the answer to a query at `x + σ ζ`. -/
theorem integral_sign (hf : IsAcceptanceFunction f) (x ζ : V) :
    let mean := ∫ q, ∫ χ, (sgnB q.2 * sgnB χ : ℝ) ∂answerLaw f (x + (sgnB q.2 * q.1.2 * q.1.1) • ζ) ∂signLaw
    mean = π * ∫ s, wt s * (2 * f (x + s • ζ) - 1) ∧ mean = 2 * π * tilt f ζ x := by
  have hf' : Measurable f := hf.measurable
  have hw : Measurable wt := measurable_wt
  have density (s : ℝ) : π * |wt s| * s.sign = π * wt s := by
    rcases sign_apply_eq s with h | h | h <;> simp [wt, h]
  have signed := integral_signed (G := fun s => 2 * f (x + s • ζ) - 1) map_mul (by fun_prop)
    (fun s => by rw [wt_neg, abs_neg]) (by fun_prop) fun s => by positivity
  rw [← Measure.map_id (μ := coin), Measure.map_prod_map _ _ (by fun_prop) measurable_id,
    integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))] at signed
  simp only [density, Prod.map, id, ← mul_assoc] at signed
  have centered : π * ∫ s, wt s * (2 * f (x + s • ζ) - 1) = 2 * π * tilt f ζ x := by
    rw [tilt_eq_centered hf, ← integral_const_mul, ← integral_const_mul]
    congr with s
    ring
  simp only [integral_const_mul, integral_sgnB hf, signed, mul_assoc π, centered, and_self]

/-- (11.2) at a point `X` and with a sign `c` that do not depend on `ϱ, y, ς₁`. -/
private theorem integral_mul_sign [IsProbabilityMeasure (indexLaw J)] (hf : IsAcceptanceFunction f)
    {c : V × (ℝ × Bool) × Bool × Fin J → ℝ}
    {X : V × (ℝ × Bool) × Bool × Fin J → V} (hc : Measurable c) (hX : Measurable X) (abs_c : ∀ r, |c r| = 1) :
    ∫ d : Draw V J, c d.2 * (sgnB d.s₁ * (2 * f (X d.2 + d.σ • ζ) - 1)) ∂drawLaw V J =
      2 * π * ∫ r, c r * tilt f ζ (X r) ∂restLaw V J := by
  have hf' : Measurable f := hf.measurable
  have bounded (d : Draw V J) : ‖c d.2 * (sgnB d.s₁ * (2 * f (X d.2 + d.σ • ζ) - 1))‖ ≤ 1 := by
    rw [norm_eq_abs, abs_mul, abs_mul, abs_c, abs_sgnB, one_mul, one_mul, abs_le]
    constructor <;> linarith [abs_le.1 (hf.abs_sub_half_le (X d.2 + d.σ • ζ))]
  unfold Draw.σ at bounded ⊢
  rw [drawLaw, integral_prod_symm _ (.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (.of_forall bounded)),
    ← integral_const_mul]
  congr with r
  rw [mul_left_comm, ← (integral_sign hf _ ζ).2, ← integral_const_mul]
  simp only [integral_const_mul, integral_sgnB hf]

/-! ## The vector `ξ^μ` -/

/-- The coordinate of `p.1` along `μ` is replaced by `p.2`. -/
private noncomputable def replace (μ : V) (p : V × ℝ) : V := p.1 + (p.2 - ⟪p.1, μ⟫_ℝ) • μ

@[fun_prop] private theorem measurable_replace : Measurable (replace μ) := by
  unfold replace
  fun_prop

/-- Under `ν_1` the coordinate along `μ` is independent of the orthogonal component; it gets the law `ν_r`. -/
private theorem map_replace (hμ : ‖μ‖ = 1) {r : ℝ} (hr : 1 ≤ r ^ 2) :
    ((gaussianMeasure V 1).prod (gaussianMeasure ℝ r)).map (replace μ) = normal (1 +
      (r ^ 2 - 1) • InnerProductSpace.rankOne ℝ μ μ) := by
  have resample : replace μ = fun p => p.1 - (1 ^ 2 * ⟪μ, p.1⟫_ℝ) • μ + p.2 • μ := funext fun p => by
    rw [replace, real_inner_comm]
    module
  rw [resample]
  refine (centered_resample (by simp [hμ])).ext (centered_normal (one_add_smul_rankOne_nonneg (sub_nonneg.2 hr) μ))
    fun y => by simp

private theorem map_replace_one (hμ : ‖μ‖ = 1) :
    ((gaussianMeasure V 1).prod (gaussianMeasure ℝ 1)).map (replace μ) = gaussianMeasure V 1 := by
  simpa using map_replace hμ (r := 1) (by simp)

private theorem map_replace_sqrt_two (hμ : ‖μ‖ = 1) :
    ((gaussianMeasure V 1).prod (gaussianMeasure ℝ √2)).map (replace μ) =
      normal (1 + InnerProductSpace.rankOne ℝ μ μ) := by
  rw [map_replace hμ (by simp), sq_sqrt zero_le_two, ← one_add_one_eq_two, add_sub_cancel_right, one_smul]

/-- `ς₂ ϱ'` has density `π |s| e^(-π s²)` on `ℝ`. -/
private theorem map_rayleigh_sign : (rayleigh.prod coin).map (fun p : ℝ × Bool => sgnB p.2 * p.1) =
    volume.withDensity fun s => .ofReal (π * |s| * exp (-π * s ^ 2)) :=
  map_signed rayleigh_eq (by fun_prop) (by simp)

/-- `E ς₂ G(ς₂ ϱ') = π ∫ G(s) s dν_1(s)`, by this density and as the sign of `ς₂ ϱ'` is `ς₂`. -/
private theorem integral_rayleigh_sign [IsProbabilityMeasure (indexLaw J)] {G : ℝ → ℝ} (hG : Measurable G) :
    ∫ r, sgnB r.1.2 * G (sgnB r.1.2 * r.1.1) ∂(rayleigh.prod coin).prod (coin.prod (indexLaw J)) =
      π * ∫ s, G s * s ∂gaussianMeasure ℝ 1 := by
  have density (s : ℝ) : π * |s| * exp (-π * s ^ 2) * s.sign = π * (exp (-π * ‖s‖ ^ 2) * s) := by
    rcases lt_trichotomy s 0 with h | rfl | h <;> simp [*, sign_of_neg, sign_of_pos, abs_of_neg, abs_of_pos] <;> ring
  have signed := integral_signed rayleigh_eq (by fun_prop) (by simp) hG fun s => by positivity
  rw [← (measurePreserving_fst (μ := rayleigh.prod coin) (ν := coin.prod (indexLaw J))).map_eq,
    integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))] at signed
  simp only [signed, density, integral_gaussianMeasure_one, smul_eq_mul, ← integral_const_mul]
  congr with s
  ring

/-- `⟪g_f(ζ), μ⟫ = 2 E ς₂ f^ζ(ξ^μ)` -/
private theorem inner_grd_eq [IsProbabilityMeasure (indexLaw J)] (hf : IsAcceptanceFunction f) (hμ : ‖μ‖ = 1) :
    ⟪grd f ζ, μ⟫_ℝ =
    2 * ∫ r, sgnB r.2.1.2 * tilt f ζ (replace μ (r.1, sgnB r.2.1.2 * r.2.1.1)) ∂restLaw V J := by
  have measurable : Measurable (tilt f ζ) := measurable_tilt hf ζ
  have bounded (x) : |tilt f ζ x| ≤ 1 / (2 * π) := abs_tilt_le hf ζ x
  have signed : Integrable (fun r => sgnB r.2.1.2 * tilt f ζ (replace μ (r.1, sgnB r.2.1.2 * r.2.1.1))) (restLaw V J) :=
    .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) _ (.of_forall fun r => by simpa [abs_mul] using bounded _)
  have inner_replace (p : V × ℝ) : ⟪replace μ p, μ⟫_ℝ = p.2 := by
    simp [replace, inner_add_left, real_inner_smul_left, hμ]
  have integrable :
      Integrable (fun p => tilt f ζ (replace μ p) * p.2) ((gaussianMeasure V 1).prod (gaussianMeasure ℝ 1)) :=
    ((IsGaussian.integrable_fun_id (μ := gaussianMeasure ℝ 1)).comp_snd _).bdd_mul
      (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun p => bounded _)
  rw [grd, inner_grad1 measurable bounded, integral_prod _ signed]
  conv_lhs => rw [← map_replace_one hμ, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
  simp only [inner_replace]
  rw [integral_prod _ integrable, mul_assoc, ← integral_const_mul]
  congr 2 with ξ
  exact (integral_rayleigh_sign (G := fun s => tilt f ζ (replace μ (ξ, s))) (by fun_prop)).symm

/-! ## Lemma 11.3 -/

/-- PAPER. P03 Lemma 11.3 (Gradient), for every `ζ`. -/
theorem mean_gradEst (hJ : 1 ≤ J) (hf : IsAcceptanceFunction f) (hμ : ‖μ‖ = 1) :
    (gradEst (J := J) ζ μ).mean f = π * ⟪grd f ζ, μ⟫_ℝ := by
  have := isProbabilityMeasure_indexLaw hJ
  rw [Estimator.mean_eq _ hf, inner_grd_eq (J := J) hf hμ, ← mul_assoc, mul_comm π,
    ← integral_mul_sign hf (by fun_prop) (by fun_prop) fun _ => abs_sgnB _]
  refine integral_congr_ae (.of_forall fun d => ?_)
  simp only [gradEst, Draw.ξμ, replace, add_comm (d.σ • ζ), sgnB_true, sgnB_false]
  push_cast
  ring

/-- The sign `ς₃ sgn α_j`. -/
private noncomputable def indexSign (s : Bool × Fin J) : ℝ := sgnB s.1 * (SignType.sign (alpha J s.2) : ℤ)

/-- The point `ς₃ j t`. -/
private noncomputable def indexPoint (t : V) (s : Bool × Fin J) : V := ((sgnB s.1 * ((s.2 : ℕ) + 1 : ℕ) : ℤ) : ℝ) • t

@[fun_prop] private theorem measurable_indexSign : Measurable (indexSign (J := J)) := .of_discrete

omit [FiniteDimensional ℝ V] [BorelSpace V] in
@[fun_prop] private theorem measurable_indexPoint : Measurable (indexPoint (J := J) t) := .of_discrete

private theorem abs_indexSign (s : Bool × Fin J) : |indexSign s| = 1 := by
  rw [indexSign, abs_mul, abs_sgnB, abs_sign_alpha, mul_one]

/-- The expectation over `ξ` is `F_(ϑ_j)` at the point `ς₃ j t`. -/
private theorem integral_restLaw [IsProbabilityMeasure (indexLaw J)] (g : Bool) {F : V → ℝ} (hF : Measurable F) {b : ℝ}
    (bounded : ∀ x, |F x| ≤ b) :
    ∫ r, indexSign r.2.2 * F (indexPoint t r.2.2 + √(vth g J r.2.2.2) • r.1) ∂restLaw V J =
      ∫ s, indexSign s * smooth (vth g J s.2) F (indexPoint t s) ∂coin.prod (indexLaw J) := by
  rw [integral_prod_symm _ (.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) b
    (.of_forall fun p => by simpa [abs_mul, abs_indexSign] using bounded _))]
  conv_rhs => rw [← (measurePreserving_snd (μ := rayleigh.prod coin) (ν := coin.prod (indexLaw J))).map_eq,
    integral_map (by fun_prop) Measurable.of_discrete.aestronglyMeasurable]
  simp only [integral_const_mul, smooth_eq_integral hF]

omit [BorelSpace V] in
/-- The expectation over `j` and `ς₃` is `1 / C_J` times the sum that defines the extrapolation. -/
private theorem integral_index (hJ : 1 ≤ J) (g : Bool) (F : V → ℝ) :
    ∫ s, indexSign s * smooth (vth g J s.2) F (indexPoint t s) ∂coin.prod (indexLaw J) = extra g J F t / cJ J := by
  have := isProbabilityMeasure_indexLaw hJ
  rw [integral_fintype .of_finite, Fintype.sum_prod_type_right, extra, Finset.sum_div]
  congr with j
  have abs_mul_sign : (|alpha J j| : ℚ) * (SignType.sign (alpha J j) : ℤ) = (alpha J j : ℝ) := by
    rcases (alpha_ne_zero j).lt_or_gt with h | h <;> simp [-Rat.cast_abs, h, abs_of_neg, abs_of_pos]
  simp only [← Set.singleton_prod_singleton, measureReal_def, Measure.prod_prod, coin_singleton, indexLaw_singleton,
    Fintype.sum_bool, indexPoint, indexSign, sgnB_true, sgnB_false, ENNReal.toReal_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  simp only [one_mul, neg_mul, Int.cast_neg, Int.cast_natCast, neg_smul, Int.cast_one, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [← abs_mul_sign]
  field

/-- PAPER. P03 Lemma 11.3 (Extrapolation), for every `ζ`. -/
theorem mean_extraEst (hJ : 1 ≤ J) (hf : IsAcceptanceFunction f) (g : Bool) :
    (extraEst (J := J) g t ζ).mean f = 2 * π * extra g J (tilt f ζ) t / cJ J := by
  have := isProbabilityMeasure_indexLaw hJ
  rw [Estimator.mean_eq _ hf, mul_div_assoc, ← integral_index hJ,
    ← integral_restLaw g (measurable_tilt hf ζ) (abs_tilt_le hf ζ),
    ← integral_mul_sign hf (by fun_prop) (by fun_prop) fun _ => abs_indexSign _]
  refine integral_congr_ae (.of_forall fun d => ?_)
  simp only [extraEst, indexPoint, indexSign, add_right_comm _ (d.σ • ζ), sgnB_true, sgnB_false]
  push_cast
  ring

/-- `s e^(-π s² / 2) ≤ (π e)^(-1/2)` -/
private theorem abs_mul_exp_le (s : ℝ) : |s| * exp (-π * s ^ 2 / 2) ≤ √(π * exp 1)⁻¹ := by
  refine le_sqrt_of_sq_le ?_
  rw [mul_pow, sq_abs, ← exp_nat_mul, mul_inv, le_inv_mul_iff₀ pi_pos, ← exp_neg, ← mul_assoc]
  convert mul_exp_neg_le_exp_neg_one (π * s ^ 2) using 3
  ring

/-- The density `π |s| e^(-π s²)` is at most `(2π/e)^(1/2)` times the density of `ν_(√2)`. -/
private theorem withDensity_le : (volume.withDensity fun s => .ofReal (π * |s| * exp (-π * s ^ 2))) ≤
    ENNReal.ofReal √(2 * π / exp 1) • gaussianMeasure ℝ √2 := by
  have factor : √(2 * π / exp 1) * (√2)⁻¹ = π * √(π * exp 1)⁻¹ := by
    rw [← sqrt_inv, ← sqrt_mul (by positivity), ← sqrt_sq pi_pos.le, ← sqrt_mul (by positivity), sqrt_sq pi_pos.le]
    congr 1
    field
  rw [gaussianMeasure_eq_withDensity_inv (by positivity), smul_withDensity_ofReal (sqrt_nonneg _)]
  refine withDensity_ofReal_mono fun s => ?_
  rw [gaussianWeight, Module.finrank_self, pow_one, sq_sqrt zero_le_two, norm_eq_abs, sq_abs, ← mul_assoc, factor]
  calc π * |s| * exp (-π * s ^ 2) = π * (|s| * exp (-π * s ^ 2 / 2)) * exp (-π * s ^ 2 / 2) := by
        rw [mul_assoc, mul_assoc, mul_assoc, ← exp_add, add_halves]
    _ ≤ _ := by grw [abs_mul_exp_le s, mul_div_assoc]

/-- PAPER. P03 Lemma 11.3, last assertion, as an inequality of measures. -/
theorem map_ξμ_le (hJ : 1 ≤ J) (hμ : ‖μ‖ = 1) : (drawLaw V J).map (·.ξμ μ) ≤
    ENNReal.ofReal √(2 * π / exp 1) • normal (1 + InnerProductSpace.rankOne ℝ μ μ) ∧ √(2 * π / exp 1) < 1.53 := by
  have := isProbabilityMeasure_indexLaw hJ
  have signed := (MeasurePreserving.mk (by fun_prop) map_rayleigh_sign).comp
    (measurePreserving_fst (ν := coin.prod (indexLaw J)))
  have pair := ((MeasurePreserving.id (gaussianMeasure V 1)).prod signed).comp (measurePreserving_snd (μ := signLaw))
  constructor
  · rw [← map_replace_sqrt_two hμ, ← Measure.map_smul _ measurable_replace.aemeasurable, ← Measure.prod_smul_right]
    refine le_trans (le_of_eq ?_) (Measure.map_mono (Measure.prod_mono le_rfl withDensity_le) measurable_replace)
    rw [← pair.map_eq, Measure.map_map measurable_replace pair.measurable]
    rfl
  · interval

/-- PAPER. P03 Lemma 11.3 as printed, in the setting of Definition 11.2. -/
theorem expectations (hJ : 1 ≤ J) (hf : IsAcceptanceFunction f) (_lower : 0.45 ≤ ‖ζ‖ ^ 2) (_upper : ‖ζ‖ ^ 2 ≤ 0.5)
    (hμ : ‖μ‖ = 1) :
    (gradEst (J := J) ζ μ).mean f = π * ⟪grd f ζ, μ⟫_ℝ ∧
      (extraEst (J := J) true t ζ).mean f = 2 * π * extra true J (tilt f ζ) t / cJ J ∧
      (extraEst (J := J) false t ζ).mean f = 2 * π * extra false J (tilt f ζ) t / cJ J ∧
      (∃ ϖ : V → ℝ, Measurable ϖ ∧ (∀ x, ϖ x ≤ √(2 * π / exp 1)) ∧ (drawLaw V J).map (·.ξμ μ) =
        (normal (1 + InnerProductSpace.rankOne ℝ μ μ)).withDensity fun x => .ofReal (ϖ x)) ∧
      √(2 * π / exp 1) < 1.53 := by
  have := isProbabilityMeasure_drawLaw (V := V) hJ
  obtain ⟨le, lt⟩ := map_ξμ_le (V := V) hJ hμ
  obtain ⟨ϖ, meas, density, mem⟩ := Measure.exists_density_le (sqrt_nonneg _) le
  exact ⟨mean_gradEst hJ hf hμ, mean_extraEst hJ hf true, mean_extraEst hJ hf false,
    ⟨ϖ, meas, fun x => (mem x).2, density⟩, lt⟩

end QL.P03

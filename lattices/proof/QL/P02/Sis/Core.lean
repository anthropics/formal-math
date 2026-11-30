/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Sis.Matrix
import QL.Num.Logs.Basic
import QL.Analysis.Matrix.OpNorm
import QL.P02.Trial.Perturb
import QL.Prob.Measure.Kernel
import QL.Prob.Measure.Mixture
import QL.Prob.Measure.Interval

/-! # Paper 2, proof of Proposition 7.2: the output of the trial; the part of the proof that all four trials share -/

public section

namespace QL.P02

open Euclid InnerProductSpace Real MeasureTheory Matrix

variable {n m : ℕ} {Z Tr : Type}

/-! ## Step 1 -/

instance : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

theorem ae_coin : ∀ᵐ c ∂coin, c.2 ∈ Set.Icc (0 : ℝ) 1 :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)

theorem integrableOn_of_coin {f : Bool × ℝ → ℝ} (hf : Integrable f coin) (bit) :
    IntegrableOn (fun t => f (bit, t)) (Set.Icc 0 1) := by
  by_contra h
  have null : (PMF.uniformOfFintype Bool).toMeasure {bit} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.2 h) (ae_iff.1 hf.prod_right_ae)
  simp at null

/-- Averaging over `𝔟`. -/
theorem integral_coin {f : Bool × ℝ → ℝ} (hf : Integrable f coin) : ∫ c, f c ∂coin =
    2⁻¹ * (∫ t in Set.Icc (0 : ℝ) 1, f (false, t)) + 2⁻¹ * ∫ t in Set.Icc (0 : ℝ) 1, f (true, t) := by
  rw [coin, integral_prod _ hf, integral_fintype .of_finite]
  simp [Measure.real, add_comm]

theorem width_eq (s Υ : ℝ) (c) : width s Υ c = s * exp (if c.1 then c.2 * Υ else 0) := by
  unfold width
  split_ifs <;> simp

theorem measurable_width (s Υ : ℝ) : Measurable (width s Υ) :=
  .ite (measurable_fst (measurableSet_singleton true)) (by fun_prop) measurable_const

namespace Params

variable {h ε δ Υ C K : ℝ} {b P η : ℚ}

/-- PAPER. P02 Algorithm 7.1 and the later trials as printed: the bound of step 5 is `T`. -/
theorem nearCutoff (hp : Params n m h ε δ b P η) (hΥ : 0 ≤ Υ) (hC : cT ≤ C) :
    NearCutoff C n m δ Υ fun _ => cutoff C n m δ Υ := by
  have cutoff_ge : 40 ≤ cutoff C n m δ Υ := hp.le_cutoff hΥ hC
  exact ⟨hC, measurable_const, fun _ _ => div_le_self (by linarith) (by norm_num), fun _ _ => by linarith⟩

/-- PAPER. P02 Proposition A.4, proof: the bound `T` of step 5 is changed by a factor between `e^(-3 ε')` and `e^(3 ε')`
that is a measurable function of `𝔟` and `t`, where `ε' ≤ 0.009`. -/
theorem nearCutoff_of_factor (hp : Params n m h ε δ b P η) (hΥ : 0 ≤ Υ) (hC : cT ≤ C) {ε' : ℝ} (hε' : ε' ≤ 0.009)
    {T : Bool × ℝ → ℝ} (meas : Measurable T) (near : ∀ c, c.2 ∈ Set.Icc (0 : ℝ) 1 →
      T c ∈ Set.Icc (exp (-(3 * ε')) * cutoff C n m δ Υ) (exp (3 * ε') * cutoff C n m δ Υ)) :
    NearCutoff C n m δ Υ T := by
  have cutoff_nonneg : 0 ≤ cutoff C n m δ Υ := by linarith [hp.le_cutoff hΥ hC]
  have factor_le : exp (3 * ε') ≤ 1.03 :=
    calc exp (3 * ε') ≤ exp 0.027 := by gcongr; linarith
      _ ≤ 1.03 := by logs
  refine ⟨hC, meas, fun c hc => ?_, fun c hc => ?_⟩
  · grw [← (near c hc).1, exp_neg, ← div_eq_inv_mul, factor_le]
  · grw [(near c hc).2, factor_le]

variable (hp : Params n m h ε δ b P η)
include hp

theorem le_trialBound (hΥ : 0 ≤ Υ) (hC : cT ≤ C) : 520 * (Υ + 1) ≤ trialBound C n m δ Υ := by
  logs [trialBound, hp.le_cutoff hΥ hC]

theorem one_le_trialBound (hΥ : 0 ≤ Υ) (hC : cT ≤ C) : 1 ≤ trialBound C n m δ Υ := by
  linarith [hp.le_trialBound hΥ hC]

/-- `0.494 ≥ 1.1 · 0.4` -/
theorem strong_le : 1.1 * (0.4 * δ) ≤ 0.494 * δ := by linarith [hp.delta_pos]

/-- The parameters are those of a trial. -/
theorem trialParams (hK : 1 ≤ K) : TrialParams n ε b P (0.4 * δ) K where
  two_le := hp.two_le
  eps_pos := hp.eps_pos
  eps_le := hp.eps_small
  b_pos := by logs
  P_pos := by logs
  one_le := by logs [hp.one_le_b, hp.one_le_P]
  kappa_pos := by logs
  kappa_le := by logs [hp.delta_le]
  one_le_K := hK

end Params

/-! ## The integral over the widths, also for the trials of Parts 2 and 3 -/

/-- `∫₀^∞ e^(exp 2λ) dλ ≤ e / (2 ln (1 / e))` for a number `0 < e < 1`, as `exp 2λ ≥ 1 + 2λ`. -/
theorem integral_Ioi_rpow_exp_le {e : ℝ} (e₀ : 0 < e) (e₁ : e < 1) :
    IntegrableOn (fun l => e ^ exp (2 * l)) (Set.Ioi 0) ∧
      ∫ l in Set.Ioi (0 : ℝ), e ^ exp (2 * l) ≤ e / (2 * log (1 / e)) := by
  have neg : 2 * log e < 0 := by linarith [log_neg e₀ e₁]
  have bound : IntegrableOn (fun l => e * exp (2 * log e * l)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi neg 0).const_mul e
  have le (l : ℝ) : e ^ exp (2 * l) ≤ e * exp (2 * log e * l) :=
    calc _ ≤ e ^ (1 + 2 * l) := by logs [add_one_le_exp (2 * l)]
      _ ≤ _ := by logs
  have int : IntegrableOn (fun l => e ^ exp (2 * l)) (Set.Ioi 0) :=
    bound.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun l => (norm_of_nonneg (by positivity)).trans_le (le l))
  refine ⟨int, (integral_mono int bound le).trans_eq ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi neg, one_div, log_inv, mul_zero, exp_zero]
  ring

/-- The same bound for the integral up to `Υ`. -/
theorem integral_rpow_exp_le_div {e Υ : ℝ} (e₀ : 0 < e) (e₁ : e < 1) (hΥ : 0 ≤ Υ) :
    ∫ l in (0 : ℝ)..Υ, e ^ exp (2 * l) ≤ e / (2 * log (1 / e)) := by
  obtain ⟨int, le⟩ := integral_Ioi_rpow_exp_le e₀ e₁
  rw [intervalIntegral.integral_of_le hΥ]
  exact (setIntegral_mono_set int (ae_of_all _ fun _ => by positivity) Set.Ioc_subset_Ioi_self.eventuallyLE).trans le

/-- `∫₀^Υ e^(exp 2λ) dλ ≤ ∫₀^∞ e^(exp 2λ) dλ ≤ e` for `0 < e ≤ 10⁻³`. -/
theorem integral_rpow_exp_le {e Υ : ℝ} (he : 0 < e) (he' : e ≤ 10⁻¹ ^ 3) (hΥ : 0 ≤ Υ) :
    ∫ l in (0 : ℝ)..Υ, e ^ (exp l ^ 2) ≤ e := by
  obtain ⟨int, le⟩ := integral_Ioi_rpow_exp_le he (by linarith)
  have whole : ∫ l in Set.Ioi (0 : ℝ), e ^ exp (2 * l) ≤ e := le.trans (by logs [1 ≤ log (1 / e)])
  simp only [← exp_nat_mul, Nat.cast_ofNat]
  rw [intervalIntegral.integral_of_le hΥ]
  exact (setIntegral_mono_set int (ae_of_all _ fun _ => by positivity) Set.Ioc_subset_Ioi_self.eventuallyLE).trans whole

/-- `∫₀^Υ e^(exp 2λ) dλ ≤ e / 10` for `0 < e ≤ 10⁻⁵`. -/
private theorem integral_rpow_exp_le_tenth {e Υ : ℝ} (e₀ : 0 < e) (e₁ : e ≤ 1 / 10 ^ 5) (hΥ : 0 ≤ Υ) :
    ∫ l in (0 : ℝ)..Υ, e ^ exp (2 * l) ≤ e / 10 :=
  (integral_rpow_exp_le_div e₀ (by linarith) hΥ).trans (by logs [5 ≤ log (1 / e)])

namespace Scheme

variable {S : Scheme n m Z} {B : List (QVec n)} {run : (Fin m → QVec n) → PMF (Option Z)} {h ε δ N C Υ : ℝ}
  {b P η rs s : ℚ} {K : (Fin m → QVec n) → PMF Tr} {res : Tr → Option Z} {per : Tr → Fin m → Vec (Fin m)}
  {T : Bool × ℝ → ℝ}

/-! ## The distribution of the output -/

private theorem measurable_matrix (w : Raw n m (Option Z)) :
    Measurable fun c => S.matrix B Υ (width s Υ c) c.1 w := by
  refine measurable_from_prod_countable_right fun bit => ?_
  cases bit
  · exact measurable_const (a := S.matrix B Υ s false w)
  rcases e : w.o with _ | z
  · simp only [matrix_none e, measurable_const]
  · simp only [matrix_true e]
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    simp only [Matrix.smul_apply, Matrix.sub_apply, mul_apply, transpose_apply, Tens.mat, of_apply, pt, PiLp.smul_apply,
      smul_eq_mul, width, ite_true]
    fun_prop

theorem measurable_out (hT : Measurable T) (w : Raw n m (Option Z)) :
    Measurable fun c => S.out B b s Υ (T c) (width s Υ c) c.1 w := by
  have large (y) : MeasurableSet {c | T c < ‖S.pt (width s Υ c) y‖ ^ 2} :=
    measurableSet_lt hT (((measurable_width ..).inv.smul_const _).norm.pow_const 2)
  have vector : Measurable (β := Ret n) fun bit => S.vector b s bit w := .of_discrete
  exact .prodMk (.ite ((large _).union (large _)) measurable_const (measurable_matrix w)) (vector.comp measurable_fst)

namespace Numbers

variable (hn : S.Numbers B h ε δ b P η rs s)
include hn

theorem measurable_raw (w : Raw n m (Option Z)) : Measurable fun c => S.raw B run (width s Υ c) w := by
  have pos (l) : 0 < s * exp l := mul_pos hn.s_pos (exp_pos l)
  have cont : Continuous fun l => (S.raw B run (s * exp l)).real w := by
    refine (LipschitzWith.of_dist_le' (K := 4 * n * m) fun l l' => ?_).continuous
    have log_ratio : log (s * exp l' / (s * exp l)) = l' - l := by
      rw [mul_div_mul_left _ _ hn.s_pos.ne', ← exp_sub, log_exp]
    grw [Real.dist_eq, ← PMF.pr_singleton, ← PMF.pr_singleton, PMF.abs_pr_sub_le_tv, hn.tv_raw_le (pos l) (pos l'),
      log_ratio, abs_sub_comm, Real.dist_eq]
  have exponent : Measurable fun c : Bool × ℝ => if c.1 then c.2 * Υ else 0 :=
    .ite (measurable_fst (measurableSet_singleton true)) (by fun_prop) measurable_const
  simpa only [width_eq, PMF.ofReal_real, Function.comp_def] using
    (cont.measurable.comp exponent).ennreal_ofReal

variable [Countable Z]

/-- The distribution of a function of steps 2 and 3 depends measurably on step 1. -/
theorem measurable_step {β : Type} [MeasurableSpace β] {g : Bool × ℝ → Raw n m (Option Z) → β}
    (hg : ∀ w, Measurable fun c => g c w) : Measurable fun c => ((S.raw B run (width s Υ c)).map (g c)).toMeasure :=
  PMF.measurable_toMeasure_map hn.measurable_raw hg

theorem isProbabilityMeasure_trial (hT : Measurable T) : IsProbabilityMeasure (S.trial B run b s Υ T) :=
  Measure.isProbabilityMeasure_bind_of_measurable (hn.measurable_step (measurable_out hT))

theorem ae_trial (hT : Measurable T) {p : TrialOut n → Prop} (hp : MeasurableSet {o | p o})
    (h : ∀ c, c.2 ∈ Set.Icc (0 : ℝ) 1 → ∀ w, S.Occurs B run w.y w.o → S.Sample B w.y' →
      p (S.out B b s Υ (T c) (width s Υ c) c.1 w)) : ∀ᵐ o ∂S.trial B run b s Υ T, p o := by
  refine Measure.ae_bind_of_ae (hn.measurable_step (measurable_out hT)) hp (ae_coin.mono fun c hc => ?_)
  refine PMF.ae_map_of_support _ _ hp fun w hw => ?_
  obtain ⟨occurs, sample⟩ := (hn.mem_support_raw (hn.width_pos Υ c)).1 hw
  exact h c hc w occurs sample

theorem integral_trial (hT : Measurable T) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : TrialOut n → E}
    (hf : StronglyMeasurable f) (int : Integrable f (S.trial B run b s Υ T)) :
    Integrable (fun c => ∫ w, f (S.out B b s Υ (T c) (width s Υ c) c.1 w) ∂S.law B run (width s Υ c)) coin ∧
      ∫ o, f o ∂S.trial B run b s Υ T =
        ∫ c, ∫ w, f (S.out B b s Υ (T c) (width s Υ c) c.1 w) ∂S.law B run (width s Υ c) ∂coin := by
  simp only [← PMF.integral_map_eq _ _ hf]
  exact Measure.integral_bind_eq (hn.measurable_step (measurable_out hT)) int

/-- The part with `𝔟 = 0`, for an event that depends on the vector alone. -/
theorem le_real_outside (hT : Measurable T) (X : Set (Vec (Fin n))) :
    2⁻¹ * (S.raw B run s).prob {w | ∃ u, S.vector b s false w = some u ∧ toSpace u ∉ X} ≤
      (S.trial B run b s Υ T).real (Outside X) := by
  have prob : IsProbabilityMeasure (S.trial B run b s Υ T) := hn.isProbabilityMeasure_trial hT
  have hX : MeasurableSet (Outside X) := measurableSet_outside X
  obtain ⟨int, eq⟩ := hn.integral_trial (run := run) (Υ := Υ) hT (f := (Outside X).indicator (1 : TrialOut n → ℝ))
    (stronglyMeasurable_one.indicator hX) ((integrable_const 1).indicator hX)
  rw [← integral_indicator_one hX, eq, integral_coin int, ← PMF.real_toMeasure _ .of_discrete,
    ← integral_indicator_one .of_discrete]
  refine le_add_of_le_of_nonneg (le_of_eq ?_) (mul_nonneg (by norm_num) (integral_nonneg fun _ =>
    integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _))
  have event (t σ w) : (Outside X).indicator (1 : TrialOut n → ℝ) (S.out B b s Υ t σ false w) =
      {w | ∃ u, S.vector b s false w = some u ∧ toSpace u ∉ X}.indicator 1 w := rfl
  simp [width, event]

variable (hs : S.Sound B run N h)
include hs

/-! ## The expectation of `R` before step 5 -/

theorem integrable_mean (hΥ : 0 ≤ Υ) : Integrable (fun c => S.mean B run Υ (width s Υ c) c.1) coin := by
  let κ : ProbabilityTheory.Kernel (Bool × ℝ) (Pts n n) := ⟨_, hn.measurable_step (run := run) (Υ := Υ) fun w =>
    continuous_ofMat.measurable.comp (measurable_matrix (S := S) (B := B) (s := s) (Υ := Υ) w)⟩
  have step (c) : ∫ A, A ∂κ c = S.mean B run Υ (width s Υ c) c.1 :=
    PMF.integral_map_eq _ _ stronglyMeasurable_id
  have bound_pos : 0 < 12 * N * (Υ + 1) * (n * m) := by positivity [hn.two_le_mul, hn.two_le, hn.one_le]
  refine .of_bound ?_ (12 * N * (Υ + 1) * (n * m)) (ae_of_all _ fun c => ?_)
  · simpa only [← step, id] using (stronglyMeasurable_id.integral_kernel (κ := κ)).aestronglyMeasurable
  · obtain ⟨int, le⟩ := hn.integral_norm_matrix_sq_le hs (hn.width_pos Υ c) hΥ (bit := c.1)
    refine (norm_integral_le_integral_norm _).trans (integral_le_of_sq_le bound_pos ?_ int le)
    exact (hn.integrable_matrix hs (hn.width_pos Υ c) hΥ).norm

omit [Countable Z] in
/-- `E[R | 𝔟 = 1] = ∫₀^Υ G(s e^λ) dλ`, where `G(σ)` is the mean for `Υ = 1`. -/
private theorem integral_mean_true (hΥ : 0 ≤ Υ) (A : Pts n n) :
    ∫ t in Set.Icc (0 : ℝ) 1, ⟪A, S.mean B run Υ (s * exp (t * Υ)) true⟫_ℝ =
      ∫ l in (0 : ℝ)..Υ, ⟪A, S.mean B run 1 (s * exp l) true⟫_ℝ := by
  have scale (l : ℝ) : ⟪A, S.mean B run Υ (s * exp l) true⟫_ℝ = Υ * ⟪A, S.mean B run 1 (s * exp l) true⟫_ℝ := by
    have pos : 0 < s * exp l := mul_pos hn.s_pos (exp_pos _)
    rw [hn.inner_mean_true hs pos hΥ, hn.inner_mean_true hs pos zero_le_one, one_mul]
  simp only [scale]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.mul_integral_comp_mul_right (f := fun l => ⟪A, S.mean B run 1 (s * exp l) true⟫_ℝ), zero_mul,
    one_mul]

/-- `E[R] = E[R | 𝔟 = 0] / 2 + ∫₀^Υ G(s e^λ) dλ / 2` -/
private theorem inner_integral_mean (hΥ : 0 ≤ Υ) (A : Pts n n) :
    ⟪A, ∫ c, S.mean B run Υ (width s Υ c) c.1 ∂coin⟫_ℝ = 2⁻¹ * ⟪A, S.mean B run 0 s false⟫_ℝ +
      2⁻¹ * ∫ l in (0 : ℝ)..Υ, ⟪A, S.mean B run 1 (s * exp l) true⟫_ℝ := by
  have int : Integrable (fun c => S.mean B run Υ (width s Υ c) c.1) coin := hn.integrable_mean hs hΥ
  rw [← integral_inner int, integral_coin (int.const_inner A), ← integral_mean_true hn hs hΥ]
  simp only [width, Bool.false_eq_true, ite_false, ite_true, integral_const, probReal_univ, one_smul]
  rfl

/-- `tr ∫₀^Υ G(s e^λ) dλ = F(s⁺) - F(s)` -/
private theorem integral_trace : ∫ l in (0 : ℝ)..ups η rs B s, ⟪ofMat 1, S.mean B run 1 (s * exp l) true⟫_ℝ =
    S.succ B run (sPlus η rs B s) - S.succ B run s := by
  rw [← integral_mean_true hn hs hn.ups_nonneg]
  set Υ := ups η rs B s
  have int : IntegrableOn (fun t => ⟪ofMat 1, S.mean B run Υ (s * exp (t * Υ)) true⟫_ℝ) (Set.Icc 0 1) :=
    integrableOn_of_coin ((hn.integrable_mean hs hn.ups_nonneg).const_inner (ofMat 1)) true
  have deriv (t : ℝ) : HasDerivAt (fun t => S.succ B run (s * exp (t * Υ)))
      ⟪ofMat 1, S.mean B run Υ (s * exp (t * Υ)) true⟫_ℝ t := by
    have pos : 0 < s * exp (t * Υ) := mul_pos hn.s_pos (exp_pos _)
    have chain := (hn.hasDerivAt_succ hs (t * Υ)).comp t (hasDerivAt_mul_const Υ)
    rw [hn.inner_mean_true hs pos zero_le_one, one_mul, mul_comm] at chain
    rwa [hn.inner_mean_true hs pos hn.ups_nonneg]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 int),
    one_mul, zero_mul, exp_zero, mul_one, hn.mul_exp_ups]

/-- Averaging over `𝔟` before step 5: the bound is `1.8 m ε'` for `𝔟 = 1` and `e` for `𝔟 = 0`. -/
theorem blind_integral_mean [Countable Tr] (hk : S.Hides B run K res per) (hΥ : 0 ≤ Υ) {e : ℝ}
    (blind : Blind (smoothSpan ε B s P) e (S.mean B run 0 s false)) :
    Blind (smoothSpan ε B s P) (2⁻¹ * (1.8 * m * epsBar n m ε + e)) (∫ c, S.mean B run Υ (width s Υ c) c.1 ∂coin) := by
  intro u hu h₁ v h₂
  have pos : 0 < epsBar n m ε :=
    sub_pos.2 (one_lt_pow₀ (lt_add_of_pos_right _ hn.eps_pos) (two_pos.trans_le hn.two_le_mul).ne')
  have cont : Continuous fun l => 18 * m * epsBar n m ε ^ exp (2 * l) := by
    have exponent : Continuous fun l => exp (2 * l) := by fun_prop
    exact (continuous_const.rpow exponent fun _ => .inl pos.ne').const_mul _
  have wide : |∫ l in (0 : ℝ)..Υ, ⟪tmul u v, S.mean B run 1 (s * exp l) true⟫_ℝ| ≤ 1.8 * m * epsBar n m ε :=
    calc _ ≤ ∫ l in (0 : ℝ)..Υ, 18 * m * epsBar n m ε ^ exp (2 * l) := by
          rw [← norm_eq_abs, intervalIntegral.integral_of_le hΥ, intervalIntegral.integral_of_le hΥ]
          refine norm_integral_le_of_norm_le cont.integrableOn_Ioc
            ((ae_restrict_mem measurableSet_Ioc).mono fun l hl => ?_)
          have at_width := hn.blind_mean_true hs hk (one_le_exp hl.1.le) zero_le_one u hu h₁ v h₂
          rwa [mul_comm (exp _), ← exp_nat_mul, Nat.cast_ofNat, one_mul] at at_width
      _ ≤ 18 * m * (epsBar n m ε / 10) := by
          grw [intervalIntegral.integral_const_mul, integral_rpow_exp_le_tenth pos hn.epsBar_small hΥ]
      _ = _ := by ring
  grw [inner_integral_mean hn hs hΥ, abs_add_le, abs_mul, abs_mul, blind u hu h₁ v h₂, wide,
    abs_of_pos (inv_pos.2 two_pos), ← mul_add, add_comm]

omit [Countable Z] in
/-- `E[tr R | 𝔟 = 0] ≥ 1.6 (2π Q - F(s))`, where `Q = Pr[χ = 1, ‖u‖ > b s]`. -/
private theorem le_trace_mean_false : 1.6 * (2 * π * (S.raw B run s).prob {w | ∃ z, w.o = some z ∧
    (b * s) ^ 2 < normSq (S.comb z w.y)} - S.succ B run s) ≤ ⟪ofMat 1, S.mean B run 0 s false⟫_ℝ := by
  set A : Set (Raw n m (Option Z)) := {w | ∃ z, w.o = some z ∧ (b * s) ^ 2 < normSq (S.comb z w.y)}
  have int : Integrable (fun w => 2 * π * A.indicator 1 w) (S.law B run s) :=
    ((integrable_const _).indicator .of_discrete).const_mul _
  rw [hn.inner_mean hs hn.s_pos le_rfl, succ_eq_integral, ← PMF.real_toMeasure _ .of_discrete,
    ← integral_indicator_one .of_discrete, ← integral_const_mul, ← integral_sub int integrable_chi,
    ← integral_const_mul]
  refine integral_mono_ae ((int.sub integrable_chi).const_mul _)
    ((hn.integrable_matrix hs hn.s_pos le_rfl).const_inner _) ((hn.ae_law hn.s_pos).mono fun w hw => ?_)
  rcases e : w.o with _ | z
  · simp [matrix_none e, e, A, chi, ofMat_zero]
  have length_le : (B.length : ℝ) ≤ n := mod_cast hn.pair.indep.length_le
  have dim_pos : (0 : ℝ) < n := two_pos.trans_le hn.two_le_cast
  simp only [inner_ofMat_one, hs.trace_matrix_false hw.1 e, e, chi, Option.elim_some]
  by_cases hA : w ∈ A
  · have long : √n < ‖S.uhat s z w.y‖ := hs.sqrt_lt_norm_uhat hn (e ▸ hw.1) (by simpa [A, e] using hA)
    calc _ = 1.6 * (2 * π - 1) := by rw [Set.indicator_of_mem hA, Pi.one_apply, mul_one]
      _ = 1.6 / n * (2 * π * √n ^ 2 - n) := by rw [sq_sqrt dim_pos.le]; field
      _ ≤ _ := by gcongr
  · calc _ = (-1.6 : ℝ) := by rw [Set.indicator_of_notMem hA]; ring
      _ = 1.6 / n * (0 - n) := by field
      _ ≤ _ := by gcongr; positivity

omit hn hs [Countable Z] in
/-- A vector outside `𝒳` is returned unless `χ = 0`, `‖u‖ > b s` or `u ∈ 𝒳`. -/
private theorem succ_le (X : Set (Vec (Fin n))) : S.succ B run s ≤
    (S.raw B run s).prob {w | ∃ u, S.vector b s false w = some u ∧ toSpace u ∉ X} +
      ((S.raw B run s).prob {w | ∃ z, w.o = some z ∧ (b * s) ^ 2 < normSq (S.comb z w.y)} + S.hit B run s X) := by
  rw [succ, ← map_o_raw, PMF.pr_map]
  grw [hit, ← PMF.pr_union_le, ← PMF.pr_union_le]
  refine PMF.pr_mono _ fun w hw => ?_
  obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 hw
  by_cases long : (b * s) ^ 2 < normSq (S.comb z w.y)
  · exact .inr (.inl ⟨z, e, long⟩)
  by_cases mem : toSpace (S.comb z w.y) ∈ X
  · exact .inr (.inr ⟨z, e, mem⟩)
  · exact .inl ⟨_, vector_eq_some.2 ⟨rfl, z, e, rfl, not_lt.1 long⟩, mem⟩

/-! ## The conditions of Definition 6.1 -/

variable (hT : NearCutoff C n m δ (ups η rs B s) T)
include hT

/-- (Boundedness) -/
private theorem ae_abs_le : ∀ᵐ o ∂S.trial B run b s (ups η rs B s) T, ∀ i j,
    |o.1 i j| ≤ N * trialBound C n m δ (ups η rs B s) := by
  have cutoff_ge : 40 ≤ cutoff C n m δ (ups η rs B s) := hn.le_cutoff hn.ups_nonneg hT.le_C
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => hn.ae_trial hT.meas
    (measurableSet_le (by fun_prop) measurable_const) fun c hc w hw hw' => ?_
  simp only [out]
  split_ifs with large
  · simp only [Matrix.zero_apply, abs_zero, trialBound]
    positivity [hs.one_le, hn.ups_nonneg]
  · obtain ⟨first, second⟩ := not_or.1 large
    exact (hs.valid hw hw').abs_matrix_le hn.two_le hs.one_le (hn.width_pos ..) hn.ups_nonneg cutoff_ge
      ((not_lt.1 first).trans (hT.upper c hc)) ((not_lt.1 second).trans (hT.upper c hc)) i j

/-- Step 5 changes `E[R]` by a matrix of Frobenius norm at most `10⁻⁴ δ / n²`. -/
private theorem norm_integral_mean_sub_le : ‖∫ c, S.mean B run (ups η rs B s) (width s (ups η rs B s) c) c.1 ∂coin -
    ofMat (meanMat (S.trial B run b s (ups η rs B s) T) (·.1))‖ ≤ 1e-4 * δ / n ^ 2 := by
  have prob : IsProbabilityMeasure (S.trial B run b s (ups η rs B s) T) := hn.isProbabilityMeasure_trial hT.meas
  let i₀ : Fin n := ⟨0, two_pos.trans_le hn.two_le⟩
  have meas : StronglyMeasurable fun o : TrialOut n => ofMat o.1 :=
    (continuous_ofMat.measurable.comp measurable_fst).stronglyMeasurable
  have int : Integrable (fun o : TrialOut n => ofMat o.1) (S.trial B run b s (ups η rs B s) T) :=
    .of_bound meas.aestronglyMeasurable _ ((ae_abs_le hn hs hT).mono fun o ho =>
      (norm_ofMat _).trans_le (frob_le_card_mul ((abs_nonneg _).trans (ho i₀ i₀)) ho))
  obtain ⟨int', eq⟩ := hn.integral_trial hT.meas meas int
  rw [ofMat_meanMat int, eq, ← integral_sub (hn.integrable_mean hs hn.ups_nonneg) int']
  simpa using norm_integral_le_of_norm_le_const (ae_coin.mono fun c hc =>
    hn.norm_mean_sub_le hs (hn.width_pos ..) hn.ups_nonneg hT.le_C (hT.lower c hc))

/-- (Orthogonality) -/
private theorem norm_act_le (blind : Blind (smoothSpan ε B s P) (1e-4 * δ / n ^ 2)
      (∫ c, S.mean B run (ups η rs B s) (width s (ups η rs B s) c) c.1 ∂coin)) {w} (hw : w ∈ smoothSpan ε B s P) :
    ‖lin (meanMat (S.trial B run b s (ups η rs B s) T) (·.1))ᵀ w‖ ≤ 0.4 * δ * ‖w‖ / (200 * n ^ 2) := by
  have after : Blind (smoothSpan ε B s P) (1e-4 * δ / n ^ 2 + 1e-4 * δ / n ^ 2)
      (ofMat (meanMat (S.trial B run b s (ups η rs B s) T) (·.1))) := fun u hu h₁ v h₂ => by
    have change := (abs_real_inner_le_norm (tmul u v) _).trans
      (mul_le_mul_of_nonneg_left (norm_integral_mean_sub_le hn hs hT) (norm_nonneg _))
    rw [norm_tmul, h₁, h₂, one_mul, one_mul, inner_sub_right] at change
    have before := blind u hu h₁ v h₂
    exact abs_le.2 ⟨by linarith [abs_le.1 change, abs_le.1 before], by linarith [abs_le.1 change, abs_le.1 before]⟩
  calc _ ≤ (1e-4 * δ / n ^ 2 + 1e-4 * δ / n ^ 2) * ‖w‖ := by
        simpa only [transp_ofMat] using after.norm_transp_le (by positivity [hn.delta_pos]) hw
    _ = 2e-4 * (δ * ‖w‖ / n ^ 2) := by ring
    _ ≤ 0.4 / 200 * (δ * ‖w‖ / n ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity [hn.delta_pos])
    _ = _ := by ring

/-- The left side of (Subspace avoidance) and of (Differences). -/
theorem le_trace_add (top : 0.99 * δ ≤ S.succ B run (sPlus η rs B s)) {X}
    (hX : S.hit B run s X ≤ 0.72 * S.succ B run s) :
    0.494 * δ ≤ (meanMat (S.trial B run b s (ups η rs B s) T) (·.1)).trace +
      10 * (S.trial B run b s (ups η rs B s) T).real (Outside X) := by
  have hδ : 0 < δ := hn.delta_pos
  have before := inner_integral_mean hn hs hn.ups_nonneg (ofMat 1)
  rw [integral_trace hn hs] at before
  have change : |⟪ofMat 1, ∫ c, S.mean B run (ups η rs B s) (width s (ups η rs B s) c) c.1 ∂coin⟫_ℝ -
      (meanMat (S.trial B run b s (ups η rs B s) T) (·.1)).trace| ≤ 1e-4 * δ := by
    rw [← inner_ofMat_one, ← inner_sub_right]
    grw [abs_real_inner_le_norm, norm_integral_mean_sub_le hn hs hT, norm_ofMat_one, Fintype.card_fin]
    logs [hn.two_le]
  set Q := (S.raw B run s).prob {w | ∃ z, w.o = some z ∧ (b * s) ^ 2 < normSq (S.comb z w.y)}
  set F := S.succ B run
  set trace := ⟪ofMat 1, ∫ c, S.mean B run (ups η rs B s) (width s (ups η rs B s) c) c.1 ∂coin⟫_ℝ
  set p := (S.trial B run b s (ups η rs B s) T).real (Outside X)
  have trace_ge : 0.8 * (2 * π * Q - F s) + 2⁻¹ * (F (sPlus η rs B s) - F s) ≤ trace := by
    linarith [le_trace_mean_false hn hs]
  have outside_ge : 2⁻¹ * (0.28 * F s - Q) ≤ p := by
    linarith [succ_le (S := S) (B := B) (run := run) (b := b) (s := s) X,
      hn.le_real_outside (run := run) (Υ := ups η rs B s) hT.meas X]
  have long_nonneg : 0 ≤ (1.6 * π - 5) * Q := mul_nonneg (by linarith [pi_gt_d2]) (PMF.pr_nonneg ..)
  have succ_nonneg : 0 ≤ F s := succ_mem.1
  have sum_ge : 0.495 * δ ≤ trace + 10 * p :=
    calc 0.495 * δ ≤ 2⁻¹ * F (sPlus η rs B s) := by linarith
      _ ≤ 2⁻¹ * F (sPlus η rs B s) + (1.6 * π - 5) * Q + (1.4 - 1.3) * F s := by linarith
      _ ≤ trace + 10 * p := by linarith
  linarith [(abs_le.1 change).2]

/-- The part of the proof of Proposition 7.2 that all four trials share. `top` is the step on large widths, `blind` is
(Orthogonality) before step 5. -/
theorem trialWith (top : 0.99 * δ ≤ S.succ B run (sPlus η rs B s))
    (blind : Blind (smoothSpan ε B s P) (1e-4 * δ / n ^ 2)
      (∫ c, S.mean B run (ups η rs B s) (width s (ups η rs B s) c) c.1 ∂coin))
    (avoid : ∀ W : Submodule ℝ (Vec (Fin n)), (¬∀ y ∈ smoothPart ε B s P, y ∈ W) →
      S.hit B run s W ≤ 0.72 * S.succ B run s) :
    TrialWith 200 (0.494 * δ) ε b P (0.4 * δ) (N * trialBound C n m δ (ups η rs B s)) B s
      (S.trial B run b s (ups η rs B s) T) where
  prob := hn.isProbabilityMeasure_trial hT.meas
  cols := by
    refine hn.ae_trial hT.meas ((((subTensor (spanL B) (Fin n)).closed_of_finiteDimensional.preimage
      continuous_ofMat).measurableSet.preimage measurable_fst).congr (Set.ext fun _ => mem_subTensor))
      fun c _ w hw hw' => ?_
    simp only [out]
    split_ifs
    exacts [fun _ => zero_mem _, mem_subTensor.1 (hn.matrix_mem (hs.valid hw hw'))]
  vec := hn.ae_trial hT.meas (measurable_snd (MeasurableSet.of_discrete
    (s := {r : Ret n | ∀ u, r = some u → toSpace u ∈ latL B ∧ ‖toSpace u‖ ≤ b * s})))
    fun _ _ _ hw hw' _ => (hs.valid hw hw').vector_mem hn.mul_s_nonneg
  blind _ := norm_act_le hn hs hT blind
  dich W hW := hn.le_trace_add hs hT top (avoid W hW)
  mom := ae_abs_le hn hs hT

end Numbers

end Scheme

end QL.P02

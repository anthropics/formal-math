/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Text.Alg.Law.Chance
public import QL.Algo.Draw.Gaussian.Tails
import QL.Algo.Draw.Gaussian.Half
import QL.Prob.Laws.Avg
import Mathlib.MeasureTheory.Function.Floor
import QL.Gauss.Int.Basic
import QL.Comb.List.Basic
import QL.Num.Logs.Basic
import QL.Prob.Measure.Density
import QL.Lattice.Euclid.Flag.Basic
public import QL.Prob.Pmf.Bits
public import QL.Algo.Draw.Gaussian.Cut
public import QL.Text.Alg.Course.Meets
public import QL.Comb.List.Split
import QL.Comb.Sums
public import Crypto.Util.Omega
public import QL.Prob.Laws.LeadingOnes

/-! # The exact sampler of [BLPRS13, Section 5], as a procedure over the real numbers -/

public section

namespace QL.BLPRS.Exact

open Euclid Alg Draw Klein Real InnerProductSpace
open scoped ENNReal

variable {α : Type} {q : ℝ}

/-! ## The draws -/

/-- The lower bounds for `θ` that the approximations `a` give. -/
@[expose] noncomputable def lows (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => raise t (lows a t) (a t)

private theorem lows_le {a : ℕ → ℝ} {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) (h : ∀ t, |a t - θ| ≤ 2⁻¹ ^ (t + 2)) (t) :
    lows a t ≤ θ ∧ θ ≤ lows a t + 2⁻¹ ^ t := by
  induction t with
  | zero => simpa [lows] using hθ
  | succ t ih =>
    have near := abs_le.1 (h t)
    simp only [lows, raise, pow_succ] at near ⊢
    grind

/-- An exact Bernoulli draw with the parameter `θ`, from approximations of `θ`. -/
theorem leadingOnes_bind_bernoulliReal {a : ℕ → ℝ} {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) (h : ∀ t, |a t - θ| ≤ 2⁻¹ ^ (t + 2)) :
    (PMF.leadingOnes.bind fun t => PMF.bernoulliReal (2 ^ (t + 1) * (lows a (t + 1) - lows a t))) =
      PMF.bernoulliReal θ := by
  have mem t : 2 ^ (t + 1) * (lows a (t + 1) - lows a t) ∈ Set.Icc (0 : ℝ) 1 := by
    have gain : lows a (t + 1) - lows a t ≤ 2⁻¹ ^ (t + 1) :=
      sub_le_iff_le_add'.2 (max_le (le_add_of_nonneg_right (by positivity)) (min_le_right ..))
    refine ⟨mul_nonneg (by positivity) (sub_nonneg.2 (le_max_left ..)), ?_⟩
    calc _ ≤ (2 : ℝ) ^ (t + 1) * 2⁻¹ ^ (t + 1) := by gcongr
      _ = 1 := by simp
  have term t : PMF.leadingOnes.real t * (2 ^ (t + 1) * (lows a (t + 1) - lows a t)) = lows a (t + 1) - lows a t := by
    simp [PMF.real_leadingOnes]
  have total : HasSum (fun t => PMF.leadingOnes.real t * (2 ^ (t + 1) * (lows a (t + 1) - lows a t))) θ := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun t => mul_nonneg (PMF.leadingOnes.real_nonneg t) (mem t).1]
    simp only [term, Finset.sum_range_sub, show lows a 0 = 0 from rfl, sub_zero]
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)))
    obtain ⟨lower, upper⟩ := lows_le hθ h t
    exact abs_le.2 ⟨by linarith, (sub_nonpos.2 lower).trans (by positivity)⟩
  refine PMF.ext_real fun o => ?_
  rw [PMF.real_bind, PMF.expectation]
  cases o
  · simp only [(PMF.real_bernoulliReal hθ).2, (PMF.real_bernoulliReal (mem _)).2, mul_one_sub]
    exact (PMF.leadingOnes.hasSum_real.sub total).tsum_eq
  · simp only [(PMF.real_bernoulliReal hθ).1, (PMF.real_bernoulliReal (mem _)).1, total.tsum_eq]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The oracle that answers as `answer` says. -/
noncomputable abbrev law : Laws (steps F) := .one answer

/-- `t` terminates with probability one, its output has the distribution `μ`, and the expected number of draws, of
operations with real numbers and of rounds of loops is at most `T`, for vectors with `n` coordinates. -/
@[expose] def Runs (n : ℕ) (t : Alg (steps F) α) (μ : PMF α) (T : ℕ) : Prop :=
  t.Dist law μ ∧ t.wp (law.fn fun q => price n q) 1 0 ≤ T

private theorem fn_half (p : Step F → ℝ≥0∞) (g : Bool → ℝ≥0∞) :
    law.fn p (.bern 2⁻¹) g = p (.bern 2⁻¹) + (2⁻¹ * g false + 2⁻¹ * g true) := by
  have : ENNReal.ofReal 2⁻¹ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos]; simp
  simp [Laws.fn, answer, Laws.one, PMF.bernoulliReal, this, add_comm]

theorem dist_count : (count (F := F)).Dist law PMF.leadingOnes := by
  intro f
  refine le_antisymm ((wp_loop_le (fun t => ∑' j, 2⁻¹ ^ (j + 1) * f (t + j)) (fun t => le_of_eq ?_) 0).trans_eq
    (by simp; rfl)) ?_
  · rw [zero_add, wp_bind, wp_ask, fn_half,
      tsum_eq_zero_add' (f := fun j => 2⁻¹ ^ (j + 1) * f (t + j)) ENNReal.summable]
    simp [← ENNReal.tsum_mul_left, pow_succ', mul_assoc, add_comm, add_left_comm]
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun M => ?_
    suffices ∀ t, ∑ j ∈ Finset.range M, 2⁻¹ ^ (j + 1) * f (t + j) ≤
        (loop (fun t => (ask (S := steps F) (.bern 2⁻¹)).bind
        fun a : Bool => .pure (bif a then .inr t else .inl (t + 1))) t).wp (law.fn 0) 0 f by
          simpa only [zero_add] using! this 0
    induction M with
    | zero => simp
    | succ M ih =>
      intro t
      rw [wp_loop_eq (law.good 0), zero_add, wp_bind, wp_ask, fn_half, Finset.sum_range_succ']
      refine le_trans (le_of_eq ?_) (le_add_left (add_le_add (mul_le_mul_right (ih (t + 1)) 2⁻¹) le_rfl))
      simp [Finset.mul_sum, pow_succ', mul_assoc, add_assoc, add_comm 1]

namespace Runs

variable {β : Type} {n T T' : ℕ} {t : Alg (steps F) α} {μ ν : PMF α}

theorem mono (h : Runs n t μ T) (e : μ = ν) (le : T ≤ T') : Runs n t ν T' := ⟨e ▸ h.1, h.2.trans (Nat.cast_le.2 le)⟩

theorem takes (h : Runs n t μ T) : Takes n t T := fun m => by
  have cost := expectation_le_wp (t := t) (L := law) (O := .fresh answer) (n := m) (h := []) (r := 0) (fun _ _ => rfl)
    (fun q => price n q) 1 0
  refine le_trans (le_of_eq (tsum_congr fun x => ?_)) (cost.trans (by simpa using h.2))
  cases e : x.out <;> simp [Run.cost, e]

theorem outcome [MeasurableSpace α] [MeasurableSingletonClass α] (h : Runs n t μ T) : outcome t = μ.toMeasure := by
  ext A hA
  simp only [Exact.outcome, h.1.distributed _, PMF.ofReal_real,
    MeasureTheory.Measure.sum_apply _ hA, MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.dirac_apply' _ hA,
    μ.toMeasure_apply_eq_toOuterMeasure_apply hA, PMF.toOuterMeasure_apply, smul_eq_mul]
  exact tsum_congr fun a => by by_cases ha : a ∈ A <;> simp [ha]

theorem ask {q : Step F} {μ} (h : law q = {μ}) : Runs n (.ask (S := steps F) q) μ (price n q) :=
  ⟨.ask h, (Laws.fn_le_const (x := 0) fun _ _ => le_rfl).trans (add_zero _).le⟩

theorem pure (a : α) : Runs (F := F) n (.pure a) (.pure a) T := ⟨.pure a, by simp⟩

theorem map (h : Runs n t μ T) (g : α → β) : Runs n (t.bind fun a => .pure (g a)) (μ.map g) T := ⟨h.1.map g, h.2⟩

theorem bind {k : α → Alg (steps F) β} {κ : α → PMF β} (h : Runs n t μ T) (h' : ∀ a, Runs n (k a) (κ a) T') :
    Runs n (t.bind k) (μ.bind κ) (T + T') :=
  ⟨h.1.bind fun a _ => (h' a).1, (wp_bind_le (Laws.good ..) h.2 fun a _ => (h' a).2).trans_eq (Nat.cast_add ..).symm⟩

theorem ite {p : Prop} [Decidable p] {t' : Alg (steps F) α} (h : Runs n t μ T) (h' : Runs n t' ν T) :
    Runs n (if p then t else t') (if p then μ else ν) T := by split_ifs <;> assumption

theorem det {k : α → Alg (steps F) β} {a} {κ : PMF β} (h : Runs n t (.pure a) T) (h' : Runs n (k a) κ T') :
    Runs n (t.bind k) κ (T + T') := by
  refine ⟨fun f => by rw [wp_bind, h.1, PMF.tsum_pure_mul, h'.1], (wp_le_cost_add (t := t)).trans ?_⟩
  rw [h.1, PMF.tsum_pure_mul, Nat.cast_add]
  exact add_le_add h.2 h'.2

theorem forEach {l : List β} {s : α} {k : β → α → Alg (steps F) α} {κ : β → α → PMF α}
    (h : ∀ x s, Runs n (k x s) (κ x s) T) :
    Runs n (forEach l s k) (l.foldlM (fun s x => κ x s) s) (1 + l.length * (1 + T)) :=
  ⟨.forEach fun x _ s => (h x s).1,
    (wp_forEach_le (Laws.good ..) (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial)
    fun _ x _ s _ _ => (h x s).2).trans_eq (by push_cast; rfl)⟩

theorem fold {l : List β} {s : α} {k : β → α → Alg (steps F) α} {g : α → β → α}
    (h : ∀ x s, Runs n (k x s) (.pure (g s x)) T) :
    Runs n (Alg.forEach l s k) (.pure (l.foldl g s)) (1 + l.length * (1 + T)) := by
  refine (forEach h).mono ?_ le_rfl
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => simp only [List.foldl_cons, PMF.foldlM_cons, PMF.pure_bind, ih]

theorem retry {t : Alg (steps F) (Option α)} {a : ℝ} {N : ℕ} (h : Runs n t (thinned ν a) T) (ha : a ≤ 1)
    (hN : 1 ≤ a * N) :
    Runs n (retry t) ν (N * (1 + T)) := by
  have a0 : 0 < a := by nlinarith [N.cast_nonneg (α := ℝ)]
  exact ⟨h.1.retry_thinned ⟨a0, ha⟩, (h.1.wp_retry_le ⟨a0.le, ha⟩ hN h.2).trans_eq (by simp)⟩

theorem count {k : ℕ → Alg (steps F) β} {κ : ℕ → PMF β} (h : ∀ t, Runs n (k t) (κ t) (T * (t + 1) ^ 2)) :
    Runs n (count.bind k) (PMF.leadingOnes.bind κ) (4 + 6 * T) := by
  refine ⟨dist_count.bind fun t _ => (h t).1, (wp_loop_le (V := ℝ≥0∞) (fun t => (4 + T * (t ^ 2 + 4 * t + 6) : ℕ))
    (fun t => ?_) 0).trans_eq (by simp [mul_comm])⟩
  rw [wp_bind, wp_ask, fn_half, ← mul_add]
  refine (add_le_add_right (add_le_add_right (mul_le_mul_right (add_le_add_right (h t).2 _) _) _) _).trans_eq ?_
  simp only [price, wp_pure, cond, Sum.elim_inl, ← Nat.cast_add]
  rw [show 4 + T * ((t + 1) ^ 2 + 4 * (t + 1) + 6) + T * (t + 1) ^ 2 = 2 * (2 + T * (t ^ 2 + 4 * t + 6)) by ring,
    Nat.cast_mul, ← mul_assoc, Nat.cast_two, ENNReal.inv_mul_cancel (by simp) (by simp)]
  push_cast
  ring

end Runs

/-! ## The one-dimensional case -/

section
open MeasureTheory ProbabilityTheory
open BLPRS (tail rest)

variable {r a : ℝ}

/-- The restriction of `D_r` to `[a, ∞)` has the density `ρ_r / Z₀`. -/
private theorem integral_cond (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ t, f t ∂cond (Common.realGaussian r) (.Ici a) = (∫ t in .Ici a, gaussianWeight r t * f t) / tail r a := by
  have restricted (g : ℝ → ℝ) :
      ∫ t in .Ici a, g t ∂Common.realGaussian r = (∫ t in .Ici a, gaussianWeight r t * g t) / r := by
    rw [realGaussian_eq_withDensity hr, restrict_withDensity measurableSet_Ici,
      integral_withDensity_ofReal (by fun_prop) fun t => (div_pos (gaussianWeight_pos r t) hr).le, ← integral_div]
    simp only [smul_eq_mul, div_mul_eq_mul_div]
  have mass : (Common.realGaussian r (.Ici a)).toReal = tail r a / r := by simpa [tail, Measure.real] using restricted 1
  rw [ProbabilityTheory.cond, integral_smul_measure, restricted, ENNReal.toReal_inv, mass, smul_eq_mul]
  field_simp

/-- The probability of putting out `a + k` is `1/Z₀ ∫_(a+k-1)^(a+k) ρ_r(t) ρ_r(a + k)/ρ_r(t) dt = ρ_r(a + k)/Z₀`. -/
private theorem real_beyond (hr : 0 < r) (ha : 0 ≤ a) (k : ℕ) :
    (beyond r a).real (some k) = if k = 0 then 0 else gaussianWeight r (a + k) / tail r a := by
  have pos : Common.realGaussian r (.Ici a) ≠ 0 := fun zero => by
    have total : (0 : ℝ) = tail r a / tail r a := by
      simpa [ProbabilityTheory.cond, zero, tail] using integral_cond (a := a) hr 1
    simp [(BLPRS.tail_pos hr a).ne'] at total
  have := cond_isProbabilityMeasure pos
  let next (t : ℝ) : ℕ := ⌊t - a⌋₊ + 1
  let odds (t : ℝ) : ℝ := BLPRS.ratio r t (a + next t)
  have next_meas : Measurable next := (measurable_sub_const a).nat_floor.add_const 1
  have odds_meas : Measurable odds := by
    simp only [odds, BLPRS.ratio, gaussianWeight]
    fun_prop
  have coin : PMF.Meas fun t => PMF.bernoulliReal (odds t) := fun b => by
    cases b <;> simp only [PMF.bernoulliReal, PMF.ofFintype_apply, Bool.cond_false, Bool.cond_true] <;> fun_prop
  have law : PMF.Meas fun t => (PMF.bernoulliReal (odds t)).map fun b => if b then some (next t) else none :=
    coin.bind fun b => .of_fibers (f := next) (fun _ => next_meas (.singleton _)) fun k =>
      .pure (if b then some k else none)
  have weight (t) (ht : t ∈ Set.Ici a) : gaussianWeight r t * ((PMF.bernoulliReal (odds t)).map fun b =>
      if b then some (next t) else none).prob {some k} =
        {t | next t = k}.indicator (fun _ => gaussianWeight r (a + k)) t := by
    have below : t ≤ a + next t := by
      simp only [next]
      push_cast
      linarith [Nat.lt_floor_add_one (t - a)]
    have mem : odds t ∈ Set.Icc 0 1 := ⟨(div_pos (gaussianWeight_pos ..) (gaussianWeight_pos ..)).le,
      (div_le_one (gaussianWeight_pos ..)).2 (BLPRS.gaussianWeight_anti (ha.trans ht) below)⟩
    rw [PMF.pr_map]
    by_cases hit : next t = k
    · rw [show _ ⁻¹' _ = {true} by ext b; cases b <;> simp [hit], PMF.pr_singleton, (PMF.real_bernoulliReal mem).1]
      simp [odds, BLPRS.ratio, hit, mul_div_cancel₀, (gaussianWeight_pos r t).ne']
    · rw [show _ ⁻¹' _ = ∅ by ext b; cases b <;> simp [hit]]
      simp [hit]
  rw [← PMF.pr_singleton, beyond, PMF.pr_avg _ law, integral_cond hr, setIntegral_congr_fun measurableSet_Ici weight,
    setIntegral_indicator (t := {t | next t = k}) (next_meas (.singleton k))]
  rcases k with _ | k
  · simp [next]
  have cell : Set.Ici a ∩ {t | next t = k + 1} = .Ico (a + k) (a + k + 1) := by
    ext t
    simp only [next, Set.mem_inter_iff, Set.mem_Ici, Set.mem_ofPred_eq, Nat.add_right_cancel_iff, Set.mem_Ico]
    refine ⟨fun ⟨ht, e⟩ => ?_, fun ⟨lo, hi⟩ => ?_⟩
    · obtain ⟨lo, hi⟩ := (Nat.floor_eq_iff (sub_nonneg.2 ht)).1 e
      constructor <;> linarith
    · have ht : a ≤ t := by linarith [k.cast_nonneg (α := ℝ)]
      exact ⟨ht, (Nat.floor_eq_iff (sub_nonneg.2 ht)).2 ⟨by linarith, by linarith⟩⟩
  simp [cell]

/-- An iteration has the law `trial`. -/
theorem runs_iteration {n : ℕ} (hq : 0 < q) (x : ℝ) :
    let c := ⌈x⌉ - x
    let tails := tail √q c + tail √q (1 - c)
    Runs (F := F) n
      (iteration q ⌈x⌉ c (1 - c) ![gaussianWeight √q c / (gaussianWeight √q c + (gaussianWeight √q (1 - c) + tails)),
      gaussianWeight √q (1 - c) / (gaussianWeight √q (1 - c) + tails), tail √q c / tails]) (Draw.trial √q x) 18 := by
  intro c tails
  have hr := sqrt_pos.2 hq
  have share {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : u / (u + v) ∈ Set.Icc 0 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have mirror : gaussianWeight √q (c - 1) = gaussianWeight √q (1 - c) := by rw [← neg_sub, gaussianWeight_neg]
  have toss (θ : ℝ) : Runs (F := F) n (ask (S := steps F) (.bern θ)) (PMF.bernoulliReal θ) 1 := .ask rfl
  have draw (a : ℝ) : Runs (F := F) n (ask (S := steps F) (.beyond q a)) (beyond √q a) 15 := .ask rfl
  refine ((toss _).bind fun _ => .ite (.pure _) <| (toss _).bind fun _ => .ite (.pure _) <| (toss _).bind fun _ =>
    .ite ((draw _).map _) ((draw _).map _)).mono (PMF.ext_real_some fun v => ?_) le_rfl
  rw [BLPRS.real_trial_eq_cases hr (μ := beyond √q) fun _ => real_beyond hr, mirror]
  have positive : 0 < gaussianWeight √q c ∧ 0 < gaussianWeight √q (1 - c) ∧ 0 < tail √q c ∧ 0 < tail √q (1 - c) :=
    ⟨gaussianWeight_pos .., gaussianWeight_pos .., BLPRS.tail_pos hr _, BLPRS.tail_pos hr _⟩
  obtain ⟨first, second, third, fourth⟩ := positive
  simp only [c] at first second third fourth mirror
  simp only [rest, mirror, PMF.real_bind, PMF.ex_bool, zero_le, ite_true, Bool.false_eq_true, ite_false, c,
    tails, Matrix.cons_val]
  rw [(PMF.real_bernoulliReal (share first (by positivity))).1,
    (PMF.real_bernoulliReal (share first (by positivity))).2, (PMF.real_bernoulliReal (share second (by positivity))).1,
    (PMF.real_bernoulliReal (share second (by positivity))).2,
    (PMF.real_bernoulliReal (share third fourth)).1, (PMF.real_bernoulliReal (share third fourth)).2]
  field

end

/-- Section 5.1 returns a sample from `D_(ℤ, r, x)`; here and below `q = r²`. -/
theorem runs_onLine {n : ℕ} (hq : 0 < q) (x : ℝ) : Runs (F := F) n (onLine q x) (integerGaussianAt √q x) 102 := by
  obtain ⟨a, ha, e⟩ := trial_eq_thin (sqrt_pos.2 hq) x
  have loop := ((runs_iteration (F := F) (n := n) hq x).mono e le_rfl).retry (N := 2) ha.2
    (by push_cast; linarith [ha.1])
  simp only [sub_eq_add_neg] at loop
  exact ((Runs.ask (q := .ceil x) rfl).det <| (Runs.ask (q := .add _ _) rfl).det <|
    (Runs.ask (q := .add _ _) rfl).det <| (Runs.ask (q := .rho q _) rfl).det <| (Runs.ask (q := .rho q _) rfl).det <|
    (Runs.ask (q := .tail q _) rfl).det <| (Runs.ask (q := .tail q _) rfl).det <|
    (Runs.ask (q := .add _ _) rfl).det <| (Runs.ask (q := .add _ _) rfl).det <| (Runs.ask (q := .add _ _) rfl).det <|
    (Runs.ask (q := .div _ _) rfl).det <| (Runs.ask (q := .div _ _) rfl).det <|
    (Runs.ask (q := .div _ _) rfl).det loop).mono rfl (by simp [price])

/-! ## The general case -/

variable {n k : ℕ} (b : Fin k → F) (s : ℝ) (c : F)

private theorem length_le (J : Finset (Fin k)) : J.toList.length ≤ k := by simpa using J.card_le_univ

/-- The vectors `b̃_i` and the numbers `‖b̃_i‖²`. -/
private noncomputable abbrev gsData (i : Fin k) : F × ℝ := (gramSchmidt ℝ b i, ‖gramSchmidt ℝ b i‖ ^ 2)

private theorem runs_gram : Runs n (gram b) (.pure (gsData b)) (1 + k * (2 + k * (2 + 4 * n) + 2 * n)) := by
  let next (g : Fin k → F × ℝ) (i : Fin k) := b i + ∑ j ∈ .Iio i, (-⟪(g j).1, b i⟫_ℝ / (g j).2) • (g j).1
  let G (g : Fin k → F × ℝ) (i : Fin k) := Function.update g i (next g i, ⟪next g i, next g i⟫_ℝ)
  refine (Runs.fold (g := G) (T := 1 + k * (2 + 4 * n) + 2 * n) fun i g => (Runs.det (a := next g i)
    ((Runs.fold (T := 2 * n + (1 + 2 * n)) fun j v => (Runs.ask (q := .inner (g j).1 (b i)) rfl).det <|
      (Runs.ask (q := .div _ (g j).2) rfl).det <| .ask (q := .axpy _ (g j).1 v) rfl).mono ?_ ?_)
    ((Runs.ask (q := .inner _ _) rfl).map _)).mono (by exact PMF.pure_map ..) le_rfl).mono (congrArg _ ?_) ?_
  · rw [List.foldl_add_eq_add_sum, Finset.sum_map_toList]
  · exact Nat.add_le_add_left (Nat.mul_le_mul (length_le (.Iio i)) (by omega)) 1
  · refine funext fun j => List.foldl_prefix_induction (f := G) (fun u g => ∀ j ∈ u, g j = gsData b j) nofun
      (fun u i v g e ih j hj => ?_) (List.append_nil _).symm j (List.mem_finRange j)
    have earlier l : l ∈ u ↔ l < i := (e ▸ List.pairwise_lt_finRange k).mem_before (e ▸ List.mem_finRange l)
    rcases List.mem_append.1 hj with hj | hj
    · exact (Function.update_of_ne ((earlier j).1 hj).ne ..).trans (ih j hj)
    obtain rfl := List.mem_singleton.1 hj
    have vector : next g j = gramSchmidt ℝ b j := by
      simp only [next]
      rw [Finset.sum_congr rfl
        (g := fun l => -((⟪gramSchmidt ℝ b l, b j⟫_ℝ / ‖gramSchmidt ℝ b l‖ ^ 2) • gramSchmidt ℝ b l))
          fun l hl => ?_, Finset.sum_neg_distrib, add_neg_eq_iff_eq_add]
      · exact gramSchmidt_def'' ℝ b j
      · rw [ih l ((earlier l).2 (Finset.mem_Iio.1 hl)), neg_div, neg_smul]
    exact (Function.update_self ..).trans (by rw [vector, real_inner_self_eq_norm_sq])
  · rw [List.length_finRange]
    exact le_of_eq (by ring)

private theorem runs_widths : Runs n (widths (gsData b) s) (.pure (sqOf b s)) (2 + k * 2) := by
  refine ((Runs.ask (q := .mul s s) rfl).det (Runs.fold (T := 1) fun i q =>
    ((Runs.ask (q := .div _ _) rfl).map _).mono (PMF.pure_map ..) le_rfl)).mono (congrArg _ (funext fun i => ?_))
      (by simp only [price, List.length_finRange]; omega)
  refine List.foldl_prefix_induction (fun u (q : Fin k → ℝ) => ∀ j ∈ u, q j = sqOf b s j) nofun
    (fun u i v q _ ih j hj => ?_) (List.append_nil _).symm i (List.mem_finRange i)
  rcases eq_or_ne j i with rfl | ne
  · rw [Function.update_self, sqOf, pow_two s]
  · exact (Function.update_of_ne ne ..).trans (ih j (by simpa [ne] using hj))

/-- The state of SampleD after the draws with indices in `u`. -/
private noncomputable def state (u : List (Fin k)) (z : Fin k → ℤ) : F × (Fin k → ℝ) :=
  (c + ∑ j with j ∈ u, (z j : ℝ) • b j, fun j => if j ∈ u then ctrOf b c z j else 0)

private theorem state_concat {u : List (Fin k)} {i} (later : ∀ j, j ∈ u ↔ i < j) (z) (x : ℤ) :
    state b c (u ++ [i]) (Function.update z i x) =
      ((state b c u z).1 + (x : ℝ) • b i, Function.update (state b c u z).2 i (ctrOf b c z i)) := by
  have center j (le : i ≤ j) : ctrOf b c (Function.update z i x) j = ctrOf b c z j := by
    rw [ctrOf, ctrOf, Finset.sum_congr rfl fun l hl => ?_]
    rw [Function.update_of_ne (le.trans_lt (Finset.mem_Ioi.1 hl)).ne']
  have indices : Finset.univ.filter (· ∈ u ++ [i]) = insert i (Finset.univ.filter (· ∈ u)) := by
    ext
    simp [or_comm]
  refine Prod.ext ?_ (funext fun j => ?_)
  · simp only [state]
    rw [indices, Finset.sum_insert (by simp [later]), Function.update_self, add_assoc, add_comm (∑ _ ∈ _, _),
      Finset.sum_congr rfl fun l hl => ?_]
    rw [Function.update_of_ne ((later l).1 (Finset.mem_filter.1 hl).2).ne']
  · rcases eq_or_ne j i with rfl | ne
    · simp [state, center]
    · simp +contextual [state, ne, later, center, le_of_lt]

/-- SampleD returns the point `c + ∑ z_j b_j` and the centers, for `z` with the law of Klein's pass. -/
private theorem runs_sampleD (pos : ∀ i, 0 < sqOf b s i) :
    Runs n (sampleD b (gsData b) c (sqOf b s))
      ((Klein.law (fun i => √(sqOf b s i)) (ctrOf b c)).map fun z => (c + ∑ j, (z j : ℝ) • b j, ctrOf b c z))
      (1 + k * (104 + 4 * n)) := by
  let K i z := integerGaussianAt √(sqOf b s i) (ctrOf b c z i)
  refine (Runs.forEach (T := 2 * n + (1 + (102 + 2 * n))) fun i p => (Runs.ask (q := .inner _ _) rfl).det <|
    (Runs.ask (q := .div _ _) rfl).det <| (runs_onLine (pos i) _).bind fun z =>
      (Runs.ask (q := .axpy z _ _) rfl).map _).mono ?_ (by simp; ring_nf; rfl)
  refine Eq.trans (congrArg (List.foldlM _ · _) (show _ = state b c [] 0 by simp [state, Pi.zero_def]))
    ((PMF.map_foldlM_prefix (f := fun z i => (K i z).map (Function.update z i)) (state b c) fun u i v z e =>
      ?_).symm.trans ?_)
  · have later j : j ∈ u ↔ i < j :=
      List.Pairwise.mem_before (r := (· > ·)) (e ▸ List.pairwise_reverse.2 (List.pairwise_lt_finRange k)) (e ▸ by simp)
    have center : -⟪gramSchmidt ℝ b i, (state b c u z).1⟫_ℝ / ‖gramSchmidt ℝ b i‖ ^ 2 = ctrOf b c z i := by
      simp [state, ctrOf, later, Finset.filter_lt_eq_Ioi]
    symm
    same_draws [center, answer, state_concat b c later]
  · exact congrArg (PMF.map · _) (funext fun z => by simp [state])

/-- The result of `cut`. -/
private noncomputable def cutOf (q x : ℝ) (h : ℕ) : ℝ := if q < 1 then massCut q x h else √q * thetaCut q x h

private theorem runs_cut (hq : 0 < q) (x : ℝ) (h : ℕ) :
    Runs (F := F) n (cut q x h) (.pure (cutOf q x h)) (30 * h + 20) := by
  have add (u v : ℝ) : Runs (F := F) n (ask (S := steps F) (.add u v)) (.pure (u + v)) 1 := .ask rfl
  have mul (u v : ℝ) : Runs (F := F) n (ask (S := steps F) (.mul u v)) (.pure (u * v)) 1 := .ask rfl
  have less (u v : ℝ) : Runs (F := F) n (ask (S := steps F) (.less u v)) (.pure (decide (u < v))) 1 := .ask rfl
  have weight (t : ℝ) : Runs (F := F) n (ask (S := steps F) (.rho q t)) (.pure (gaussianWeight √q t)) 4 := .ask rfl
  have wave (j : ℝ) : Runs (F := F) n (ask (S := steps F) (.wave q x j))
      (.pure (exp (-π * (q * j ^ 2)) * cos (2 * π * (j * x)))) 8 := .ask rfl
  refine ((less q 1).det (T' := 30 * h + 19) ?_).mono rfl (by omega)
  unfold cutOf
  by_cases narrow : q < 1 <;> simp only [narrow, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
  · have term (z : ℤ) (σ : ℝ) : Runs (F := F) n ((ask (S := steps F) (.add z (-x))).bind fun t : ℝ =>
        (ask (S := steps F) (.rho q t)).bind fun y : ℝ => ask (S := steps F) (.add σ y))
        (.pure (σ + gaussianWeight √q (z + -x))) 6 :=
      (add z (-x)).det (T' := 4 + 1) ((weight _).det (k := fun y : ℝ => ask (S := steps F) (.add σ y)) (add σ _))
    refine ((Runs.ask (q := .floor x) rfl).det (.fold term)).mono (congrArg _ ?_) ?_
    · simp [List.foldl_add_eq_add_sum, massCut, gaussianWeight, sq_sqrt hq.le, sub_eq_add_neg]
    · simp only [price, Finset.length_toList, Int.card_Icc]
      omega
  · have term (j : ℕ) (σ : ℝ) : Runs (F := F) n (if decide ((h : ℝ) ^ 2 < q * (j + 1) ^ 2) then .pure σ else
        (ask (S := steps F) (.wave q x (j + 1))).bind fun y : ℝ => ask (S := steps F) (.add σ y))
        (.pure (σ + if q * (j + 1) ^ 2 ≤ h ^ 2 then intThetaTerm q x j else 0)) 9 := by
      by_cases small : (h : ℝ) ^ 2 < q * (j + 1) ^ 2
      · simpa [small, small.not_ge] using Runs.pure σ
      · simp only [small, not_lt.1 small, decide_false, Bool.false_eq_true, ite_true, ite_false]
        exact (wave (j + 1)).det (k := fun y : ℝ => ask (S := steps F) (.add σ y)) (add σ _)
    refine ((Runs.fold fun (j : ℕ) σ => (mul ..).det <| (less ..).det (term j σ)).det <| (mul ..).det <|
      (add ..).det <| (Runs.ask (q := .sqrt q) rfl).det (mul ..)).mono (congrArg _ ?_) ?_
    · simp [List.foldl_add_eq_add_sum, thetaCut, List.sum_map_range]
    · simp only [price, List.length_range]
      omega

private theorem runs_ratio {q : Fin k → ℝ} (pos : ∀ i, 0 < q i) (m : Fin k → ℝ) (h) :
    Runs (F := F) n (ratio q m h) (.pure (∏ i, cutOf (q i) (m i) h / cutOf (q i) 0 h)) (1 + k * (43 + 60 * h)) := by
  refine (Runs.fold (T := 30 * h + 20 + (30 * h + 20 + (1 + 1))) fun i θ =>
    (runs_cut (pos i) ..).det <| (runs_cut (pos i) ..).det <|
      (Runs.ask (q := .div _ _) rfl).det <| .ask (q := .mul θ _) rfl).mono ?_ ?_
  · rw [Fin.prod_univ_def, List.prod_eq_foldl, List.foldl_map]
  · rw [List.length_finRange]
    exact le_of_eq (by ring)

/-- A factor of (5.1): by the sum itself for `r < 1`, by Poisson summation for `r ≥ 1`. -/
private theorem abs_cutOf_sub_le (q0 : 0 < q) (x : ℝ) (h : ℕ) :
    |cutOf q x h / cutOf q 0 h - intMass √q x / intMass √q 0| ≤ 8 * exp (-π * (h ^ 2 / 2)) := by
  have pos := sqrt_pos.2 q0
  unfold cutOf
  split_ifs with narrow
  · exact abs_massRatio_sub_le q0 narrow x h
  have nonneg : 0 ≤ intTheta q x :=
    (mul_nonneg_iff_of_pos_left pos).1 ((intMass_pos pos x).le.trans_eq (intMass_eq_intTheta q0 x))
  rw [intMass_eq_intTheta q0, intMass_eq_intTheta q0, mul_div_mul_left _ _ pos.ne', mul_div_mul_left _ _ pos.ne']
  exact abs_ratio_sub_le (by linarith) nonneg h

/-- The probability (5.1) without the small terms. -/
private theorem abs_prod_sub_keep_le {q : Fin k → ℝ} {c : (Fin k → ℤ) → Fin k → ℝ} (q0 : ∀ i, 0 < q i) (z) {h : ℕ}
    (small : k * (8 * exp (-π * (h ^ 2 / 2))) ≤ 1) :
    |∏ i, cutOf (q i) (c z i) h / cutOf (q i) 0 h - keep (fun i => √(q i)) c z| ≤
      3 * (k * (8 * exp (-π * (h ^ 2 / 2)))) := by
  have near i := abs_cutOf_sub_le (q0 i) (c z i) h
  have δ_nonneg : 0 ≤ 8 * exp (-π * (h ^ 2 / 2)) := by positivity
  generalize 8 * exp (-π * (h ^ 2 / 2)) = δ at *
  have full_le i : |intMass √(q i) (c z i) / intMass √(q i) 0| ≤ 1 := by
    have pos := sqrt_pos.2 (q0 i)
    rw [abs_of_pos (div_pos (intMass_pos pos _) (intMass_pos pos _))]
    exact (div_le_one (intMass_pos pos _)).2 (intMass_le_zero pos _)
  have cut_le i : |cutOf (q i) (c z i) h / cutOf (q i) 0 h| ≤ 1 + δ := by
    linarith [(abs_sub_abs_le_abs_sub ..).trans (near i), full_le i]
  have power : (1 + δ) ^ k ≤ 3 := (one_add_pow_le_exp (by linarith) k).trans (by logs)
  refine (Finset.norm_prod_sub_prod_le (R := ℝ) (le_add_of_nonneg_right δ_nonneg) (fun i _ => by exact cut_le i)
    fun i _ => (full_le i).trans (le_add_of_nonneg_right δ_nonneg)).trans ?_
  rw [Finset.card_fin]
  gcongr
  simpa using Finset.sum_le_card_nsmul .univ _ _ fun i _ => near i

variable {b s c}

/-- The sums are cut at `k + 3 + t` for the approximation number `t`. -/
private theorem cut_le (k t : ℕ) : k * (8 * exp (-π * ((k + 3 + t : ℕ) ^ 2 / 2))) ≤ 2⁻¹ ^ t / 80 := by
  logs [3 * (k + 3 + t) ≤ (k + 3 + t : ℝ) ^ 2]

private theorem foldl_lows (a : ℕ → ℝ) (t : ℕ) :
    (List.finRange (t + 1)).foldl (fun l (j : Fin (t + 1)) => (l.2, raise j l.2 (a j))) (0, 0) =
      (lows a t, lows a (t + 1)) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.finRange_succ_last (n := t + 1), List.foldl_map, ih, lows]

theorem runs_coin {q : Fin k → ℝ} (pos : ∀ i, 0 < q i) (m : Fin k → ℝ) :
    Runs (F := F) n (coin q m) (PMF.bernoulliReal (keep (fun i => √(q i)) (fun _ => m) 0))
    (4 + 6 * (200 * (k + 1) ^ 2)) := by
  let a t := ∏ i, cutOf (q i) (m i) (k + 3 + t) / cutOf (q i) 0 (k + 3 + t)
  let cost t := 1 + k * (43 + 60 * (k + 3 + t)) + (t + 6)
  have level t : Runs (F := F) n (bounds q m t) (.pure (lows a t, lows a (t + 1))) (1 + (t + 1) * (1 + cost t)) := by
    refine (Runs.fold (T := cost t) fun (j : Fin (t + 1)) (l : ℝ × ℝ) => ((runs_ratio pos m _).det
      ((Runs.ask (q := .raise j l.2 _) rfl).map _)).mono (PMF.pure_map ..) ?_).mono (congrArg _ (foldl_lows a t))
        (by simp)
    have := j.2
    simp only [price, cost]
    gcongr <;> omega
  refine (Runs.count fun t => ((level t).det <| (Runs.ask (q := .gain t _ _) rfl).det <|
    .ask (q := .bern _) rfl).mono rfl ?_).mono
      (leadingOnes_bind_bernoulliReal (keep_mem (fun i => sqrt_pos.2 (pos i)) 0) fun t => ?_) le_rfl
  · simp only [price, cost]
    ring_nf
    omega
  · have small := cut_le k t
    have le_one : (2⁻¹ : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine (abs_prod_sub_keep_le (c := fun _ => m) pos 0 (by linarith)).trans ?_
    rw [pow_add]
    linarith [pow_pos (show (0 : ℝ) < 2⁻¹ by norm_num) t]

/-- A round of the outer loop is the last one with a probability `a ≥ e⁻²`, and then has the right law. -/
theorem runs_round [FiniteDimensional ℝ F] {X : Submodule ℤ F} (hb : IsBasis b X) (hc : c ∈ linearSpan X)
    (s0 : 0 < s) (hs : maxGramSchmidtNorm b * √(log (2 * k + 4) / π) ≤ s) : ∃ a ∈ Set.Icc (exp (-2)) 1,
    Runs n (round b (fun i => (gramSchmidt ℝ b i, ‖gramSchmidt ℝ b i‖ ^ 2)) c (sqOf b s))
    (thinned (QL.cosetLaw X s c) a)
      (1 + k * (104 + 4 * n) + (4 + 6 * (200 * (k + 1) ^ 2))) := by
  have split := splits_gs hb.indep (hb.linearSpan_eq ▸ hc) s0
  have pos i := sqrt_pos.1 (split.pos i)
  obtain ⟨a, ha, key⟩ := split.exists_accept (log_le_sqOf hb.indep s0 hs)
  have accepted := attempt_eq_thinned ⟨(exp_pos _).le.trans ha.1, ha.2⟩ (keep_mem split.pos) key
  refine ⟨a, ha, ((runs_sampleD (n := n) b s c pos).bind fun p => (runs_coin pos p.2).map
    fun x => if x then some p.1 else none).mono ?_ le_rfl⟩
  rw [← hb.spannedLattice_eq, spannedLattice, ← map_gaussianLaw hb.indep s0 c, ← map_thinned, ← accepted, attempt,
    PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun z => ?_)
  rw [PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun x => by cases x <;> rfl)

/-- The law and the cost, for a basis of any lattice. -/
theorem sample_spec [FiniteDimensional ℝ F] {X : Submodule ℤ F} (hb : IsBasis b X) (hc : c ∈ linearSpan X)
    (s0 : 0 < s) (hs : maxGramSchmidtNorm b * √(log (2 * k + 4) / π) ≤ s) :
    Runs n (sample b s c) (QL.cosetLaw X s c) (20000 * (k + 1) ^ 2 * (n + 1)) := by
  obtain ⟨a, ha, round⟩ := runs_round (n := n) hb hc s0 hs
  have loop := round.retry (N := 8) ha.2 (by push_cast; linarith [ha.1, le_exp_neg_two])
  refine ((runs_gram b).det ((runs_widths b s).det loop)).mono rfl ?_
  ring_nf
  omega

/-- PAPER. P02 Fact 2.3 (e); P03 Fact 1.5 (d); [BLPRS13] Lemma 2.3. Nothing is assumed. Given a basis `b` of a lattice
`L` of rank `k`, a point `c` of its span and `s ≥ ‖b~‖ √(ln(2 k + 4)/π)`, the algorithm returns a sample from
`D_(L + c, s)`. The bound is for the expected number of its draws, operations with real numbers and rounds, for vectors
with `n` coordinates. -/
theorem distributed_sample (k n : ℕ) (b : Fin k → EuclideanSpace ℝ (Fin n)) (s : ℝ) (c : EuclideanSpace ℝ (Fin n))
    (hb : LinearIndependent ℝ b) (hc : c ∈ Submodule.span ℝ (Set.range b)) (s0 : 0 < s)
    (hs : ∀ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ * √(log (2 * k + 4) / π) ≤ s) :
    (sample b s c).Distributed (.fresh answer) (cosetLaw (.span ℤ (Set.range b)) s c) ∧
    Takes n (sample b s c) (20000 * (k + 1) ^ 2 * (n + 1)) := by
  have pos : 0 < √(log (2 * k + 4) / π) := sqrt_pos.2 (div_pos (log_pos (by linarith [k.cast_nonneg (α := ℝ)])) pi_pos)
  have basis : IsBasis b (.span ℤ (Set.range b)) := ⟨hb, rfl⟩
  have wide : maxGramSchmidtNorm b ≤ s / √(log (2 * k + 4) / π) :=
    maxGramSchmidtNorm_le (by positivity) fun i => (le_div_iff₀ pos).2 (hs i)
  have runs := sample_spec (n := n) basis (basis.linearSpan_eq ▸ hc) s0 ((le_div_iff₀ pos).1 wide)
  exact ⟨runs.1.distributed, runs.takes⟩

end QL.BLPRS.Exact

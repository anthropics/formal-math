/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Loops.Reject
import QL.Gauss.Int.Law
public import QL.Algo.Draw.Gaussian.Cdf
import QL.Algo.Draw.Gaussian.Cont
public import QL.Algo.Draw.Klein.Centers
import QL.Algo.Draw.Klein.Rules
import QL.Data.Real.Rounding
import QL.Num.Logs.Basic
import QL.Gauss.Int.Mass
import QL.Data.Sets.Build
public import QL.Prob.Laws.Tails

/-! # The tail integrals and masses that the sampler of [BLPRS13, Section 5.1] approximates; the law of an iteration -/

public section

namespace QL.BLPRS

open Alg Draw Real Set Filter Topology

/-! ## The integrals -/

section
variable {r a u w : ℝ}

theorem gaussianWeight_eq (r t : ℝ) : gaussianWeight r t = exp (-π * (t * r⁻¹) ^ 2) := by
  rw [gaussianWeight, norm_eq_abs, sq_abs, mul_pow, inv_pow, div_eq_mul_inv]

theorem gaussianWeight_anti (hu : 0 ≤ u) (h : u ≤ w) : gaussianWeight r w ≤ gaussianWeight r u := by
  simp only [gaussianWeight, norm_eq_abs, sq_abs, neg_mul]
  gcongr

/-- The integral in terms of the error function. -/
theorem tail_eq (hr : 0 < r) (a : ℝ) : tail r a = r * cdf (-(a * r⁻¹)) := by
  have left := integral_Iic_gauss pi_pos (-(a * r⁻¹))
  have reflect := integral_comp_neg_Iic (-(a * r⁻¹)) fun u => exp (-π * u ^ 2)
  simp only [neg_sq, neg_neg, div_self pi_ne_zero, sqrt_one, one_div] at left reflect
  simp only [tail, gaussianWeight_eq]
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
    MeasureTheory.integral_comp_mul_right_Ioi (fun u => exp (-π * u ^ 2)) a (inv_pos.2 hr), cdf_eq, ← left, reflect,
    inv_inv, smul_eq_mul]

@[sign] theorem tail_pos (hr : 0 < r) (a : ℝ) : 0 < tail r a := by
  rw [tail_eq hr, cdf_neg]
  exact mul_pos hr (sub_pos.2 (cdf_lt_one _))

theorem gaussPrimitive_sub_mem (hu : 0 ≤ u) (h : u ≤ w) :
    gaussPrimitive π w - gaussPrimitive π u ∈ Icc ((w - u) * exp (-π * w ^ 2)) ((w - u) * exp (-π * u ^ 2)) := by
  have int : IntervalIntegrable (fun t => exp (-π * t ^ 2)) MeasureTheory.volume u w :=
    Continuous.intervalIntegrable (by fun_prop) u w
  have anti {x y : ℝ} (hx : 0 ≤ x) (le : x ≤ y) : exp (-π * y ^ 2) ≤ exp (-π * x ^ 2) := by
    simp only [neg_mul]
    gcongr
  simp only [gaussPrimitive_sub, ← smul_eq_mul (w - u), ← intervalIntegral.integral_const]
  exact ⟨intervalIntegral.integral_mono_on h intervalIntegrable_const int fun t ht => anti (hu.trans ht.1) ht.2,
    intervalIntegral.integral_mono_on h int intervalIntegrable_const fun t ht => anti hu ht.1⟩

theorem tail_sub_mem (hr : 0 < r) (hu : 0 ≤ u) (h : u ≤ w) :
    tail r u - tail r w ∈ Icc ((w - u) * gaussianWeight r w) ((w - u) * gaussianWeight r u) := by
  obtain ⟨lower, upper⟩ := gaussPrimitive_sub_mem (u := u * r⁻¹) (w := w * r⁻¹) (by positivity) (by gcongr)
  have scale (y : ℝ) : (w - u) * y = r * ((w * r⁻¹ - u * r⁻¹) * y) := by field_simp
  rw [tail_eq hr, tail_eq hr, cdf_eq, cdf_eq, gaussPrimitive_neg, gaussPrimitive_neg, gaussianWeight_eq,
    gaussianWeight_eq, scale, scale, ← mul_sub]
  constructor <;> gcongr <;> linarith

theorem le_cdf (h : a ≤ 3 / 2) : 2⁻¹ ^ 22 ≤ cdf (-a) := by
  have strip := (gaussPrimitive_sub_mem (u := 3 / 2) (w := 2) (by norm_num) (by norm_num)).1
  have small : 2⁻¹ ^ 21 ≤ exp (-π * 2 ^ 2) := by interval
  have mono := strictMono_cdf.monotone (neg_le_neg h)
  have nonneg := cdf_nonneg (-2)
  rw [cdf_eq, gaussPrimitive_neg] at mono nonneg
  linarith

theorem le_tail (hr : 0.7 ≤ r) (h : a ≤ 1) : r * 2⁻¹ ^ 22 ≤ tail r a := by
  have pos : 0 < r := by linarith
  rw [tail_eq pos]
  gcongr
  exact le_cdf (by logs)

/-- A sample from the restriction to `[a, ∞)` is rarely larger than `a + (L + 22) r`. -/
theorem tail_div_le (hr : 0.7 ≤ r) (ha : a ∈ Icc 0 1) {L : ℕ} (h : a + (L + 22) * r ≤ w) :
    tail r w / tail r a ≤ 2⁻¹ ^ L := by
  have pos : 0 < r := by linarith
  have far : (L + 22 : ℝ) ≤ w * r⁻¹ := by logs [ha.1]
  have small : tail r w ≤ r * 2⁻¹ ^ (L + 22) := by
    rw [tail_eq pos, cdf_neg]
    gcongr
    exact (one_sub_cdf_le (by num)).trans (by logs)
  logs [le_tail hr ha.2, tail_pos pos w]

/-- The tails at the points `a + i / 2^p` of a grid. -/
theorem decays_tail (hr : 0 < r) (a : ℝ) (p : ℕ) : Decays fun i => tail r (a + i / 2 ^ p) where
  anti i j h := by
    simp only [tail_eq hr]
    gcongr
    exact strictMono_cdf.monotone (by gcongr)
  pos := tail_pos hr _
  lim := by
    have atBot : Tendsto cdf atBot (𝓝 0) :=
      (ProbabilityTheory.tendsto_cdf_atBot (gaussianMeasure ℝ 1)).congr fun _ => ProbabilityTheory.cdf_eq_real ..
    have grid : Tendsto (fun i : ℕ => -((a + i / 2 ^ p) * r⁻¹)) atTop Filter.atBot := tendsto_neg_atTop_atBot.comp
      ((tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity))).atTop_mul_const
        (inv_pos.2 hr))
    simpa only [tail_eq hr, mul_zero] using! (atBot.comp grid).const_mul r

theorem decays_rest (hr : 0 < r) (c : ℝ) : Decays (rest r c) := by
  have parts : 0 < gaussianWeight r c ∧ 0 < gaussianWeight r (c - 1) ∧ 0 < tail r c ∧ 0 < tail r (1 - c) :=
    ⟨exp_pos _, exp_pos _, tail_pos hr _, tail_pos hr _⟩
  refine ⟨antitone_nat_of_succ_le fun i => ?_, ?_, tendsto_atTop_of_eventually_const (i₀ := 4) fun i hi => ?_⟩
  all_goals grind

/-- The sum over the points `a + k` of a half-line lies between the integral and the integral plus the first term. -/
private theorem tsum_mem (hr : 0 < r) (ha : 0 ≤ a) (sum : Summable fun k : ℕ => gaussianWeight r (a + k)) :
    gaussianWeight r a + tail r a ≤ 2 * ∑' k : ℕ, gaussianWeight r (a + k) ∧
      ∑' k : ℕ, gaussianWeight r (a + k) ≤ gaussianWeight r a + tail r a := by
  have steps : HasSum (fun k : ℕ => tail r (a + k) - tail r (a + (k + 1 : ℕ))) (tail r a) := by
    simpa using (decays_tail hr a 0).hasSum
  have strip (k : ℕ) := tail_sub_mem (u := a + k) (w := a + (k + 1 : ℕ)) hr (by positivity) (by simp)
  simp only [Nat.cast_add_one, add_sub_add_left_eq_sub, add_sub_cancel_left, one_mul] at strip steps
  have first := sum.le_tsum 0 fun _ _ => (exp_pos _).le
  have lower := hasSum_le (fun k => (strip k).2) steps sum.hasSum
  have upper := hasSum_le (fun k => by simpa using (strip k).1) ((summable_nat_add_iff 1).2 sum).hasSum steps
  rw [sum.tsum_eq_zero_add] at first lower ⊢
  simp only [Nat.cast_zero, add_zero] at first lower ⊢
  exact ⟨by linarith, by linarith⟩

/-- `ρ_r(ℤ + c) ≤ Z ≤ 2 ρ_r(ℤ + c)` for `c = ⌈x⌉ - x`. -/
private theorem intMass_div_mem (hr : 0 < r) (x : ℝ) : intMass r x / rest r (⌈x⌉ - x) 0 ∈ Icc 2⁻¹ 1 := by
  have points (c : ℝ) : Summable fun k : ℕ => gaussianWeight r (c + k) :=
    ((gaussSummable_int hr (-c)).comp_injective Nat.cast_injective).congr fun k => by
      simp [gaussianWeight, add_comm]
  have right := tsum_mem hr (sub_nonneg.2 (Int.le_ceil x)) (points _)
  have left := tsum_mem (a := 1 - (⌈x⌉ - x)) hr (by linarith [Int.ceil_lt_add_one x]) (points _)
  have split : intMass r x =
      ∑' k : ℕ, gaussianWeight r (⌈x⌉ - x + k) + ∑' k : ℕ, gaussianWeight r (1 - (⌈x⌉ - x) + k) := by
    rw [← sub_add_cancel x ⌈x⌉, intMass_add_int, intMass_eq_add hr, sub_add_cancel]
    simp only [gaussianWeight, norm_eq_abs, sq_abs]
    congr! 6 <;> ring
  have total : rest r (⌈x⌉ - x) 0 = gaussianWeight r (⌈x⌉ - x) + tail r (⌈x⌉ - x) +
      (gaussianWeight r (1 - (⌈x⌉ - x)) + tail r (1 - (⌈x⌉ - x))) := by
    simp only [rest, zero_le, ite_true, ← neg_sub 1 (⌈x⌉ - x), gaussianWeight_neg]
    ring
  have pos := (decays_rest hr (⌈x⌉ - x)).pos
  exact ⟨(le_div_iff₀ pos).2 (by linarith), (div_le_one pos).2 (by linarith)⟩

end

/-! ## The law of an iteration -/

/-- The outcome of one iteration for `D_(ℤ, r, x)`: the integer `v` has the probability `ρ_r(v - x) / Z`. -/
@[expose] noncomputable def _root_.QL.Draw.trial (r x : ℝ) : PMF (Option ℤ) :=
  thinned (integerGaussianAt r x) (intMass r x / rest r (⌈x⌉ - x) 0)

theorem real_trial {r : ℝ} (hr : 0 < r) (x : ℝ) (v : ℤ) :
    (Draw.trial r x).real (some v) = gaussianWeight r (v - x) / rest r (⌈x⌉ - x) 0 := by
  have mem := intMass_div_mem hr x
  rw [Draw.trial, real_thinned ⟨le_trans (by norm_num) mem.1, mem.2⟩, integerGaussianAt_real hr, gaussianWeight,
    norm_eq_abs, sq_abs]
  field_simp [(intMass_pos hr x).ne']

/-- An iteration puts out a sample from `D_(ℤ, r, x)` with probability at least `1/2`. -/
theorem _root_.QL.Draw.trial_eq_thin {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∃ a ∈ Icc (2⁻¹ : ℝ) 1, Draw.trial r x = thinned (integerGaussianAt r x) a := ⟨_, intMass_div_mem hr x, rfl⟩

/-! ## Approximations -/

noncomputable instance hasApp_gaussianWeight (sq : ℚ) (y : ℝ) [HasApp y] : HasApp (gaussianWeight √sq y) :=
  .ofImp (x := exp (-π * (y ^ 2 / sq))) (0 ≤ sq) fun h => by
    rw [gaussianWeight, norm_eq_abs, sq_abs, sq_sqrt (mod_cast h)]

noncomputable instance hasApp_tail (sq : ℚ) (a : ℝ) [HasApp a] : HasApp (tail √sq a) :=
  haveI := cdfApp (-(a * (√sq)⁻¹))
  .ofImp (x := √sq * cdf (-(a * (√sq)⁻¹))) (0 < sq) fun h => (tail_eq (sqrt_pos.2 (mod_cast h)) a).symm

noncomputable instance hasApp_ratio (sq t y : ℚ) : HasApp (ratio √sq t y) :=
  .ofImp (x := exp (-π * ((y ^ 2 - t ^ 2) / sq : ℚ))) (0 ≤ sq) fun h => by
    simp only [ratio, gaussianWeight, norm_eq_abs, sq_abs, sq_sqrt (Rat.cast_nonneg.2 h), ← exp_sub]
    push_cast
    ring_nf

theorem two_mul_exp_le {j : ℕ} (hj : 1 ≤ j) {y : ℝ} (h : (j : ℝ) ^ 2 ≤ y) : 2 * exp (-π * y) ≤ 2⁻¹ ^ j := by
  logs

/-- `ρ_s(ℤ - c)` for `s ≤ 1`, from `w = 1 / s²`: the sum itself, from the integers next to `c` on. -/
@[expose, implicit_reducible] noncomputable def massNear {s : ℝ} (w : ℝ) [HasApp w] (c : ℚ)
    (h : s ∈ Ioc 0 1 ∧ (s ^ 2)⁻¹ = w) : HasApp (intMass s c) :=
  .series (fun j => exp (-π * (((⌊c⌋ + (j + 1) - c) ^ 2 : ℚ) * w)) + exp (-π * (((⌊c⌋ - j - c) ^ 2 : ℚ) * w))) 1
    (by
      have all := ((Equiv.subLeft ⌊c⌋).hasSum_iff.2 (gaussSummable_int h.1.1 c).hasSum).nat_add_neg_add_one
      refine all.congr_fun fun j => ?_
      simp only [Function.comp, Equiv.subLeft_apply, ← h.2]
      push_cast
      ring_nf)
    fun j hj => by
      have one_le : 1 ≤ w := h.2 ▸ (one_le_inv₀ (pow_pos h.1.1 2)).2 (pow_le_one₀ h.1.1.le h.1.2)
      have term {y : ℚ} (hy : j ≤ |y|) : 2 * exp (-π * ((y ^ 2 : ℚ) * w)) ≤ 2⁻¹ ^ j := by
        refine two_mul_exp_le hj (le_trans ?_ (le_mul_of_one_le_right (by positivity) one_le))
        exact_mod_cast (pow_le_pow_left₀ j.cast_nonneg hy 2).trans_eq (sq_abs y)
      have right := term (y := ⌊c⌋ + (j + 1) - c) (le_abs.2 (.inl (by linarith [Int.lt_floor_add_one c])))
      have left := term (y := ⌊c⌋ - j - c) (le_abs.2 (.inr (by linarith [Int.floor_le c])))
      rw [abs_of_pos (by positivity)]
      linarith

/-- The series in the Poisson summation formula. -/
@[expose, implicit_reducible] noncomputable def dualSum (q c : ℚ) (h : 1 ≤ q) : HasApp (∑' j, intThetaTerm q c j) :=
  .series (fun j => exp (-π * (q * (j + 1) ^ 2 : ℚ)) * cos (2 * π * ((j + 1) * c : ℚ))) 1
    ((summable_intThetaTerm (mod_cast one_pos.trans_le h) c).hasSum.congr_fun fun j =>
      by simp [intThetaTerm]) fun j hj => by
      have square : (j : ℚ) ^ 2 ≤ q * (j + 1) ^ 2 := by nlinarith [j.cast_nonneg (α := ℚ)]
      have far := two_mul_exp_le hj (y := (q * (j + 1) ^ 2 : ℚ))
        (le_of_eq_of_le (by simp) (Rat.cast_le.2 square))
      grw [abs_mul, abs_exp, abs_cos_le_one]
      linarith [exp_pos (-π * (q * (j + 1) ^ 2 : ℚ))]

/-- `ρ_r(ℤ - c)` for `r ≥ 1`: the Poisson summation formula. -/
@[expose, implicit_reducible] noncomputable def massFar (q c : ℚ) (h : 1 ≤ q) : HasApp (intMass √q c) :=
  haveI := dualSum q c h
  .ofEq (x := √q * (1 + 2 * ∑' j, intThetaTerm q c j)) (intMass_eq_intTheta (mod_cast one_pos.trans_le h) c).symm

/-- The side condition of `massNear` for `s = √q` and `w = q⁻¹`. -/
theorem narrow {q : ℚ} (pos : 0 < q) (lt : q < 1) : √q ∈ Ioc 0 1 ∧ (√q ^ 2)⁻¹ = (q⁻¹ : ℚ) :=
  ⟨⟨by positivity, sqrt_le_one.2 (mod_cast lt.le)⟩, by rw [sq_sqrt (by positivity), Rat.cast_inv]⟩

noncomputable instance hasApp_intMass (q c : ℚ) : HasApp (intMass √q c) :=
  .on (0 < q) (fun k => if h : q < 1 then if h₀ : 0 < q then @app _ (massNear _ c (narrow h₀ h)) k else 0
    else @app _ (massFar q c (not_lt.1 h)) k) fun h₀ k => by
      split_ifs
      exacts [@app_spec _ (_) k, @app_spec _ (_) k]

noncomputable instance hasApp_keepAt {k : ℕ} (q c : Fin k → ℚ) : HasApp (keepAt q c) :=
  .ofEq (x := ∏ i, intMass √(q i) (c i) / intMass √(q i) (0 : ℚ)) (by simp [keepAt])

noncomputable instance : Reals :=
  ⟨fun _ _ _ => inferInstance, fun _ _ _ => inferInstance, fun _ _ _ => inferInstance, fun _ _ => inferInstance⟩

theorem sqrt_ge {sq : ℚ} (wide : (0.49 : ℝ) ≤ sq) : 0.7 ≤ √sq := le_sqrt_of_sq_le (by linarith)

section
variable {Γ : Ctx} {sq t y : Γ.ι → ℚ} {a : Γ.ι → ℝ} [∀ i, HasApp (a i)] (hs : Poly Γ sq) (wide : ∀ i, (0.49 : ℝ) ≤ sq i)
include hs wide

omit hs in
theorem sq_pos (i) : 0 < sq i := Rat.cast_pos (K := ℝ).1 (by linarith [wide i])

theorem polyA_gaussianWeight (ha : PolyA Γ fun i => app (a i)) : PolyA Γ fun i => app (gaussianWeight √(sq i) (a i)) :=
  .ofImp ((PolyA.pi.neg.mul (by poly)).exp_of_nonpos fun i =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 pi_pos.le) (by have := sq_pos wide i; positivity))
    fun i => (sq_pos wide i).le

theorem polyA_tail (ha : PolyA Γ fun i => app (a i)) : PolyA Γ fun i => app (tail √(sq i) (a i)) := by
  have root := PolyA.sqrtRat hs
  have arg := (ha.mul
    (root.inv (fun i => (sqrt_pos.2 (mod_cast sq_pos wide i)).ne') (PLog.ratCast hs).sqrt)).neg
  let _ i := cdfApp (-(a i * (√(sq i))⁻¹))
  exact .ofImp (root.mul (polyA_cdfApp arg)) (sq_pos wide)

theorem polyA_ratio (ht : Poly Γ t) (hy : Poly Γ y) (le : ∀ i, t i ^ 2 ≤ y i ^ 2) :
    PolyA Γ fun i => app (ratio √(sq i) (t i) (y i)) :=
  .ofImp ((PolyA.pi.neg.mul (.ratCast (by poly))).exp_of_nonpos fun i => mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.2 pi_pos.le) (Rat.cast_nonneg.2 (div_nonneg (sub_nonneg.2 (le i)) (sq_pos wide i).le)))
    fun i => (sq_pos wide i).le

theorem polyA_lower (ht : Poly Γ t) (hy : Poly Γ y) (le : ∀ i, t i ≤ 1) :
    PolyA Γ fun i => app (1 - tail √(sq i) (y i) / tail √(sq i) (t i)) := by
  have whole := polyA_tail hs wide (.ratCast ht)
  have inv := whole.inv_of_le (q := fun _ => 2⁻¹ ^ 23) (.const _) (fun _ => by positivity) fun i => by
    grw [← le_abs_self, ← le_tail (sqrt_ge (wide i)) (mod_cast le i), ← sqrt_ge (wide i)]
    norm_num
  exact PolyA.one.sub ((polyA_tail hs wide (.ratCast hy)).div inv)

theorem polyA_before {m : Γ.ι → ℕ} (ht : Poly Γ t) (hm : Poly Γ m) (le : ∀ i, t i ≤ 1) :
    PolyA Γ fun i => app (1 - rest √(sq i) (t i) (m i) / rest √(sq i) (t i) 0) := by
  have rests {m : Γ.ι → ℕ} (hm : Poly Γ m) : PolyA Γ fun i => app (rest √(sq i) (t i) (m i)) := by
    have hc := PolyA.ratCast ht
    have part {y : Γ.ι → ℝ} [∀ i, HasApp (y i)] (hy : PolyA Γ fun i => app (y i)) (n : ℕ) :
        PolyA Γ fun i => app (if m i ≤ n then y i else 0) := .ite (by poly) hy.weakenSub .zero
    exact (((part (polyA_gaussianWeight hs wide hc) 0).add (part (polyA_gaussianWeight hs wide (hc.sub .one)) 1)).add
      (part (polyA_tail hs wide hc) 2)).add (part (polyA_tail hs wide (PolyA.one.sub hc)) 3)
  have inv := (rests (.const 0)).inv_of_le (q := fun _ => 2⁻¹ ^ 23) (.const _) (fun _ => by positivity) fun i => by
    have others : 0 < gaussianWeight √(sq i) (t i : ℝ) ∧ 0 < gaussianWeight √(sq i) ((t i : ℝ) - 1) ∧
        0 < tail √(sq i) (1 - t i) :=
      ⟨exp_pos _, exp_pos _, tail_pos (by linarith [sqrt_ge (wide i)]) _⟩
    have third := le_tail (a := t i) (sqrt_ge (wide i)) (mod_cast le i)
    rw [le_abs]
    simp only [rest, zero_le, ite_true]
    left
    push_cast
    nlinarith [sqrt_ge (wide i)]
  exact PolyA.one.sub ((rests hm).div inv)

end

section
variable {Γ : Ctx} {q c : Γ.ι → ℚ} (hq : Poly Γ q) (hc : Poly Γ c)
include hq hc

omit hq in
theorem polyA_massNear {s w : Γ.ι → ℝ} [∀ i, HasApp (w i)] (hw : PolyA Γ fun i => app (w i))
    (h : ∀ i, s i ∈ Ioc 0 1 ∧ (s i ^ 2)⁻¹ = w i) : PolyA Γ fun i => @app _ (massNear (w i) (c i) (h i)) := by
  have term {y : Γ.prec.ι → ℚ} (hy : Poly Γ.prec y) : PolyA Γ.prec fun p => app (exp (-π * ((y p ^ 2 : ℚ) * w p.1))) :=
    (PolyA.pi.neg.mul ((PolyA.ratCast (by poly)).mul hw.weaken)).exp_of_nonpos fun p =>
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 pi_pos.le) (by rw [← (h p.1).2]; positivity)
  delta massNear
  refine .series ((term (by poly)).add (term (by poly))) (.un_const 1) (.of_abs_le 1 fun i => ?_)
  rw [abs_of_pos (intMass_pos (h i).1.1 _)]
  linarith [intMass_le_one_add (h i).1.1 (c i), (h i).1.2]

theorem polyA_massFar (h : ∀ i, 1 ≤ q i) : PolyA Γ fun i => @app _ (massFar (q i) (c i) (h i)) := by
  let _ i := dualSum (q i) (c i) (h i)
  suffices PolyA Γ fun i => app (∑' j, intThetaTerm (q i) (c i) j) from (PolyA.sqrtRat hq).mul (by poly)
  refine .series (.mul (.exp_of_nonpos (by poly) fun p => ?_) (by poly)) (.un_const 1) (.of_abs_le 0 fun i => ?_)
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 pi_pos.le) (by have := one_pos.trans_le (h p.1); positivity)
  · have one_le : (1 : ℝ) ≤ q i := mod_cast h i
    have small := two_mul_exp_le le_rfl (y := q i) (by simpa)
    grw [abs_tsum_intThetaTerm_le (by linarith), tsum_intThetaTerm_zero_le (by linarith), pow_zero,
      div_le_one (by linarith)]
    linarith

theorem polyA_intMass (h : ∀ i, 0 < q i) : PolyA Γ fun i => app (intMass √(q i) (c i)) := by
  refine .on (Poly.dite (by poly) ?_ ?_) h
  · exact ((polyA_massNear hc.weaken.weakenSub (.ratCast hq.weaken.weakenSub.rat_inv) fun p => narrow (h _) p.2).at
      Poly.var.weakenSub).congr fun p => by simp [h]
  · exact (polyA_massFar hq.weaken.weakenSub hc.weaken.weakenSub fun p => not_lt.1 p.2).at Poly.var.weakenSub

end

theorem polyA_keepAt {Γ : Ctx} {k : Γ.ι → ℕ} {q c : ∀ i, Fin (k i) → ℚ} (hq : Poly Γ q) (hc : Poly Γ c)
    (pos : ∀ i l, 0 < q i l) : PolyA Γ fun i => app (keepAt (q i) (c i)) := by
  have width {P} : Poly (Γ.ext (fun i => Fin (k i)) P) fun p => q p.1 p.2.1 := hq.weaken.app .var
  refine .ofEq (.prod (.finset_univ hq.enum_of_fun) ((polyA_intMass width (hc.weaken.app .var) fun _ => pos ..).div
      ((polyA_intMass width (.const 0) fun _ => pos ..).inv_of_one_le fun p => ?_)))
  simpa using one_le_intMass (sqrt_pos.2 (mod_cast pos ..))

end QL.BLPRS

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Distance.Mixture
import QL.Prob.Pmf.Monad
public import QL.Num.Field.Inequality

/-! # Weights that are proportional up to a factor

The rules for products, inverses, sums and integrals carry an estimate for a normalizing constant through the
computation of a law; two proportional probability laws dominate each other and are close in statistical distance. -/

public section

namespace QL

open MeasureTheory
open scoped ENNReal NNReal

variable {α β : Type*} {κ κ' : ℝ≥0} {f g h f' g' : α → ℝ≥0∞} {ε : ℝ}

/-- `f` is proportional to `g` up to the factor `κ`: `κ C g ≤ f ≤ C g` for a constant `C`. -/
@[expose] def Proportional (κ : ℝ≥0) (f g : α → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ ∀ x, f x ∈ Set.Icc (κ * (C * g x)) (C * g x)

/-- The factor `(1 - ε) / (1 + ε)` between numbers that agree with a constant up to `1 ± ε`. -/
@[expose] noncomputable def nearRatio (ε : ℝ) : ℝ≥0 := ((1 - ε) / (1 + ε)).toNNReal

theorem coe_nearRatio (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : (nearRatio ε : ℝ) = (1 - ε) / (1 + ε) :=
  Real.coe_toNNReal _ (div_nonneg (sub_nonneg.2 h1) (by positivity))

theorem nearRatio_ne_zero (h0 : 0 ≤ ε) (h1 : ε < 1) : nearRatio ε ≠ 0 :=
  (Real.toNNReal_pos.2 (div_pos (sub_pos.2 h1) (by positivity))).ne'

theorem one_sub_le_nearRatio (h0 : 0 ≤ ε) : 1 - 2 * ε ≤ nearRatio ε :=
  (one_sub_two_mul_le_div h0).trans (Real.le_coe_toNNReal _)

theorem one_sub_le_nearRatio_pow (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) (k : ℕ) : 1 - k * (2 * ε) ≤ nearRatio ε ^ k :=
  calc 1 - k * (2 * ε) ≤ (1 - 2 * ε) ^ k := by
        simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -(2 * ε)) (by linarith) k
    _ ≤ nearRatio ε ^ k := pow_le_pow_left₀ (by linarith) (one_sub_le_nearRatio h0) k

namespace Proportional

theorem of_eq {C : ℝ≥0∞} (h0 : C ≠ 0) (ht : C ≠ ∞) (h : ∀ x, f x = C * g x) : Proportional 1 f g :=
  ⟨C, h0, ht, fun x => by simp [h]⟩

/-- A probability measure that is a multiple of `ν`. -/
theorem of_eq_smul [MeasurableSpace α] {μ ν : Measure α} [IsProbabilityMeasure μ] {c : ℝ≥0∞}
    (h : μ = c • ν) : Proportional 1 μ ν :=
  have total : c * ν .univ = 1 := by simpa [h] using measure_univ (μ := μ)
  .of_eq (left_ne_zero_of_mul_eq_one total)
    (fun top => by simp [top, right_ne_zero_of_mul_eq_one total] at total) fun _ => h ▸ rfl

theorem refl (f : α → ℝ≥0∞) : Proportional 1 f f := of_eq one_ne_zero ENNReal.one_ne_top (by simp)

theorem const {C : ℝ≥0∞} (h0 : C ≠ 0) (ht : C ≠ ∞) : Proportional 1 (fun _ : α => C) fun _ => 1 :=
  of_eq h0 ht (by simp)

theorem ofReal {f g : α → ℝ} {C k : ℝ} (hC : 0 < C) (hg : ∀ x, 0 ≤ g x)
    (h : ∀ x, f x ∈ Set.Icc (k * (C * g x)) (C * g x)) :
    Proportional k.toNNReal (fun x => .ofReal (f x)) fun x => .ofReal (g x) := by
  refine ⟨.ofReal C, (ENNReal.ofReal_pos.2 hC).ne', ENNReal.ofReal_ne_top, fun x => ?_⟩
  rw [← ENNReal.ofReal_mul hC.le]
  exact ⟨(ENNReal.ofReal_mul' (mul_nonneg hC.le (hg x))).ge.trans (ENNReal.ofReal_le_ofReal (h x).1),
    ENNReal.ofReal_le_ofReal (h x).2⟩

theorem ofReal_of_eq {f g : α → ℝ} {C : ℝ} (hC : 0 < C) (h : ∀ x, f x = C * g x) :
    Proportional 1 (fun x => .ofReal (f x)) fun x => .ofReal (g x) :=
  of_eq (ENNReal.ofReal_pos.2 hC).ne' ENNReal.ofReal_ne_top fun x => by rw [h, ENNReal.ofReal_mul hC.le]

/-- `f` lies between `(1 - ε) M g` and `(1 + ε) M g`. -/
theorem ofReal_of_mem {f g : α → ℝ} {M : ℝ} (h0 : 0 ≤ ε) (hM : 0 < M) (hg : ∀ x, 0 ≤ g x)
    (h : ∀ x, f x ∈ Set.Icc ((1 - ε) * M * g x) ((1 + ε) * M * g x)) :
    Proportional (nearRatio ε) (fun x => .ofReal (f x)) fun x => .ofReal (g x) :=
  ofReal (C := (1 + ε) * M) (by positivity) hg fun x => ⟨le_of_eq_of_le (by field) (h x).1, (h x).2⟩

theorem mono (h : Proportional κ f g) (le : κ' ≤ κ) : Proportional κ' f g :=
  have ⟨C, h0, ht, mem⟩ := h
  ⟨C, h0, ht, fun x => ⟨le_trans (by gcongr) (mem x).1, (mem x).2⟩⟩

theorem congr (h : Proportional κ f g) (hf : ∀ x, f' x = f x) (hg : ∀ x, g' x = g x) : Proportional κ f' g' :=
  funext hf ▸ funext hg ▸ h

theorem comp (h : Proportional κ f g) (u : β → α) : Proportional κ (fun y => f (u y)) fun y => g (u y) :=
  h.imp fun _ ⟨h0, ht, mem⟩ => ⟨h0, ht, fun y => mem (u y)⟩

/-- It suffices to look at the image of `u` if both functions vanish elsewhere. -/
theorem of_comp {u : β → α} (h : Proportional κ (fun y => f (u y)) fun y => g (u y))
    (hf : ∀ x ∉ Set.range u, f x = 0) (hg : ∀ x ∉ Set.range u, g x = 0) : Proportional κ f g :=
  h.imp fun _ ⟨h0, ht, mem⟩ => ⟨h0, ht, fun x => by
    by_cases hx : x ∈ Set.range u
    · obtain ⟨y, rfl⟩ := hx
      exact mem y
    · simp [hf x hx, hg x hx]⟩

theorem mul (h : Proportional κ f g) (h' : Proportional κ' f' g') :
    Proportional (κ * κ') (fun x => f x * f' x) fun x => g x * g' x := by
  obtain ⟨C, h0, ht, mem⟩ := h
  obtain ⟨C', h0', ht', mem'⟩ := h'
  refine ⟨C * C', mul_ne_zero h0 h0', ENNReal.mul_ne_top ht ht', fun x => ⟨?_, ?_⟩⟩
  · exact le_of_eq_of_le (by push_cast; ring) (mul_le_mul' (mem x).1 (mem' x).1)
  · exact (mul_le_mul' (mem x).2 (mem' x).2).trans_eq (by ring)

theorem mul_left (h : Proportional κ f g) (w : α → ℝ≥0∞) : Proportional κ (fun x => w x * f x) fun x => w x * g x := by
  simpa using (refl w).mul h

theorem mul_right (h : Proportional κ f g) (w : α → ℝ≥0∞) : Proportional κ (fun x => f x * w x) fun x => g x * w x := by
  simpa using h.mul (refl w)

theorem prod {ι : Type*} {f g : ι → α → ℝ≥0∞} (h : ∀ i, Proportional κ (f i) (g i)) (s : Finset ι) :
    Proportional (κ ^ s.card) (fun x => ∏ i ∈ s, f i x) fun x => ∏ i ∈ s, g i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using refl _
  | cons i s hi ih => simpa only [Finset.prod_cons, Finset.card_cons, pow_succ'] using (h i).mul ih

theorem trans (hfg : Proportional κ f g) (hgh : Proportional κ' g h) : Proportional (κ * κ') f h := by
  obtain ⟨C, h0, ht, mem⟩ := hfg
  obtain ⟨C', h0', ht', mem'⟩ := hgh
  refine ⟨C * C', mul_ne_zero h0 h0', ENNReal.mul_ne_top ht ht', fun x => ⟨?_, ?_⟩⟩
  · calc _ = κ * (C * (κ' * (C' * h x))) := by push_cast; ring
      _ ≤ κ * (C * g x) := by gcongr; exact (mem' x).1
      _ ≤ f x := (mem x).1
  · calc f x ≤ C * g x := (mem x).2
      _ ≤ C * (C' * h x) := by gcongr; exact (mem' x).2
      _ = _ := by ring

/-- A step without loss. -/
theorem trans_one (hfg : Proportional κ f g) (hgh : Proportional 1 g h) : Proportional κ f h := by
  simpa using hfg.trans hgh

theorem one_trans (hfg : Proportional 1 f g) (hgh : Proportional κ g h) : Proportional κ f h := by
  simpa using hfg.trans hgh

theorem symm (h : Proportional κ f g) (hκ : κ ≠ 0 := by simp) : Proportional κ g f := by
  obtain ⟨C, h0, ht, mem⟩ := h
  have κ_ne : (κ : ℝ≥0∞) ≠ 0 := mod_cast hκ
  refine ⟨(κ : ℝ≥0∞)⁻¹ * C⁻¹, by simp [ht], ENNReal.mul_ne_top (by simpa) (by simpa), fun x => ⟨?_, ?_⟩⟩
  · rw [mul_assoc, ENNReal.mul_inv_cancel_left κ_ne ENNReal.coe_ne_top, ENNReal.inv_mul_le_iff h0 ht]
    exact (mem x).2
  · rw [mul_comm _ C⁻¹, mul_assoc, ← ENNReal.mul_le_iff_le_inv h0 ht,
      ← ENNReal.mul_le_iff_le_inv κ_ne ENNReal.coe_ne_top]
    exact (mem x).1

theorem inv (h : Proportional κ f g) (hκ : κ ≠ 0 := by simp) : Proportional κ (fun x => (f x)⁻¹) fun x => (g x)⁻¹ := by
  obtain ⟨C, h0, ht, mem⟩ := h
  have scale {c a b : ℝ≥0∞} (h0 : c ≠ 0) (ht : c ≠ ∞) : c * a⁻¹ ≤ b⁻¹ ↔ c * b ≤ a := by
    rw [ENNReal.mul_le_iff_le_inv h0 ht, ← ENNReal.mul_inv (.inl h0) (.inl ht), ENNReal.inv_le_inv]
  refine symm ⟨C, h0, ht, fun x => ⟨?_, ?_⟩⟩ hκ
  · rw [← mul_assoc, scale (by simp [hκ, h0]) (by finiteness), mul_assoc]
    exact (mem x).1
  · rw [← ENNReal.inv_mul_le_iff h0 ht, ← ENNReal.mul_inv (.inl h0) (.inl ht), ENNReal.inv_le_inv]
    exact (mem x).2

/-- Sums over fibers. -/
theorem tsum {f g : α × β → ℝ≥0∞} (h : Proportional κ f g) :
    Proportional κ (fun x => ∑' y, f (x, y)) fun x => ∑' y, g (x, y) :=
  h.imp fun _ ⟨h0, ht, mem⟩ => ⟨h0, ht, fun x => by
    simp only [← ENNReal.tsum_mul_left]
    exact ⟨ENNReal.tsum_le_tsum fun y => (mem (x, y)).1, ENNReal.tsum_le_tsum fun y => (mem (x, y)).2⟩⟩

/-- Integrals over fibers. -/
theorem lintegral [MeasurableSpace β] {f g : α × β → ℝ≥0∞} (h : Proportional κ f g) (m : α → Measure β) :
    Proportional κ (fun x => ∫⁻ y, f (x, y) ∂m x) fun x => ∫⁻ y, g (x, y) ∂m x :=
  h.imp fun _ ⟨h0, ht, mem⟩ => ⟨h0, ht, fun x => by
    rw [← lintegral_const_mul' _ _ ht, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact ⟨lintegral_mono fun y => (mem (x, y)).1, lintegral_mono fun y => (mem (x, y)).2⟩⟩

/-- Two values of `f` are in the ratio of the values of `g`, up to `κ`. -/
theorem cross (h : Proportional κ f g) (x y : α) : κ * (f x * g y) ≤ f y * g x :=
  have ⟨C, _, _, mem⟩ := h
  calc κ * (f x * g y) ≤ κ * (C * g x * g y) := by gcongr; exact (mem x).2
    _ = κ * (C * g y) * g x := by ring
    _ ≤ f y * g x := by gcongr; exact (mem y).1

/-! ## Measures -/

section
variable [MeasurableSpace α] [MeasurableSpace β] {μ ν : Measure α}

theorem of_measurableSet (h : Proportional κ (fun B : {B // MeasurableSet B} => μ B) fun B => ν B.1) :
    Proportional κ μ ν :=
  h.imp fun C ⟨h0, ht, mem⟩ => ⟨h0, ht, fun B =>
    ⟨Measure.le_iff'.1 (Measure.le_iff.2 fun B hB => (mem ⟨B, hB⟩).1 : (κ : ℝ≥0∞) • C • ν ≤ μ) B,
      Measure.le_iff'.1 (Measure.le_iff.2 fun B hB => (mem ⟨B, hB⟩).2 : μ ≤ C • ν) B⟩⟩

theorem withDensity (h : Proportional κ f g) (m : Measure α) : Proportional κ (m.withDensity f) (m.withDensity g) :=
  of_measurableSet <| ((h.comp Prod.snd).lintegral fun B : {B // MeasurableSet B} => m.restrict B).congr
    (fun B => withDensity_apply _ B.2) fun B => withDensity_apply _ B.2

theorem map (h : Proportional κ μ ν) {u : α → β} (hu : Measurable u) : Proportional κ (μ.map u) (ν.map u) :=
  of_measurableSet <| (h.comp fun B : {B // MeasurableSet B} => u ⁻¹' B).congr
    (fun B => Measure.map_apply hu B.2) fun B => Measure.map_apply hu B.2

/-- Integrals against the two measures. -/
theorem lintegral_measure (h : Proportional κ μ ν) :
    Proportional κ (fun u : α → ℝ≥0∞ => ∫⁻ x, u x ∂μ) fun u => ∫⁻ x, u x ∂ν :=
  h.imp fun C ⟨h0, ht, mem⟩ => ⟨h0, ht, fun u =>
    ⟨by simpa using! lintegral_mono' (Measure.le_iff'.2 fun B => (mem B).1 : (κ : ℝ≥0∞) • C • ν ≤ μ) (le_refl u),
      by simpa using lintegral_mono' (Measure.le_iff'.2 fun B => (mem B).2 : μ ≤ C • ν) (le_refl u)⟩⟩

theorem bind (h : Proportional κ μ ν) {K : α → Measure β} (hK : Measurable K) : Proportional κ (μ.bind K) (ν.bind K) :=
  of_measurableSet <| (h.lintegral_measure.comp fun (B : {B // MeasurableSet B}) x => K x B).congr
    (fun B => Measure.bind_apply B.2 hK.aemeasurable) fun B => Measure.bind_apply B.2 hK.aemeasurable

theorem prod_left [SFinite μ] [SFinite ν] (h : Proportional κ μ ν) (m : Measure β) :
    Proportional κ (m.prod μ) (m.prod ν) :=
  of_measurableSet <| ((h.comp fun p : {B // MeasurableSet B} × β => Prod.mk p.2 ⁻¹' p.1.1).lintegral fun _ => m).congr
    (fun B => Measure.prod_apply B.2) fun B => Measure.prod_apply B.2

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Proportional probability measures dominate each other. -/
theorem mul_measure_le (h : Proportional κ μ ν) (B : Set α) : κ * μ B ≤ ν B ∧ κ * ν B ≤ μ B :=
  ⟨by simpa using h.cross B .univ, by simpa using h.cross .univ B⟩

theorem measure_le_smul (h : Proportional (nearRatio ε) μ ν) (h0 : 0 ≤ ε) (h1 : ε < 1) :
    μ ≤ ENNReal.ofReal ((1 + ε) / (1 - ε)) • ν ∧ ν ≤ ENNReal.ofReal ((1 + ε) / (1 - ε)) • μ := by
  have solve {a b : ℝ≥0∞} (le : nearRatio ε * a ≤ b) : a ≤ (nearRatio ε : ℝ≥0∞)⁻¹ * b :=
    (ENNReal.mul_le_iff_le_inv (mod_cast nearRatio_ne_zero h0 h1) ENNReal.coe_ne_top).1 le
  rw [← inv_div, ENNReal.ofReal_inv_of_pos (div_pos (sub_pos.2 h1) (by positivity))]
  exact ⟨fun B => solve (h.mul_measure_le B).1, fun B => solve (h.mul_measure_le B).2⟩

theorem measure_tv_le (h : Proportional κ μ ν) : μ.totalVariation ν ≤ 1 - κ :=
  Measure.tv_le_of_mul_real_le _ _ fun B _ => by
    simpa [Measure.real] using ENNReal.toReal_mono (measure_ne_top ν B) (h.mul_measure_le B).1

/-- Both laws have total mass `1`, so the interval `[c (1 - ε), c (1 + ε)]` of the ratios contains `1`. -/
theorem exists_const (h : Proportional (nearRatio ε) μ ν) (h0 : 0 ≤ ε) (h1 : ε < 1) :
    ∃ c, 1 ∈ Set.Icc (c * (1 - ε)) (c * (1 + ε)) ∧ ∀ B,
      μ.real B ∈ Set.Icc (c * (1 - ε) * ν.real B) (c * (1 + ε) * ν.real B) := by
  obtain ⟨C, -, top, mem⟩ := h
  lift C to ℝ≥0 using top
  have real (B) : μ.real B ∈ Set.Icc (C / (1 + ε) * (1 - ε) * ν.real B) (C / (1 + ε) * (1 + ε) * ν.real B) := by
    rw [div_mul_cancel₀ _ (by positivity), div_mul_comm, ← coe_nearRatio h0 h1.le, mul_assoc]
    exact ⟨by simpa [Measure.real] using ENNReal.toReal_mono (measure_ne_top μ B) (mem B).1,
      by simpa [Measure.real] using ENNReal.toReal_mono (by finiteness) (mem B).2⟩
  exact ⟨_, by simpa using real .univ, real⟩

/-- Laws whose ratio is constant up to `1 ± ε` are within `ε / (2 (1 - ε))`. -/
theorem measure_tv_le_div (h : Proportional (nearRatio ε) μ ν) (h0 : 0 ≤ ε) (h1 : ε < 1) :
    μ.totalVariation ν ≤ ε / (2 * (1 - ε)) := by
  obtain ⟨c, ⟨total, -⟩, mem⟩ := h.exists_const h0 h1
  refine Measure.tv_le_of_real_le _ _ fun B hB => ?_
  have upper := (mem B).2
  have lower := (mem Bᶜ).1
  rw [probReal_compl_eq_one_sub hB, probReal_compl_eq_one_sub hB] at lower
  have mass_nonneg : 0 ≤ ν.real B := measureReal_nonneg
  have rest_nonneg : 0 ≤ 1 - ν.real B := sub_nonneg.2 measureReal_le_one
  have mean : μ.real B - ν.real B ≤ c * ε * (2 * (ν.real B * (1 - ν.real B))) := by
    linarith [mul_le_mul_of_nonneg_left upper rest_nonneg, mul_le_mul_of_nonneg_left lower mass_nonneg]
  have half : 2 * (ν.real B * (1 - ν.real B)) ≤ 1 / 2 := by nlinarith [sq_nonneg (2 * ν.real B - 1)]
  rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith)]
  calc _ ≤ c * (1 - ε) * (2 * ε * (2 * (ν.real B * (1 - ν.real B)))) := by nlinarith
    _ ≤ 1 * (2 * ε * (1 / 2)) := by gcongr
    _ = ε := by ring

end

/-! ## Discrete laws -/

variable {μ ν : PMF α}

theorem mul_pmf_le (h : Proportional κ μ ν) (x : α) : κ * ν x ≤ μ x := by
  simpa [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right] using ENNReal.tsum_le_tsum fun y => h.cross y x

theorem mul_pmf_real_le (h : Proportional κ μ ν) (x : α) : κ * ν.real x ≤ μ.real x := by
  simpa [PMF.real] using ENNReal.toReal_mono (μ.apply_ne_top x) (h.mul_pmf_le x)

theorem toMeasure [MeasurableSpace α] (h : Proportional κ μ ν) : Proportional κ μ.toMeasure ν.toMeasure :=
  of_measurableSet <|
    ((h.comp Prod.snd).mul_left fun p : {B // MeasurableSet B} × α => p.1.1.indicator 1 p.2).tsum.congr
    (fun B => by simp [PMF.toMeasure_apply _ B.2, ← Set.indicator_mul_left _ _ μ])
    fun B => by simp [PMF.toMeasure_apply _ B.2, ← Set.indicator_mul_left _ _ ν]

theorem of_real_eq {g : α → ℝ} {C : ℝ} (hC : 0 < C) (h : ∀ x, μ.real x = C * g x) :
    Proportional 1 μ fun x => .ofReal (g x) :=
  (ofReal_of_eq hC h).congr (fun _ => (PMF.ofReal_real _ _).symm) fun _ => rfl

/-- The probabilities of `μ` lie between `(1 - ε) M` and `(1 + ε) M` times those of `ν`. -/
theorem of_real_mem {M : ℝ} (h0 : 0 ≤ ε)
    (h : ∀ x, μ.real x ∈ Set.Icc ((1 - ε) * M * ν.real x) ((1 + ε) * M * ν.real x)) :
    Proportional (nearRatio ε) μ ν := by
  have total : 1 ≤ (1 + ε) * M := by simpa using hasSum_le (fun x => (h x).2) μ.hasSum_real (ν.hasSum_real.mul_left _)
  have real (ρ : PMF α) (x) : ρ x = .ofReal (ρ.real x) := (PMF.ofReal_real ρ x).symm
  have hM : 0 < M := (mul_pos_iff_of_pos_left (by positivity)).1 (one_pos.trans_le total)
  exact (ofReal_of_mem h0 hM ν.real_nonneg h).congr (real μ) (real ν)

theorem uniform (α : Type*) [Fintype α] [Nonempty α] : Proportional 1 (PMF.uniformOfFintype α) fun _ => 1 :=
  (const (C := (Fintype.card α : ℝ≥0∞)⁻¹) (by simp) (by simp)).congr (by simp) fun _ => rfl

/-- The image of a law vanishes outside the range of the map. -/
theorem of_map_apply {u : α → β} {g : β → ℝ≥0∞} (h : Proportional κ (fun x => μ.map u (u x)) fun x => g (u x))
    (zero : ∀ y ∉ Set.range u, g y = 0) : Proportional κ (μ.map u) g :=
  h.of_comp (fun _ hy => (PMF.apply_eq_zero_iff _ _).2 fun mem =>
    hy (Set.image_subset_range _ _ (PMF.support_map u μ ▸ mem))) zero

theorem map_of_injective {u : α → β} {g : β → ℝ≥0∞} (h : Proportional κ μ fun x => g (u x)) (inj : u.Injective)
    (zero : ∀ y ∉ Set.range u, g y = 0) : Proportional κ (μ.map u) g :=
  of_map_apply (h.congr (μ.map_apply_of_injective inj) fun _ => rfl) zero

theorem tv_le (h : Proportional κ μ ν) : μ.totalVariation ν ≤ 1 - κ :=
  PMF.tv_le_of_real_le fun x => by simpa using h.mul_pmf_real_le x

theorem tv_le_two_mul (h : Proportional (nearRatio ε) μ ν) (h0 : 0 ≤ ε) : μ.totalVariation ν ≤ 2 * ε :=
  h.tv_le.trans (sub_le_comm.1 (one_sub_le_nearRatio h0))

end Proportional

end QL

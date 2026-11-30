/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import QL.Num.Logs.Basic

/-! # Chaining along labeled nets -/

public section

namespace QL.Chaining

open MeasureTheory Real Filter Topology
open scoped ENNReal

variable {E : Type} [MetricSpace E]

/-- A greedy net: separated points in the order of decreasing `φ`. -/
theorem greedy [Nonempty E] (A : Finset E) (φ : E → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∃ (m : ℕ) (c : ℕ → E), (∀ i < m, c i ∈ A) ∧ (∀ i < m, ∀ j < m, i ≠ j → a < dist (c i) (c j)) ∧
      ∀ t ∈ A, ∃ i < m, dist t (c i) ≤ a ∧ ∀ j ≤ i, φ t ≤ φ (c j) := by
  induction A using Finset.strongInduction with | H A ih => ?_
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨0, fun _ => Classical.arbitrary E, by simp⟩
  obtain ⟨x, hx, hφ⟩ := A.exists_max_image φ hA
  obtain ⟨m, c, h1, h2, h3⟩ := ih (A.filter fun t => a < dist t x)
    (Finset.filter_ssubset.2 ⟨x, hx, by simpa⟩)
  simp only [Finset.mem_filter] at h1 h3
  refine ⟨m + 1, fun i => i.casesOn x c, ?_, ?_, fun t ht => ?_⟩
  · rintro (_ | i) hi
    exacts [hx, (h1 i (by omega)).1]
  · rintro (_ | i) hi (_ | j) hj h
    exacts [absurd rfl h, dist_comm x _ ▸ (h1 j (by omega)).2, (h1 i (by omega)).2,
      h2 i (by omega) j (by omega) (by omega)]
  by_cases h : a < dist t x
  · obtain ⟨i, hi, h4, h5⟩ := h3 t ⟨ht, h⟩
    refine ⟨i + 1, by omega, h4, ?_⟩
    rintro (_ | j) hj
    exacts [hφ t ht, h5 j (by omega)]
  · exact ⟨0, by omega, not_lt.1 h, fun j hj => by obtain rfl := Nat.le_zero.1 hj; exact hφ t ht⟩

/-- Every ball of `T` is covered by balls of half the radius, and the potential `Ψ` pays for the number of the ball. -/
@[expose] def Labeled (T : Finset E) (Ψ : E → ℝ → ℝ) : Prop :=
  ∀ x ∈ T, ∀ ρ > 0, ∃ (m : ℕ) (c : ℕ → E), (∀ i < m, c i ∈ T ∧ dist (c i) x ≤ ρ) ∧
    ∀ t ∈ T, dist t x ≤ ρ → ∃ i < m, dist t (c i) ≤ ρ / 2 ∧ 2 * ρ * √(log ((i + 1) * (i + 2))) ≤ Ψ t ρ - Ψ t (ρ / 2)

/-- One link of the chain, at a point of the probability space. -/
private theorem link {d r V W n : ℝ} (hr : 0 < r) (hV : 0 ≤ V) (hW : 0 ≤ W) (hn : 1 ≤ n)
    (h : (exp (d ^ 2 / r ^ 2) - 1 + V) / 2 ≤ n * W) :
    |d| + r * √(log (1 + V)) ≤ 2 * r * √(log n) + 2 * r * √(log (1 + W)) := by
  have log_n := log_nonneg hn
  have log_W := log_nonneg (le_add_of_nonneg_right hW)
  have log_V := log_nonneg (le_add_of_nonneg_right hV)
  have exp_half : exp (d ^ 2 / r ^ 2) = exp (d ^ 2 / r ^ 2 / 2) ^ 2 := by rw [sq (exp _), ← exp_add, add_halves]
  have one_add : 1 + V = exp (log (1 + V) / 2) ^ 2 := by rw [sq, ← exp_add, add_halves, exp_log (by linarith)]
  have logs_le : d ^ 2 / r ^ 2 / 2 + log (1 + V) / 2 ≤ log n + log (1 + W) := by
    rw [← log_mul (by positivity) (by positivity), le_log_iff_exp_le (by positivity), exp_add]
    nlinarith [sq_nonneg (exp (d ^ 2 / r ^ 2 / 2) - exp (log (1 + V) / 2))]
  have roots_le : (|d| / r + √(log (1 + V))) / 2 ≤ √(log n) + √(log (1 + W)) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    have : (|d| / r) ^ 2 = d ^ 2 / r ^ 2 := by rw [div_pow, sq_abs]
    nlinarith [sq_sqrt log_n, sq_sqrt log_W, sq_sqrt log_V, sq_nonneg (|d| / r - √(log (1 + V))),
      mul_nonneg (sqrt_nonneg (log n)) (sqrt_nonneg (log (1 + W)))]
  calc _ = 2 * r * ((|d| / r + √(log (1 + V))) / 2) := by field_simp
    _ ≤ 2 * r * (√(log n) + √(log (1 + W))) := by gcongr
    _ = _ := by ring

private theorem sum_weights (m : ℕ) : ∑ i ∈ Finset.range m, (((i : ℝ) + 1) * (i + 2))⁻¹ = 1 - ((m : ℝ) + 1)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem lintegral_half {f g : Ω → ℝ} (hf : Measurable f) (one_le : ∀ a, 1 ≤ f a) (nonneg : ∀ a, 0 ≤ g a)
    (hf2 : ∫⁻ a, .ofReal (f a) ∂μ ≤ 2) (hg : ∫⁻ a, .ofReal (g a) ∂μ ≤ 1) :
    ∫⁻ a, .ofReal ((f a - 1 + g a) / 2) ∂μ ≤ 1 := by
  have e (a) : ENNReal.ofReal ((f a - 1 + g a) / 2) * 2 + 1 = .ofReal (f a) + .ofReal (g a) := by
    have := one_le a; have := nonneg a
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (by linarith) zero_le_one, ← ENNReal.ofReal_add (by linarith) this]
    congr 1; ring
  have : (∫⁻ a, .ofReal ((f a - 1 + g a) / 2) ∂μ) * 2 + 1 ≤ 1 * 2 + 1 := by
    rw [← lintegral_mul_const' _ _ (by simp), one_mul]
    calc _ = ∫⁻ a, .ofReal ((f a - 1 + g a) / 2) * 2 + 1 ∂μ := by rw [lintegral_add_right _ measurable_const]; simp
      _ ≤ _ := by
        simp only [e]
        rw [lintegral_add_left (by fun_prop)]
        gcongr
  rwa [ENNReal.add_le_add_iff_right (by simp), ENNReal.mul_le_mul_iff_left (by simp) (by simp)] at this

/-- The chain from the scale `ρ` down to the scale `ρ / 2^n`, at which the points of `T` are separated. -/
private theorem chain {T : Finset E} {Ψ : E → ℝ → ℝ} (hΨ : Labeled T Ψ) (h0 : ∀ t ∈ T, ∀ ρ > 0, 0 ≤ Ψ t ρ)
    {Y : E → Ω → ℝ} {M : ℝ} (hM : 0 < M) (hm : ∀ x ∈ T, Measurable (Y x))
    (hY : ∀ x ∈ T, ∀ y ∈ T, ∀ r > 0, dist x y ≤ r → ∫⁻ a, .ofReal (exp ((Y x a - Y y a) ^ 2 / (M * r) ^ 2)) ∂μ ≤ 2)
    (n : ℕ) : ∀ x ∈ T, ∀ ρ > 0, (∀ s ∈ T, ∀ t ∈ T, dist s t ≤ ρ / 2 ^ n → s = t) →
      ∃ W : Ω → ℝ, Measurable W ∧ (∀ a, 0 ≤ W a) ∧ ∫⁻ a, .ofReal (W a) ∂μ ≤ 1 ∧
        ∀ a, ∀ t ∈ T, dist t x ≤ ρ → |Y t a - Y x a| ≤ M * Ψ t ρ + 2 * (M * ρ) * √(log (1 + W a)) := by
  induction n with
  | zero =>
    refine fun x hx ρ hρ h => ⟨0, measurable_const, by simp, by simp, fun a t ht hd => ?_⟩
    obtain rfl := h t ht x hx (by simpa)
    simpa using mul_nonneg hM.le (h0 t ht ρ hρ)
  | succ n ih =>
    intro x hx ρ hρ h
    obtain ⟨m, c, hc, hcov⟩ := hΨ x hx ρ hρ
    choose! V V_meas V_nonneg V_mean V_bound using fun i (hi : i < m) => ih (c i) (hc i hi).1 (ρ / 2) (by positivity)
      fun s hs t ht hd => h s hs t ht (hd.trans_eq (by ring))
    let U (i a) := (exp ((Y (c i) a - Y x a) ^ 2 / (M * ρ) ^ 2) - 1 + V i a) / 2
    have one_le (i a) : 1 ≤ exp ((Y (c i) a - Y x a) ^ 2 / (M * ρ) ^ 2) := one_le_exp (by positivity)
    have U_nonneg (i) (hi : i ∈ Finset.range m) (a) : 0 ≤ U i a := by
      have := one_le i a
      have := V_nonneg i (Finset.mem_range.1 hi) a
      unfold U
      linarith
    have exp_meas (i) (hi : i < m) : Measurable fun a => exp ((Y (c i) a - Y x a) ^ 2 / (M * ρ) ^ 2) := by
      have := hm _ (hc i hi).1
      have := hm _ hx
      fun_prop
    have U_meas (i) (hi : i ∈ Finset.range m) : Measurable (U i) := by
      have := exp_meas i (Finset.mem_range.1 hi)
      have := V_meas i (Finset.mem_range.1 hi)
      fun_prop
    have term_nonneg (i) (hi : i ∈ Finset.range m) (a) : 0 ≤ (((i : ℝ) + 1) * (i + 2))⁻¹ * U i a :=
      mul_nonneg (by positivity) (U_nonneg i hi a)
    refine ⟨fun a => ∑ i ∈ Finset.range m, (((i : ℝ) + 1) * (i + 2))⁻¹ * U i a,
      Finset.measurable_sum _ fun i hi => (U_meas i hi).const_mul _, fun a => Finset.sum_nonneg (term_nonneg · · a), ?_,
      fun a t ht hd => ?_⟩
    · simp only [ENNReal.ofReal_sum_of_nonneg (term_nonneg · · _)]
      rw [lintegral_finsetSum _ fun i hi => ((U_meas i hi).const_mul _).ennreal_ofReal]
      calc _ ≤ ∑ i ∈ Finset.range m, ENNReal.ofReal (((i : ℝ) + 1) * (i + 2))⁻¹ := Finset.sum_le_sum fun i hi => by
            have hi' := Finset.mem_range.1 hi
            simp only [ENNReal.ofReal_mul (show 0 ≤ (((i : ℝ) + 1) * (i + 2))⁻¹ by positivity)]
            rw [lintegral_const_mul _ (U_meas i hi).ennreal_ofReal]
            exact mul_le_of_le_one_right' (lintegral_half (exp_meas i hi') (one_le i) (V_nonneg i hi')
              (hY _ (hc i hi').1 x hx ρ hρ (hc i hi').2) (V_mean i hi'))
        _ ≤ _ := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, sum_weights, ENNReal.ofReal_le_one]
            exact sub_le_self _ (by positivity)
    · obtain ⟨i, hi, hd', hb⟩ := hcov t ht hd
      have := link (d := Y (c i) a - Y x a) (n := (i + 1) * (i + 2)) (mul_pos hM hρ) (V_nonneg i hi a)
        (Finset.sum_nonneg (term_nonneg · · a)) (by nlinarith) (by
          rw [← inv_mul_le_iff₀ (by positivity)]
          exact Finset.single_le_sum (term_nonneg · · a) (Finset.mem_range.2 hi))
      have rest := V_bound i hi a t ht hd'
      have paid := mul_le_mul_of_nonneg_left hb hM.le
      linarith [abs_sub_le (Y t a) (Y (c i) a) (Y x a)]

/-- Chaining for a sub-Gaussian process on a finite set. -/
theorem chaining {T : Finset E} {Ψ : E → ℝ → ℝ} (hΨ : Labeled T Ψ) (h0 : ∀ t ∈ T, ∀ ρ > 0, 0 ≤ Ψ t ρ)
    {Y : E → Ω → ℝ} {M : ℝ} (hM : 0 < M) (hm : ∀ x ∈ T, Measurable (Y x))
    (hY : ∀ x ∈ T, ∀ y ∈ T, ∀ r > 0, dist x y ≤ r → ∫⁻ a, .ofReal (exp ((Y x a - Y y a) ^ 2 / (M * r) ^ 2)) ∂μ ≤ 2)
    {x : E} (hx : x ∈ T) {ρ B : ℝ} (hρ : 0 < ρ) (hT : ∀ t ∈ T, dist t x ≤ ρ) (hB : ∀ t ∈ T, Ψ t ρ ≤ B) :
    ∫⁻ a, .ofReal (⨆ p : T × T, |Y p.1 a - Y p.2 a|) ∂μ ≤ .ofReal (M * (2 * B + 4 * ρ)) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ s ∈ T, ∀ t ∈ T, dist s t ≤ ρ / 2 ^ n → s = t := by
    refine Filter.Eventually.exists (f := Filter.atTop) ?_
    simp only [Filter.eventually_all_finset]
    intro s _ t _
    by_cases h : s = t
    · simp [h]
    filter_upwards [(tendsto_const_nhds (x := ρ)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      |>.eventually_lt_const (dist_pos.2 h)] with n far near using absurd near far.not_ge
  obtain ⟨W, W_meas, W_nonneg, W_mean, W_bound⟩ := chain hΨ h0 hM hm hY n x hx ρ hρ hn
  have hB0 : 0 ≤ B := (h0 x hx ρ hρ).trans (hB x hx)
  have deviation (a t) (ht : t ∈ T) : |Y t a - Y x a| ≤ M * B + M * ρ * (1 + W a) := by
    have : √(log (1 + W a)) ≤ (1 + W a) / 2 := by
      logs [W_nonneg a, sq_nonneg (W a - 1), log (1 + W a) ≤ ((1 + W a) / 2) ^ 2]
    have scaled := mul_le_mul_of_nonneg_left this (mul_pos hM hρ).le
    linarith [W_bound a t ht (hT t ht), mul_le_mul_of_nonneg_left (hB t ht) hM.le]
  have : Nonempty T := ⟨x, hx⟩
  calc _ ≤ ∫⁻ a, .ofReal (M * (2 * B + 2 * ρ)) + .ofReal (M * (2 * ρ)) * .ofReal (W a) ∂μ := lintegral_mono fun a => by
        have := W_nonneg a
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal (ciSup_le fun p => ?_)
        linarith [deviation a _ p.1.2, deviation a _ p.2.2, abs_sub_le (Y p.1 a) (Y x a) (Y p.2 a),
          abs_sub_comm (Y x a) (Y p.2 a)]
    _ ≤ .ofReal (M * (2 * B + 2 * ρ)) + .ofReal (M * (2 * ρ)) * 1 := by
        rw [lintegral_add_left measurable_const, lintegral_const_mul _ W_meas.ennreal_ofReal]
        simpa using mul_le_mul_right W_mean _
    _ = _ := by
        rw [mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end QL.Chaining

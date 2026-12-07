/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Tail/Count.lean — the zero-count sum in the proof of [prop:tail] (the paper §4.2).


Paper, verbatim: "It remains to bound ∑_{γ∉I'} m_ρ D⁻³ (zeros counted with multiplicity).
Zeros with γ > 2T+D₀: grouping them into γ ∈ (2T+D₀+j, 2T+D₀+j+1], j ≥ 0, this part is at
most ∑_{j≥0} A₀ log(2T+D₀+j+4)(D₀+j)⁻³ ≤ (3/2)A₀ log(4T) D₀⁻² for T large (split at j = T
and use D₀ ≥ 2). Zeros with 0 < γ < T−D₀ contribute likewise at most (3/2)A₀ log(4T)D₀⁻²,
and zeros with γ ≤ 0 have D ≥ T and contribute at most ∑_{j≥0} A₀ log(j+4)(T+j)⁻³
≪ T⁻² log T. Altogether ∑_{γ∉I'} m_ρ D⁻³ ≤ 4A₀ log(4T) D₀⁻² for T ≥ T₀."

We prove the bound for every FINITE sub-family of tail zeros (which yields both the
summability and the bound for the full series downstream), with the explicit absolute
threshold T₀ of Zeta23/Tail/Basic.lean. Only the final constant 4 is load-bearing (it is
the 4 in θ₀); we do not follow the paper's intermediate 3/2 + 3/2 + o(1) split. Our
grouping: unit windows indexed by the integer distance j from the nearer endpoint of
I = [T,2T] (lower side: T−j−1 < γ ≤ T−j, which also covers ALL γ ≤ 0; upper side:
2T+j < γ ≤ 2T+j+1), each window weighted by max(D₀, j)⁻³ and counted by the two-sided
local count ≤ A₀ log(2T+4+j); integrals are replaced by telescoping sums.
-/
import Zeta23.Tail.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section

open Finset Real

namespace Zeta23
namespace Tail

/-! #### Telescoping sums replacing ∫ x⁻³ and ∫ x⁻² (via `Tail.sum_inv_affine_pow_le`) -/

/-- ∑_{i<n} (D + i)⁻³ ≤ D⁻³ + D⁻²/2 for D > 0 (any n). -/
lemma sum_inv_pow_three_le {D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∑ i ∈ range n, ((D + i) ^ 3)⁻¹ ≤ (D ^ 3)⁻¹ + (D ^ 2)⁻¹ / 2 := by
  simpa using sum_inv_affine_pow_le (p := 2) (by norm_num) hD one_pos n

/-- ∑_{i<n} (D + i)⁻² ≤ D⁻² + D⁻¹ for D > 0 (any n). -/
lemma sum_inv_pow_two_le {D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∑ i ∈ range n, ((D + i) ^ 2)⁻¹ ≤ (D ^ 2)⁻¹ + D⁻¹ := by
  simpa using sum_inv_affine_pow_le (p := 1) le_rfl hD one_pos n

/-- log(B + j) ≤ log B + j/B. -/
lemma log_add_le_log_add_div {B j : ℝ} (hB : 0 < B) (hj : 0 ≤ j) :
    Real.log (B + j) ≤ Real.log B + j / B := by
  rw [show B + j = B * (1 + j / B) by field_simp, Real.log_mul hB.ne' (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + j / B by positivity)]

/-! #### Summing the window weights -/

/-- The window weights: for a finite set F of window indices j with j + 1 ≥ D₀ (D₀ ≥ 2),
∑_{j∈F} max(D₀,j)⁻³ · log(B + j) ≤ (2D₀⁻³ + D₀⁻²/2)·log B + (2D₀⁻² + D₀⁻¹)/B. -/
lemma sum_window_weights_le (F : Finset ℕ) {B D₀ : ℝ} (hB : 1 ≤ B) (hD₀ : 2 ≤ D₀)
    (hF : ∀ j ∈ F, D₀ ≤ (j : ℝ) + 1) :
    ∑ j ∈ F, ((max D₀ j) ^ 3)⁻¹ * Real.log (B + j)
      ≤ (2 * (D₀ ^ 3)⁻¹ + (D₀ ^ 2)⁻¹ / 2) * Real.log B + (2 * (D₀ ^ 2)⁻¹ + D₀⁻¹) / B := by
  have hB0 : 0 < B := by linarith
  have hD0 : 0 < D₀ := by linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  set g : ℕ → ℝ := fun j => ((max D₀ j) ^ 3)⁻¹ * Real.log (B + j) with hg
  set J₀ : ℕ := ⌈D₀⌉₊ - 1
  have hJ₀succ : J₀ + 1 = ⌈D₀⌉₊ := Nat.sub_add_cancel (Nat.one_le_ceil_iff.mpr (by linarith))
  have hJ₀le : (J₀ : ℝ) ≤ D₀ := by
    have h1 : (J₀ : ℝ) + 1 = ⌈D₀⌉₊ := by exact_mod_cast hJ₀succ
    linarith [Nat.ceil_lt_add_one hD0.le]
  set N : ℕ := F.sup id + 1
  have hsub : F ⊆ Finset.Ico J₀ N := fun j hj => Finset.mem_Ico.mpr
    ⟨by have : ⌈D₀⌉₊ ≤ j + 1 := Nat.ceil_le.mpr (by exact_mod_cast hF j hj); omega,
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩
  calc ∑ j ∈ F, g j
      ≤ ∑ j ∈ Finset.Ico J₀ N, g j := sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
        mul_nonneg (by positivity) (Real.log_nonneg (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]))
    _ = ∑ i ∈ range (N - J₀), g (J₀ + i) := Finset.sum_Ico_eq_sum_range _ _ _
    _ ≤ _ := ?_
  rcases Nat.eq_zero_or_eq_succ_pred (N - J₀) with h0 | hsucc
  · rw [h0, sum_range_zero]; positivity
  set n := (N - J₀).pred
  rw [hsucc, sum_range_succ']
  have hfirst : g (J₀ + 0) ≤ (D₀ ^ 3)⁻¹ * Real.log B + (D₀ ^ 2)⁻¹ / B := by
    simp only [hg, add_zero, max_eq_left hJ₀le]
    have hl : Real.log (B + J₀) ≤ Real.log B + D₀ / B :=
      (log_add_le_log_add_div hB0 (Nat.cast_nonneg _)).trans (by gcongr)
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by field_simp)
  have hrest : ∀ i ∈ range n, g (J₀ + (i + 1))
      ≤ ((D₀ + i) ^ 3)⁻¹ * Real.log B + ((D₀ + i) ^ 2)⁻¹ / B := fun i _ => by
    simp only [hg]
    set j : ℝ := ((J₀ + (i + 1) : ℕ) : ℝ)
    have hji : D₀ + i ≤ j := by
      have : J₀ + (i + 1) = ⌈D₀⌉₊ + i := by omega
      rw [show j = ((⌈D₀⌉₊ + i : ℕ) : ℝ) by rw [← this]]; push_cast; linarith [Nat.le_ceil D₀]
    have hDi : 0 < D₀ + i := by positivity
    have hjpos : 0 < j := hDi.trans_le hji
    rw [max_eq_right (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])]
    calc (j ^ 3)⁻¹ * Real.log (B + j) ≤ (j ^ 3)⁻¹ * (Real.log B + j / B) :=
          mul_le_mul_of_nonneg_left (log_add_le_log_add_div hB0 hjpos.le) (by positivity)
      _ = (j ^ 3)⁻¹ * Real.log B + (j ^ 2)⁻¹ / B := by field_simp
      _ ≤ ((D₀ + i) ^ 3)⁻¹ * Real.log B + ((D₀ + i) ^ 2)⁻¹ / B := by gcongr
  calc ∑ i ∈ range n, g (J₀ + (i + 1)) + g (J₀ + 0)
      ≤ ∑ i ∈ range n, (((D₀ + i) ^ 3)⁻¹ * Real.log B + ((D₀ + i) ^ 2)⁻¹ / B)
        + ((D₀ ^ 3)⁻¹ * Real.log B + (D₀ ^ 2)⁻¹ / B) := add_le_add (sum_le_sum hrest) hfirst
    _ = (∑ i ∈ range n, ((D₀ + i) ^ 3)⁻¹) * Real.log B + (∑ i ∈ range n, ((D₀ + i) ^ 2)⁻¹) / B
        + ((D₀ ^ 3)⁻¹ * Real.log B + (D₀ ^ 2)⁻¹ / B) := by rw [sum_add_distrib, sum_mul, sum_div]
    _ ≤ ((D₀ ^ 3)⁻¹ + (D₀ ^ 2)⁻¹ / 2) * Real.log B + ((D₀ ^ 2)⁻¹ + D₀⁻¹) / B
        + ((D₀ ^ 3)⁻¹ * Real.log B + (D₀ ^ 2)⁻¹ / B) := by
          gcongr; exacts [sum_inv_pow_three_le hD0 n, sum_inv_pow_two_le hD0 n]
    _ = _ := by ring

/-! #### One side of the tail, abstractly -/

/-- One side of the tail: zeros at (signed) distance x_ρ ≥ D₀ beyond an endpoint of I,
grouped by an integer key with key ≤ x ≤ key + 1, each group counted by A₀ log(B + key). -/
lemma one_side_sum_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (m : ι → ℕ) (key : ι → ℕ)
    {A₀ B D₀ : ℝ} (hA₀ : 0 ≤ A₀) (hB : 1 ≤ B) (hD₀ : 2 ≤ D₀)
    (hx : ∀ ρ ∈ s, D₀ ≤ x ρ) (hkey_le : ∀ ρ ∈ s, (key ρ : ℝ) ≤ x ρ)
    (hkey_ge : ∀ ρ ∈ s, x ρ ≤ key ρ + 1)
    (hcount : ∀ j : ℕ, ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) ≤ A₀ * Real.log (B + j)) :
    ∑ ρ ∈ s, (m ρ : ℝ) * ((x ρ) ^ 3)⁻¹
      ≤ A₀ * ((2 * (D₀ ^ 3)⁻¹ + (D₀ ^ 2)⁻¹ / 2) * Real.log B
          + (2 * (D₀ ^ 2)⁻¹ + D₀⁻¹) / B) := by
  have hD0 : 0 < D₀ := by linarith
  rw [← sum_fiberwise_of_maps_to (g := key) (t := s.image key) (fun ρ hρ => mem_image_of_mem key hρ)]
  have hfiber : ∀ j ∈ s.image key,
      ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) * ((x ρ) ^ 3)⁻¹
        ≤ A₀ * (((max D₀ j) ^ 3)⁻¹ * Real.log (B + j)) := fun j _ => by
    have hM : 0 < max D₀ (j : ℝ) := lt_max_of_lt_left hD0
    calc ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) * ((x ρ) ^ 3)⁻¹
        ≤ ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) * ((max D₀ j) ^ 3)⁻¹ :=
          sum_le_sum fun ρ hρ => by
            obtain ⟨hρs, hρj⟩ := mem_filter.mp hρ
            exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hM 3)
              (pow_le_pow_left₀ hM.le (max_le (hx ρ hρs) (hρj ▸ hkey_le ρ hρs)) 3)) (Nat.cast_nonneg _)
      _ = ((max D₀ j) ^ 3)⁻¹ * ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) := by rw [← sum_mul, mul_comm]
      _ ≤ ((max D₀ j) ^ 3)⁻¹ * (A₀ * Real.log (B + j)) := mul_le_mul_of_nonneg_left (hcount j) (by positivity)
      _ = _ := by ring
  refine (sum_le_sum hfiber).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_window_weights_le _ hB hD₀ fun j hj => by
    obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp hj; exact (hx ρ hρ).trans (hkey_ge ρ hρ)) hA₀

/-! #### Numerics at T ≥ T₀ -/

private lemma seventeen_le_sqrt {T : ℝ} (hT : T₀ ≤ T) : 17 ≤ Real.sqrt T := by
  have hT' : (300 : ℝ) ≤ T := hT
  rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith

lemma one_le_log_four_mul {T : ℝ} (hT : T₀ ≤ T) : 1 ≤ Real.log (4 * T) := by
  have hT' : (300 : ℝ) ≤ T := hT
  rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]

/-- The window-weight total, doubled (two sides), is ≤ 4 log(4T)/T for T ≥ T₀. -/
lemma two_sides_numeric {T : ℝ} (hT : T₀ ≤ T) :
    2 * ((2 * (Real.sqrt T ^ 3)⁻¹ + (Real.sqrt T ^ 2)⁻¹ / 2) * Real.log (2 * T + 4)
          + (2 * (Real.sqrt T ^ 2)⁻¹ + (Real.sqrt T)⁻¹) / (2 * T + 4))
      ≤ 4 * Real.log (4 * T) / T := by
  have hT' : (300 : ℝ) ≤ T := hT
  set u := Real.sqrt T; set ℓ := Real.log (4 * T)
  have hu2 : u ^ 2 = T := Real.sq_sqrt (by linarith)
  have hu17 : 17 ≤ u := seventeen_le_sqrt hT
  have hℓ' : Real.log (2 * u ^ 2 + 4) ≤ ℓ := by rw [hu2]; exact Real.log_le_log (by linarith) (by linarith)
  rw [← hu2]
  have step1 := mul_le_mul_of_nonneg_left hℓ' (show 0 ≤ 2 * (u ^ 3)⁻¹ + (u ^ 2)⁻¹ / 2 by positivity)
  have step2 : (2 * (u ^ 2)⁻¹ + u⁻¹) / (2 * u ^ 2 + 4) ≤ (2 * (u ^ 2)⁻¹ + u⁻¹) / (2 * u ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have step3 : 0 ≤ 4 * ℓ / u ^ 2
      - 2 * ((2 * (u ^ 3)⁻¹ + (u ^ 2)⁻¹ / 2) * ℓ + (2 * (u ^ 2)⁻¹ + u⁻¹) / (2 * u ^ 2)) := by
    have hu0 : 0 < u := by linarith
    rw [show 4 * ℓ / u ^ 2 - 2 * ((2 * (u ^ 3)⁻¹ + (u ^ 2)⁻¹ / 2) * ℓ + (2 * (u ^ 2)⁻¹ + u⁻¹) / (2 * u ^ 2))
        = (ℓ * (3 * u ^ 2 - 4 * u) - 2 - u) / u ^ 4 by field_simp; ring]
    exact div_nonneg (by nlinarith [mul_le_mul_of_nonneg_right (one_le_log_four_mul hT : 1 ≤ ℓ) (show 0 ≤ 3 * u ^ 2 - 4 * u by nlinarith)]) (by positivity)
  linarith

/-! #### The zero-count sum -/

private lemma mem_lower_window {T x : ℝ} {j : ℕ} (hx : x ≤ T) (hj : ⌊T - x⌋₊ = j) :
    T - j - 1 < x ∧ x ≤ T - j - 1 + 1 := by
  have := (Nat.floor_eq_iff (by linarith)).mp hj
  constructor <;> linarith [this.1, this.2]

private lemma mem_upper_window {T x : ℝ} {j : ℕ} (hx : 2 * T < x) (hj : ⌈x - 2 * T⌉₊ - 1 = j) :
    2 * T + j < x ∧ x ≤ 2 * T + j + 1 := by
  have h1 : 1 ≤ ⌈x - 2 * T⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  have := (Nat.ceil_eq_iff (Nat.succ_ne_zero j)).mp (by omega : ⌈x - 2 * T⌉₊ = j + 1)
  push_cast at this; constructor <;> linarith [this.1, this.2]

/-- **Zero-count sum** (proof of [prop:tail]). For T ≥ T₀ and every finite set s of tail
zeros (γ_ρ ∉ I'), ∑_{ρ∈s} m_ρ · dist(γ_ρ, I)⁻³ ≤ 4 A₀ log(4T) / D₀², with D₀² = T. -/
theorem tail_count_sum_le {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ} {A₀ T : ℝ}
    (hN : LocalCount γ m A₀) (hT : T₀ ≤ T) (s : Finset ι) (hs : ∀ ρ ∈ s, InTail T (γ ρ)) :
    ∑ ρ ∈ s, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹ ≤ 4 * A₀ * Real.log (4 * T) / T := by
  classical
  have hT' : (300 : ℝ) ≤ T := hT; have hA₀ : 0 ≤ A₀ := hN.A₀_pos.le
  set D₀ := Real.sqrt T; set B : ℝ := 2 * T + 4 with hBdef
  have hD₀ : 17 ≤ D₀ := seventeen_le_sqrt hT
  set W : ℝ := (2 * (D₀ ^ 3)⁻¹ + (D₀ ^ 2)⁻¹ / 2) * Real.log B + (2 * (D₀ ^ 2)⁻¹ + D₀⁻¹) / B
  set slo := s.filter (fun ρ => γ ρ ≤ T - D₀); set shi := s.filter (fun ρ => ¬ γ ρ ≤ T - D₀)
  have hshi_mem : ∀ ρ ∈ shi, 2 * T + D₀ < γ ρ := fun ρ hρ =>
    (hs ρ (mem_filter.mp hρ).1).resolve_left (mem_filter.mp hρ).2
  have hlogmono : ∀ (t : ℝ) (j : ℕ), |t| + 3 ≤ B + j →
      A₀ * Real.log (|t| + 3) ≤ A₀ * Real.log (B + j) := fun t j h =>
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h) hA₀
  have hlo : ∑ ρ ∈ slo, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹ ≤ A₀ * W := by
    have hmem : ∀ ρ ∈ slo, γ ρ ≤ T - D₀ := fun ρ hρ => (mem_filter.mp hρ).2
    rw [sum_congr rfl fun ρ hρ => congrArg (fun x => (m ρ : ℝ) * (x ^ 3)⁻¹)
      (distI_of_le (by linarith) (by linarith [hmem ρ hρ]))]
    refine one_side_sum_le slo (fun ρ => T - γ ρ) m (fun ρ => ⌊T - γ ρ⌋₊) hA₀ (by linarith) (by linarith)
      (fun ρ hρ => by linarith [hmem ρ hρ]) (fun ρ hρ => Nat.floor_le (by linarith [hmem ρ hρ]))
      (fun ρ _ => (Nat.lt_floor_add_one _).le) (fun j => (hN.window (T - j - 1) _ fun ρ hρ =>
        mem_lower_window (by linarith [hmem ρ (mem_filter.mp hρ).1]) (mem_filter.mp hρ).2).trans (hlogmono _ _ ?_))
    have : |T - j - 1| ≤ T + j + 1 := abs_le.mpr ⟨by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)], by linarith⟩
    rw [hBdef]; linarith
  have hhi : ∑ ρ ∈ shi, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹ ≤ A₀ * W := by
    rw [sum_congr rfl fun ρ hρ => congrArg (fun x => (m ρ : ℝ) * (x ^ 3)⁻¹)
      (distI_of_ge (by linarith) (by linarith [hshi_mem ρ hρ]))]
    have hcast : ∀ ρ ∈ shi, (((⌈γ ρ - 2 * T⌉₊ - 1 : ℕ) : ℝ)) = ⌈γ ρ - 2 * T⌉₊ - 1 := fun ρ hρ => by
      rw [Nat.cast_sub (Nat.one_le_ceil_iff.mpr (by linarith [hshi_mem ρ hρ]))]; simp
    refine one_side_sum_le shi (fun ρ => γ ρ - 2 * T) m (fun ρ => ⌈γ ρ - 2 * T⌉₊ - 1) hA₀ (by linarith) (by linarith)
      (fun ρ hρ => by linarith [hshi_mem ρ hρ])
      (fun ρ hρ => by rw [hcast ρ hρ]; linarith [Nat.ceil_lt_add_one (show 0 ≤ γ ρ - 2 * T by linarith [hshi_mem ρ hρ])])
      (fun ρ hρ => by rw [hcast ρ hρ]; linarith [Nat.le_ceil (γ ρ - 2 * T)])
      (fun j => (hN.window (2 * T + j) _ fun ρ hρ =>
        mem_upper_window (by linarith [hshi_mem ρ (mem_filter.mp hρ).1]) (mem_filter.mp hρ).2).trans
        (hlogmono _ _ (by rw [abs_of_nonneg (by positivity), hBdef]; linarith)))
  rw [← sum_filter_add_sum_filter_not s (fun ρ => γ ρ ≤ T - D₀)]
  exact ((add_le_add hlo hhi).trans_eq (by ring : A₀ * W + A₀ * W = A₀ * (2 * W))).trans
    ((mul_le_mul_of_nonneg_left (two_sides_numeric hT) hA₀).trans_eq (by ring))

/-! #### The boundary count N(I' ∖ I) -/

/-- Counting by unit windows: if every zero of s falls in one of K windows (key < K) and each
window holds total multiplicity ≤ C, then ∑_s m ≤ K·C. -/
lemma sum_mult_le_of_windows {ι : Type*} (s : Finset ι) (m : ι → ℕ) (key : ι → ℕ) (K : ℕ)
    {C : ℝ} (hkey : ∀ ρ ∈ s, key ρ < K)
    (hcount : ∀ j < K, ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) ≤ C) :
    ∑ ρ ∈ s, (m ρ : ℝ) ≤ K * C := by
  rw [← sum_fiberwise_of_maps_to (g := key) (t := range K) (fun ρ hρ => mem_range.mpr (hkey ρ hρ))]
  exact (sum_le_sum fun j hj => hcount j (mem_range.mp hj)).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])

/-- **Boundary count** N(I' ∖ I) = N(T−D₀, T] + N(2T, 2T+D₀] ≪ D₀·l (used in
[prop:zeroside], [prop:zeroside-rank]: "N(I'∖I) ≪ D₀ l by N(t+1)−N(t) ≤ A₀ log(t+3)").
Explicit form: for T ≥ T₀ and every finite set s of zeros with
γ_ρ ∈ (T−√T, T] ∪ (2T, 2T+√T], ∑_{ρ∈s} m_ρ ≤ 3 · A₀ · √T · log(4T)
(and log(4T) ≤ 2 log(T/2π) = 2l for T ≥ T₀, see log_four_mul_le_two_mul_l). -/
theorem boundary_count_le {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ} {A₀ T : ℝ}
    (hN : LocalCount γ m A₀) (hT : T₀ ≤ T) (s : Finset ι)
    (hs : ∀ ρ ∈ s, (T - Real.sqrt T < γ ρ ∧ γ ρ ≤ T)
      ∨ (2 * T < γ ρ ∧ γ ρ ≤ 2 * T + Real.sqrt T)) :
    ∑ ρ ∈ s, (m ρ : ℝ) ≤ 3 * A₀ * Real.sqrt T * Real.log (4 * T) := by
  classical
  have hT' : (300 : ℝ) ≤ T := hT; have hA₀ : 0 ≤ A₀ := hN.A₀_pos.le
  set D₀ := Real.sqrt T; set K : ℕ := ⌈D₀⌉₊; set C : ℝ := A₀ * Real.log (4 * T)
  have hD₀ : 17 ≤ D₀ := seventeen_le_sqrt hT
  have hD₀leT : D₀ + 4 ≤ T := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ T by linarith)]
  have hKlt : (K : ℝ) < D₀ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hKge : D₀ ≤ K := Nat.le_ceil D₀
  have hC : 0 ≤ C := mul_nonneg hA₀ (by linarith [one_le_log_four_mul hT])
  have hlogmono : ∀ (t : ℝ), |t| + 3 ≤ 4 * T → A₀ * Real.log (|t| + 3) ≤ C := fun t h =>
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h) hA₀
  set slo := s.filter (fun ρ => γ ρ ≤ T); set shi := s.filter (fun ρ => ¬ γ ρ ≤ T)
  have hlo_mem : ∀ ρ ∈ slo, T - D₀ < γ ρ ∧ γ ρ ≤ T := fun ρ hρ =>
    (hs ρ (mem_filter.mp hρ).1).resolve_right fun h => by linarith [(mem_filter.mp hρ).2, h.1]
  have hhi_mem : ∀ ρ ∈ shi, 2 * T < γ ρ ∧ γ ρ ≤ 2 * T + D₀ := fun ρ hρ =>
    (hs ρ (mem_filter.mp hρ).1).resolve_left fun h => (mem_filter.mp hρ).2 h.2
  have hlo : ∑ ρ ∈ slo, (m ρ : ℝ) ≤ K * C :=
    sum_mult_le_of_windows slo m (fun ρ => ⌊T - γ ρ⌋₊) K
      (fun ρ hρ => by
        have h := hlo_mem ρ hρ
        exact_mod_cast lt_of_le_of_lt (Nat.floor_le (by linarith [h.2])) (by linarith [h.1] : T - γ ρ < K))
      (fun j hj => (hN.window (T - j - 1) _ fun ρ hρ =>
        mem_lower_window (hlo_mem ρ (mem_filter.mp hρ).1).2 (mem_filter.mp hρ).2).trans (hlogmono _ (by
          have hj' : (j : ℝ) < D₀ + 1 := lt_of_lt_of_le (by exact_mod_cast hj) hKlt.le
          rw [abs_of_nonneg (by linarith)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])))
  have hhi : ∑ ρ ∈ shi, (m ρ : ℝ) ≤ K * C :=
    sum_mult_le_of_windows shi m (fun ρ => ⌈γ ρ - 2 * T⌉₊ - 1) K
      (fun ρ hρ => by
        have h := hhi_mem ρ hρ
        have h1 : 1 ≤ ⌈γ ρ - 2 * T⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith [h.1])
        have h2 : ⌈γ ρ - 2 * T⌉₊ ≤ K := Nat.ceil_mono (by linarith [h.2])
        omega)
      (fun j hj => (hN.window (2 * T + j) _ fun ρ hρ =>
        mem_upper_window (hhi_mem ρ (mem_filter.mp hρ).1).1 (mem_filter.mp hρ).2).trans (hlogmono _ (by
          have hj' : (j : ℝ) < D₀ + 1 := lt_of_lt_of_le (by exact_mod_cast hj) hKlt.le
          rw [abs_of_nonneg (by positivity)]; linarith)))
  rw [← sum_filter_add_sum_filter_not s (fun ρ => γ ρ ≤ T)]
  linarith [hlo, hhi, mul_le_mul_of_nonneg_right hKlt.le hC,
    mul_le_mul_of_nonneg_right (show 2 * (D₀ + 1) ≤ 3 * D₀ by linarith) hC,
    show 3 * D₀ * C = 3 * A₀ * D₀ * Real.log (4 * T) by dsimp [C]; ring]

end Tail
end Zeta23

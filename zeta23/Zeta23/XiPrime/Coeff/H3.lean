/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/Coeff/H3.lean — (H3) assembled  [XF′ Lemma 7.1].

  ∀ ε > 0 ∃ T₀ ∀ T ≥ T₀ ∀ y ∈ [0, l(T)]:  | Σ_{N≤e^y} ‖C(N;Λ⋆(T))‖²/N − l(T)²·∫₀^{y/l} D₁ | ≤ ε·l(T)²
from Coeff/DiagLaw (partition; remainder bound; layers ω = k ≥ 2), Coeff/LayerOne (layer ω = 1),
Coeff/Tail, Certificate/D1, and Coeff/MainTerm.
-/
import Zeta23.XiPrime.Coeff.LayerOne
import Zeta23.XiPrime.Certificate.D1

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Omega ArithmeticFunction.omega
open Finset Real Filter

noncomputable section

namespace Zeta23
namespace XiPrime

/-- d_{j+2} is the (j+1)-st integrated D₁ coefficient:  dcoef (j+2) = D1coeff (j+1)/(2(j+1)+4). -/
lemma dcoef_eq_D1coeff (j : ℕ) : dcoef (j + 2) = D1coeff (j + 1) / (2 * ((j + 1 : ℕ) : ℝ) + 4) := by
  simp only [dcoef, D1coeff]
  rw [show j + 2 - 1 = j + 1 by omega, show 2 * (j + 1) + 2 = 2 * (j + 2) by ring]
  have h1 : ((j + 1).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((2 * (j + 2)).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private lemma H3_mainTerm_eq (K' : ℕ) (L s : ℝ) :
    L ^ 2 * ∫ u in (0:ℝ)..s, D1trunc (K' + 1) u
      = L ^ 2 * (s ^ 2 / 2 - 4 * s ^ 3 / 3 + s ^ 4)
        + ∑ i ∈ range K', L ^ 2 * (dcoef (i + 2) * s ^ (2 * (i + 2) + 2)) := by
  rw [integral_D1trunc, sum_range_succ', D1coeff_zero, ← mul_sum]
  rw [show (4:ℝ) * s ^ (2 * 0 + 4) / (2 * (0:ℕ) + 4) = s ^ 4 by norm_num]
  have hterm : ∀ i ∈ range K', D1coeff (i + 1) * s ^ (2 * (i + 1) + 4) / (2 * ((i + 1 : ℕ) : ℝ) + 4)
      = dcoef (i + 2) * s ^ (2 * (i + 2) + 2) := fun i _ => by
    rw [dcoef_eq_D1coeff, show 2 * (i + 1) + 4 = 2 * (i + 2) + 2 by ring]; ring
  rw [sum_congr rfl hterm]; ring

private lemma H3_bPart_fin_le {K : ℕ} {Cn : ℕ → ℝ} (hCn0 : ∀ i, 0 ≤ Cn i)
    {L y x : ℝ} (hL2 : 2 ≤ L) (hy : 0 ≤ y) (hyl : y ≤ L) (hx0 : 0 ≤ x) (hx2 : x ≤ 2 / L) :
    2 * y ^ 2 * ∑ i ∈ range K, 2 ^ (i + 1) * x ^ (2 * (i + 1)) * y ^ (i + 1) * (Cn i * (1 + y) ^ i)
      ≤ 2 * (∑ i ∈ range K, 2 ^ (i + 1) * 2 ^ i * 4 ^ (i + 1) * Cn i) * L := by
  have hL0 : 0 < L := by linarith
  have hy1 : 1 + y ≤ 2 * L := by linarith
  have hy1' : 0 ≤ 1 + y := by linarith
  have hxsq : x ^ 2 ≤ 4 / L ^ 2 := (pow_le_pow_left₀ hx0 hx2 2).trans_eq (by rw [div_pow]; norm_num)
  rw [mul_sum, mul_sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hxpow : x ^ (2 * (i + 1)) ≤ (4 / L ^ 2) ^ (i + 1) := by rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg x) hxsq _
  have hkey : (4 / L ^ 2) ^ (i + 1) * (L ^ (i + 1 + 2) * (2 * L) ^ i) = 2 ^ i * 4 ^ (i + 1) * L := by
    rw [show L ^ (i + 1 + 2) * (2 * L) ^ i = 2 ^ i * ((L ^ 2) ^ (i + 1) * L) by rw [mul_pow, ← pow_mul]; ring, div_pow]
    have : (L ^ 2) ^ (i + 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hL0.ne')
    field_simp
  have hCi := hCn0 i
  calc 2 * y ^ 2 * (2 ^ (i + 1) * x ^ (2 * (i + 1)) * y ^ (i + 1) * (Cn i * (1 + y) ^ i))
      = 2 * 2 ^ (i + 1) * Cn i * (x ^ (2 * (i + 1)) * (y ^ (i + 1 + 2) * (1 + y) ^ i)) := by ring
    _ ≤ 2 * 2 ^ (i + 1) * Cn i * ((4 / L ^ 2) ^ (i + 1) * (L ^ (i + 1 + 2) * (2 * L) ^ i)) := by gcongr
    _ = 2 * (2 ^ (i + 1) * 2 ^ i * 4 ^ (i + 1) * Cn i) * L := by rw [hkey]; ring

private lemma H3_assemble {L CA CB ε : ℝ} (hCA0 : 0 ≤ CA) (hCdef0 : 0 ≤ Cdef)
    (hε : 0 < ε) (hL2 : 2 ≤ L) (hLCT : 2 * (2 * CA + 2 * Cdef + 2 * CB) / ε + 1 ≤ L) :
    CA * (1 + L) + 2 * Cdef + 2 * CB * L + (3 * ε / 8) * L ^ 2 ≤ ε * L ^ 2 := by
  have h3 : 2 * (2 * CA + 2 * Cdef + 2 * CB) ≤ L * ε := (div_le_iff₀ hε).mp (by linarith)
  nlinarith [mul_nonneg hCA0 (show 0 ≤ L - 1 by linarith), mul_nonneg hCdef0 (show 0 ≤ L - 1 by linarith),
    mul_le_mul_of_nonneg_right h3 (show 0 ≤ L by linarith), mul_nonneg hε.le (sq_nonneg L)]

/-- **(H3) the diagonal law** [XF′ Lemma 7.1] for a parameter family with Re Λ⋆ = l/2, |Im Λ⋆| ≤ 1. -/
theorem coeff_H3 (Λf : ℝ → ℂ) (hre : ∀ T, (Λf T).re = l T / 2) (him : ∀ T, |(Λf T).im| ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ y : ℝ, 0 ≤ y → y ≤ l T →
      |(∑ N ∈ Finset.Ioc 0 ⌊Real.exp y⌋₊, ‖xiCoeff (Λf T) N‖ ^ 2 / N)
          - l T ^ 2 * ∫ s in (0:ℝ)..(y / l T), D1 s| ≤ ε * l T ^ 2 := by
  intro ε hε
  -- (1) the two tails fix K
  obtain ⟨K₁, hK₁⟩ := Fmaj_tail_small (ε / 8) (by positivity)
  have hD := tendsto_D1coeff_tail
  rw [Metric.tendsto_atTop] at hD
  obtain ⟨K₂, hK₂⟩ := hD (ε / 8) (by positivity)
  set K' : ℕ := max K₁ K₂
  set K : ℕ := K' + 1 with hKdef
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hKK₁ : K₁ ≤ K := by have := le_max_left K₁ K₂; omega
  have hKK₂ : K₂ ≤ K := by have := le_max_right K₁ K₂; omega
  -- (2) per-layer constants
  obtain ⟨C1, hC1⟩ := sfPart_one_asymp
  choose Ck hCk using fun i : ℕ => sfPart_asymp (i + 2) (by omega)
  obtain ⟨Cn, hCn0, hCn⟩ := bPart_le K hK1
  set CA : ℝ := |C1| + ∑ i ∈ range K', |Ck i| with hCA
  set CB : ℝ := ∑ i ∈ range K, 2 ^ (i + 1) * 2 ^ i * 4 ^ (i + 1) * Cn i with hCB
  have hCA0 : 0 ≤ CA := by positivity
  have hCdef0 : (0:ℝ) ≤ Cdef := by unfold Cdef; norm_num
  -- (3) the threshold
  set l₀ : ℝ := max (64 * Real.exp 1 * KM + 2) (2 * (2 * CA + 2 * Cdef + 2 * CB) / ε + 1)
  refine ⟨2 * Real.pi * Real.exp l₀, fun T hT y hy hyl => ?_⟩
  have hl₀T : l₀ ≤ l T := l_ge_of_le hT
  set L : ℝ := l T
  set Λs : ℂ := Λf T
  have hL64 : 64 * Real.exp 1 * KM + 2 ≤ L := (le_max_left _ _).trans hl₀T
  have hLCT : 2 * (2 * CA + 2 * Cdef + 2 * CB) / ε + 1 ≤ L := (le_max_right _ _).trans hl₀T
  have hL2 : 2 ≤ L := by nlinarith [KM_nonneg, Real.exp_pos 1]
  have hL0 : 0 < L := by linarith
  have hnorm : L / 2 ≤ ‖Λs‖ := norm_param_ge hL2 (hre T) (him T)
  have hΛpos : 0 < ‖Λs‖ := by linarith
  have hbig : 32 * Real.exp 1 * KM ≤ ‖Λs‖ := by linarith
  set x : ℝ := ‖Λs‖⁻¹ with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ≤ 2 / L := by rw [hxdef, inv_le_comm₀ hΛpos (by positivity), inv_div]; linarith
  have hxy : x * y ≤ 4 := ((mul_le_mul hx2 hyl hy (by positivity)).trans_eq (by field_simp)).trans (by norm_num)
  have hxK : 32 * Real.exp 1 * KM * x ≤ 1 := by rw [hxdef, ← div_eq_mul_inv, div_le_one hΛpos]; exact hbig
  set s : ℝ := y / L
  have hD1tail : |(∫ u in (0:ℝ)..s, D1 u) - ∫ u in (0:ℝ)..s, D1trunc K u| ≤ ε / 8 :=
    (abs_integral_D1_sub_le K (div_nonneg hy hL0.le) ((div_le_one hL0).mpr hyl)).trans
      ((le_abs_self _).trans (by simpa [Real.dist_eq] using (hK₂ K hKK₂).le))
  have hE1 : |sfPart Λs 1 y - L ^ 2 * (s ^ 2 / 2 - 4 * s ^ 3 / 3 + s ^ 4)| ≤ |C1| * (1 + L) :=
    (hC1 L hL2 Λs (hre T) (him T) y hy hyl).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have hEk : |(∑ i ∈ range K', sfPart Λs (i + 2) y) - ∑ i ∈ range K', L ^ 2 * (dcoef (i + 2) * s ^ (2 * (i + 2) + 2))|
      ≤ (∑ i ∈ range K', |Ck i|) * (1 + L) := by
    rw [← sum_sub_distrib, sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (hCk i L hL2 Λs (hre T) (him T) y hy hyl).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)))
  have htail : ∑ i ∈ (range ⌊Real.exp y⌋₊).filter (fun i => K ≤ i),
      2 ^ (i + 1) * x ^ (2 * (i + 1)) * y ^ (i + 1) * Sdiv (Λ ^ (i + 1)) y ≤ ε / 8 :=
    (sum_le_sum_of_subset_of_nonneg (fun i hi => by rw [mem_filter] at hi ⊢; exact ⟨hi.1, hKK₁.trans hi.2⟩)
      fun i _ _ => mul_nonneg (by positivity) (Sdiv_nonneg (lamPow_nonneg _) _)).trans
      (hK₁ x y hx0 hy hxy hxK ⌊Real.exp y⌋₊)
  have hBle : bPart Λs K y ≤ 2 * Cdef + ε / 4 * L ^ 2 + 2 * CB * L := by
    have hy2 : y ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hy hyl 2
    calc bPart Λs K y ≤ _ := hCn Λs y hy hxy hbig
      _ = 2 * Cdef + 2 * y ^ 2 * (∑ i ∈ (range ⌊Real.exp y⌋₊).filter (fun i => K ≤ i),
            2 ^ (i + 1) * x ^ (2 * (i + 1)) * y ^ (i + 1) * Sdiv (Λ ^ (i + 1)) y)
          + 2 * y ^ 2 * ∑ i ∈ range K, 2 ^ (i + 1) * x ^ (2 * (i + 1)) * y ^ (i + 1) * (Cn i * (1 + y) ^ i) := by ring
      _ ≤ 2 * Cdef + 2 * L ^ 2 * (ε / 8) + 2 * CB * L :=
          add_le_add (add_le_add le_rfl (mul_le_mul (by linarith) htail
            (sum_nonneg fun i _ => mul_nonneg (by positivity) (Sdiv_nonneg (lamPow_nonneg _) _)) (by positivity)))
            (H3_bPart_fin_le hCn0 hL2 hy hyl hx0 hx2)
      _ = 2 * Cdef + ε / 4 * L ^ 2 + 2 * CB * L := by ring
  rw [show (∑ N ∈ Ioc 0 ⌊Real.exp y⌋₊, ‖xiCoeff Λs N‖ ^ 2 / N) - L ^ 2 * ∫ u in (0:ℝ)..s, D1 u
      = (sfPart Λs 1 y - L ^ 2 * (s ^ 2 / 2 - 4 * s ^ 3 / 3 + s ^ 4))
        + ((∑ i ∈ range K', sfPart Λs (i + 2) y) - ∑ i ∈ range K', L ^ 2 * (dcoef (i + 2) * s ^ (2 * (i + 2) + 2)))
        + bPart Λs K y - L ^ 2 * ((∫ u in (0:ℝ)..s, D1 u) - ∫ u in (0:ℝ)..s, D1trunc K u) by
    rw [diag_split Λs K y, hKdef, sum_range_succ', sum_range_succ', sfPart_zero, add_zero, mul_sub, H3_mainTerm_eq K' L s]; ring]
  calc _ ≤ |(sfPart Λs 1 y - L ^ 2 * (s ^ 2 / 2 - 4 * s ^ 3 / 3 + s ^ 4))
          + ((∑ i ∈ range K', sfPart Λs (i + 2) y) - ∑ i ∈ range K', L ^ 2 * (dcoef (i + 2) * s ^ (2 * (i + 2) + 2)))|
        + |bPart Λs K y| + |L ^ 2 * ((∫ u in (0:ℝ)..s, D1 u) - ∫ u in (0:ℝ)..s, D1trunc K u)| := abs_sub_le_of_three _ _ _
    _ ≤ (|C1| * (1 + L) + (∑ i ∈ range K', |Ck i|) * (1 + L))
        + (2 * Cdef + ε / 4 * L ^ 2 + 2 * CB * L) + L ^ 2 * (ε / 8) :=
      add_le_add (add_le_add ((abs_add_le _ _).trans (add_le_add hE1 hEk))
        (by rw [abs_of_nonneg (bPart_nonneg Λs K y)]; exact hBle))
        (by rw [abs_mul, abs_of_nonneg (sq_nonneg L)]; exact mul_le_mul_of_nonneg_left hD1tail (sq_nonneg L))
    _ = CA * (1 + L) + 2 * Cdef + 2 * CB * L + (3 * ε / 8) * L ^ 2 := by rw [hCA]; ring
    _ ≤ ε * L ^ 2 := H3_assemble hCA0 hCdef0 hε hL2 hLCT

end XiPrime
end Zeta23

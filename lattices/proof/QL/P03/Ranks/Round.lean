/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Ranks.Boxes
public import QL.P03.Sivp.Count
import QL.Close.Short.FP
import QL.P03.Invert.End
import QL.P03.Quick
import QL.Num.Logs.Basic
import QL.Quantum.Built.Universal.Unitary

/-! # Paper 3, Lemma 20.3: the composition of Theorems B and C -/

public section

namespace QL.P03

open QL.Common Real

/-! ## Integers below an approximated number -/

section
variable (y : ℝ) [HasApp y] (j : ℕ) (s : ℚ)

theorem sub_le_floor_app : y - 2⁻¹ ^ j - s - 1 ≤ ⌊app y j - s⌋₊ := by
  have floor_gt : ((app y j - s : ℚ) : ℝ) < ⌊app y j - s⌋₊ + 1 := Rat.cast_lt_natFloor_add_one _
  push_cast at floor_gt
  linarith [(abs_le.1 (app_spec y j)).1]

variable {y j s} in
theorem floor_app_le {z : ℝ} (hz : 0 ≤ z) (h : y + 2⁻¹ ^ j - s ≤ z) : ⌊app y j - s⌋₊ ≤ z := by
  rcases le_total 0 (app y j - s) with nonneg | nonpos
  · have floor_le : (⌊app y j - s⌋₊ : ℝ) ≤ (app y j - s : ℚ) := mod_cast Nat.floor_le nonneg
    push_cast at floor_le
    linarith [(abs_le.1 (app_spec y j)).2]
  · rwa [Nat.floor_of_nonpos nonpos, Nat.cast_zero]

end

/-! ## The range of Theorem B -/

/-- PAPER. P03 Section 14: `α q ≥ Q` is equivalent to `ℓ_q ≥ lg (Q/α)`. -/
theorem Prelim.le_mul_iff_logb {q : ℕ} {α Q : ℝ} (hq : 1 ≤ q) (hα : 0 < α) (hQ : 0 < Q) :
    Q ≤ α * q ↔ logb 2 (Q / α) ≤ logb 2 q := by
  rw [logb_le_logb one_lt_two (by positivity) (by positivity), div_le_iff₀' hα]

/-- PAPER. P03: Theorem B applies to all ranks `n ≤ ξ (k - C √n)`; `s = C` is the printed form. -/
theorem Prelim.inRange_of_le {a : LweArgs} {ξ C : ℝ} {l n s : ℕ} (h : a.Valid) (hn : 2 ≤ n) (e : a.q = 2 ^ l)
    (hξ : 0 ≤ ξ) (hC : 1 ≤ C) (le : a.bigQ C n ≤ a.α * a.q) (le' : n ≤ ξ * (a.k - s * √n)) :
    a.InRange ξ C n s := by
  have ⟨_, _, two_le_q, α_pos, _⟩ := h
  have hα : (0 : ℝ) < a.α := mod_cast α_pos
  have hQ : a.α < a.bigQ C n := h.α_mem.2.trans_le (h.one_le_bigQ hn hC)
  have lg_le : logb 2 (a.bigQ C n / a.α) ≤ l := by
    simpa [e, logb_pow] using (le_mul_iff_logb (one_le_two.trans two_le_q) hα (hα.trans hQ)).1 le
  have lg_pos : 0 < logb 2 (a.bigQ C n / a.α) := logb_pos one_lt_two ((one_lt_div hα).2 hQ)
  have dim_le : a.k ≤ a.k * l / logb 2 (a.bigQ C n / a.α) := by logs
  refine ⟨h, hn, l, e, le, le'.trans ?_⟩
  gcongr

/-! ## The parameters -/

section
variable (C N : ℕ) (f₀ x₀ : ℚ)

noncomputable instance : HasApp (lgNoise N) := inferInstanceAs (HasApp (logb 2 (2 ^ 8 * √(N * log (4 * N : ℕ)))))

noncomputable instance : HasApp (roundQ C N) :=
  inferInstanceAs (HasApp (C * √(((2 * N) ^ 5 : ℕ) * (log (4 * N ^ 2 : ℕ) * log (2 * N : ℕ)))))

/-- `ℓ_α'` -/
@[expose] def roundA : ℕ := ⌈2 * x₀ * f₀ + 1 / 2⌉₊

/-- `ℓ_q'` -/
@[expose] noncomputable def roundL : ℕ := roundA f₀ x₀ + Nat.clog 2 (natAbove (roundQ C N))

/-- `k'` -/
@[expose] noncomputable def roundK : ℕ :=
  ⌊app (((roundA f₀ x₀ - f₀ : ℚ) - lgNoise N) * (N / roundL C N f₀ x₀ : ℚ)) 2 - 1 / 2⌋₊

/-- `ℓ_α'`, `ℓ_q'`, `k'` and the number of digits. -/
@[expose] noncomputable def roundPick : ℕ × ℕ × ℕ × ℕ :=
  (roundA f₀ x₀, roundL C N f₀ x₀, roundK C N f₀ x₀, roundA f₀ x₀ + 8 + Nat.clog 2 N)

/-- The parameters of the solver for LWE. -/
@[expose] noncomputable def roundArgs : LweArgs :=
  ⟨roundK C N f₀ x₀, N, 2 ^ roundL C N f₀ x₀, roundA f₀ x₀ + 8 + Nat.clog 2 N, 2⁻¹ ^ roundA f₀ x₀, 1 / 2, true⟩

end

variable {C c N r e : ℕ} {ξ f x : ℝ} {f₀ x₀ : ℚ}

private theorem one_le_noise (h : 1 ≤ N) : 1 ≤ √(N * log (4 * N : ℕ)) := by logs [1 ≤ log (4 * N : ℕ)]

theorem two_rpow_lgNoise (h : 1 ≤ N) : 2 ^ lgNoise N = 2 ^ 8 * √(N * log (N / (1 / 4))) := by
  rw [lgNoise, two_rpow_logb (by linarith [one_le_noise h])]
  congr 4
  push_cast
  ring

theorem le_lgNoise (h : 1 ≤ N) : 8 ≤ lgNoise N := by logs [lgNoise, one_le_noise h]

theorem lgNoise_le (h : 256 ≤ N) : lgNoise N ≤ 3 * logb 2 N := by
  logs [lgNoise, 1 ≤ log (4 * N : ℕ), log (4 * N : ℕ) ≤ 4 * N]

theorem lg_root_le (h : 256 ≤ N) : logb 2 (2 ^ 8 * √N) ≤ 2 * logb 2 N := by logs

private theorem le_roundQ (h : 2 ≤ N) (hC : 1 ≤ C) : 3 ≤ roundQ C N := by
  logs [roundQ, 1 ≤ log (4 * N ^ 2 : ℕ), 1 ≤ log (2 * N : ℕ)]

private theorem roundQ_le (h : 256 ≤ N) (hC : C ≤ N ^ 12) : roundQ C N ≤ N ^ 20 := by
  logs [roundQ, log (4 * N ^ 2 : ℕ) ≤ 4 * N ^ 2, log (2 * N : ℕ) ≤ 2 * N, 1 ≤ log (4 * N ^ 2 : ℕ), 1 ≤ log (2 * N : ℕ)]

theorem qarySize_le_pow {q : ℕ} (h : 256 ≤ N) : qarySize N q ≤ askedSize N q := by
  unfold askedSize
  set s := N + q.size
  have le_s : N ≤ s := Nat.le_add_right ..
  have one_le : 1 ≤ s * s := Nat.mul_pos (by omega) (by omega)
  calc qarySize N q ≤ 2 * (3 * (s * s) + s * s + s * (3 * (s * s) + s * s + s * (3 * s))) := by
        unfold qarySize
        gcongr
        omega
    _ = (8 + 14 * s) * (s * s) := by ring
    _ ≤ s * s * (s * s) := by gcongr; nlinarith
    _ = s ^ 4 := by ring

private theorem askedSize_two_pow_le {l : ℕ} (h : 256 ≤ N) (hl : l ≤ 5 * N) : askedSize N (2 ^ l) ≤ N ^ 8 := by
  logs [askedSize, Nat.size_pow (n := l)]

private theorem one_div_roundArgs_α : (1 : ℝ) / (roundArgs C N f₀ x₀).α = 2 ^ (roundA f₀ x₀ : ℝ) := by simp [roundArgs]

/-- The hypotheses of Lemma 20.3, with `c` large compared with `lg C` and `cSlack`, the constants of Theorem B. -/
structure RoundBig (C c N : ℕ) (f x : ℝ) (f₀ x₀ : ℚ) : Prop extends RoundRange c N f x f₀ x₀ where
  one_le : 1 ≤ C
  const_le : C ≤ 256 ^ 12
  large : 3 * cSlack + 256 ≤ c

namespace RoundBig

local notation "ℓα" => roundA f₀ x₀
local notation "ℓq" => roundL C N f₀ x₀
local notation "k'" => roundK C N f₀ x₀
local notation "args" => roundArgs C N f₀ x₀

variable (H : RoundBig C c N f x f₀ x₀)
include H

private theorem le_c : 259 ≤ c := le_trans (by decide) H.large

private theorem le_N : 259 ≤ N := H.le_c.trans H.rank

@[sign] private theorem le_cast_N : (259 : ℝ) ≤ N := mod_cast H.le_N

private theorem C_le_pow : C ≤ N ^ 12 := by logs [H.const_le, H.le_N]

private theorem le_lg : 8 ≤ logb 2 N := by logs [H.le_N]

private theorem lg_le_f : 259 * logb 2 N ≤ f := by logs [H.le_c, H.factor.1, H.le_lg]

@[sign] private theorem f_pos : 0 < f := by linarith [H.le_lg, H.lg_le_f]

/-- `lg Q' = O(lg N)` -/
private theorem lg_roundQ_mem : 0 ≤ logb 2 (roundQ C N) ∧ logb 2 (roundQ C N) ≤ 20 * logb 2 N := by
  have le_N := H.le_N
  logs [le_roundQ (N := N) (by omega) H.one_le, roundQ_le (N := N) (by omega) H.C_le_pow]

private theorem one_div_sq_le : 1 / (N : ℝ) ^ 2 ≤ 1 / 100 / N := by logs [H.le_N]

/-- `ℓ_α'` is an integer in `[2 x f, 2 x f + 2]`. -/
theorem roundA_mem : 2 * x * f ≤ ℓα ∧ ℓα ≤ 2 * x * f + 2 := by
  have le_N := H.le_cast_N
  have f_close : |f₀ - f| ≤ 1 / 100 / N := H.given.1.trans H.one_div_sq_le
  have x_close : |x₀ - x| ≤ 1 / 100 / N := H.given.2.trans H.one_div_sq_le
  have small : 1 / 100 / (N : ℝ) ≤ 1 / 100 := div_le_self (by norm_num) (by linarith)
  have prod_close : |x₀ * f₀ - x * f| ≤ 1 / 100 / N * (2 * N) + 2 * (1 / 100 / N) := by
    refine (norm_mul_sub_mul_le (R := ℝ)) x_close f_close ?_ ?_
    · exact abs_le.2 ⟨by linarith [H.ratio.1], H.ratio.2⟩
    · exact abs_le.2 ⟨by linarith [(abs_le.1 f_close).1, H.f_pos], by linarith [(abs_le.1 f_close).2, H.factor.2]⟩
  rw [show 1 / 100 / (N : ℝ) * (2 * N) = 2 / 100 by field_simp, abs_le] at prod_close
  have prod_nonneg : 0 ≤ x * f := mul_nonneg (by linarith [H.ratio.1]) H.f_pos.le
  have lower := Rat.cast_le_natCeil (K := ℝ) (2 * x₀ * f₀ + 1 / 2)
  have upper := Rat.natCeil_le_cast_add_one (K := ℝ) (q := 2 * x₀ * f₀ + 1 / 2)
    (Rat.cast_nonneg (K := ℝ).1 (by push_cast; linarith))
  push_cast at lower upper
  exact ⟨le_trans (by linarith) lower, upper.trans (by linarith)⟩

/-- `lg Q' ≤ ℓ_q' - ℓ_α' ≤ lg Q' + 2` -/
theorem roundL_mem : ℓα + logb 2 (roundQ C N) ≤ ℓq ∧ ℓq ≤ ℓα + logb 2 (roundQ C N) + 2 := by
  have three_le : 3 ≤ roundQ C N := le_roundQ (by linarith [H.le_N]) H.one_le
  have above_le : (natAbove (roundQ C N) : ℝ) ≤ 2 * roundQ C N := by logs [natAbove_le (roundQ C N)]
  logs [roundL, le_natAbove (roundQ C N)]

private theorem le_roundL : 2 * x * f ≤ ℓq := by linarith [H.roundA_mem.1, H.roundL_mem.1, H.lg_roundQ_mem.1]

private theorem roundL_le_add : ℓq ≤ 2 * x * f + 4 + logb 2 (roundQ C N) := by
  linarith [H.roundA_mem.2, H.roundL_mem.2]

private theorem le_two_mul : 1.2 * f ≤ 2 * x * f := by logs [H.ratio.1]

private theorem one_le_roundL : (1 : ℝ) ≤ ℓq := by linarith [H.le_roundL, H.le_two_mul, H.lg_le_f, H.le_lg]

/-- `ℓ_q'/N ≤ 5` -/
theorem roundL_le : ℓq ≤ 5 * N := by
  logs [H.roundL_le_add, H.lg_roundQ_mem.2, H.le_lg, H.lg_le_f, H.factor.2, H.ratio, 2 * x * f ≤ 4 * N]

/-- The numerator of `k₀` is large. -/
private theorem le_gap : 2 * logb 2 N + 10 ≤ ℓα - f - lgNoise N := by
  linarith [H.roundA_mem.1, H.le_two_mul, H.lg_le_f, H.le_lg, lgNoise_le (N := N) (by linarith [H.le_N])]

/-- `k'` is an integer in `[k₀ - 2, k₀]`. -/
theorem roundK_mem : (ℓα - f - lgNoise N) * N / ℓq - 2 ≤ k' ∧ k' ≤ (ℓα - f - lgNoise N) * N / ℓq := by
  have one_le := H.one_le_roundL
  have gap_nonneg : 0 ≤ ℓα - f - lgNoise N := by linarith [H.le_gap, H.le_lg]
  have close : |(f₀ - f) * (N / ℓq)| ≤ 1 / 100 := by
    rw [abs_mul]
    logs [H.given.1, H.le_N]
  rw [abs_le] at close
  constructor
  · refine le_trans ?_ (sub_le_floor_app ..)
    push_cast
    rw [mul_div_assoc]
    linarith
  · refine floor_app_le (by positivity) ?_
    push_cast
    rw [mul_div_assoc]
    linarith

/-- The last display of the proof. -/
theorem le_roundK : (1 - 1 / (2 * x)) * (1 - 40 * logb 2 N / f) * N - 2 ≤ k' := by
  obtain ⟨le_x, x_le⟩ := H.ratio
  have le_lg := H.le_lg
  have x_pos : 0 < x := by linarith
  have noise_le : lgNoise N ≤ 3 * logb 2 N := lgNoise_le (by linarith [H.le_N])
  have le_gap : (2 * x - 1) * f - lgNoise N ≤ ℓα - f - lgNoise N := by linarith [H.roundA_mem.1]
  have gap_nonneg : 0 ≤ (2 * x - 1) * f - lgNoise N := by linarith [H.le_two_mul, H.lg_le_f]
  obtain ⟨lg_nonneg, lg_le⟩ := H.lg_roundQ_mem
  have expand : (1 - 1 / (2 * x)) * (1 - 40 * logb 2 N / f) ≤
      ((2 * x - 1) * f - 3 * logb 2 N) / (2 * x * f + 21 * logb 2 N) := by
    generalize logb 2 N = L at *
    have cross : 0 ≤ L * f * (80 * x * (2 * x - 1) - 6 * x - 21 * (2 * x - 1)) :=
      mul_nonneg (by positivity) (by nlinarith)
    have square : 0 ≤ L ^ 2 * (2 * x - 1) := mul_nonneg (sq_nonneg L) (by linarith)
    rw [show (1 - 1 / (2 * x)) * (1 - 40 * L / f) = (2 * x - 1) * (f - 40 * L) / (2 * x * f) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc _ ≤ ((2 * x - 1) * f - 3 * logb 2 N) / (2 * x * f + 21 * logb 2 N) * N - 2 := by gcongr
    _ ≤ ((2 * x - 1) * f - lgNoise N) / (2 * x * f + 4 + logb 2 (roundQ C N)) * N - 2 := by
        gcongr ?_ / ?_ * N - 2 <;> linarith
    _ ≤ (ℓα - f - lgNoise N) / ℓq * N - 2 := by
        gcongr
        exacts [gap_nonneg.trans le_gap, by linarith [H.one_le_roundL], H.roundL_le_add]
    _ ≤ k' := by rw [div_mul_eq_mul_div]; exact H.roundK_mem.1

/-- `k' ≥ 1`, by the last display. -/
private theorem one_le_roundK : 1 ≤ k' := by
  have le_first : 1 / 6 ≤ 1 - 1 / (2 * x) := by logs [H.ratio.1, 1 / (2 * x) ≤ 5 / 6]
  have le_second : 1 / 2 ≤ 1 - 40 * logb 2 N / f := by logs [H.lg_le_f, H.le_lg, 40 * logb 2 N / f ≤ 1 / 2]
  logs [H.le_roundK, H.le_N, 3 ≤ (1 - 1 / (2 * x)) * (1 - 40 * logb 2 N / f) * N]

/-- `k'/N ≤ (ℓ_α' - f - c₂)/ℓ_α' ≤ 3/4`, as `ℓ_α' ≤ 4 f + 2` and `c₂ ≥ 1`. -/
private theorem roundK_le : k' ≤ (3 / 4 : ℝ) * N := by
  have rate_pos : (0 : ℝ) < ℓα := by linarith [H.roundA_mem.1, H.le_two_mul, H.f_pos]
  have rate_le : ℓα ≤ 4 * f + 2 := by nlinarith [H.roundA_mem.2, H.ratio.2, H.f_pos]
  have one_le_noise : 1 ≤ lgNoise N := le_trans (by norm_num) (le_lgNoise (by linarith [H.le_N]))
  rw [← div_le_iff₀ (by positivity)]
  calc (k' / N : ℝ) ≤ (ℓα - f - lgNoise N) / ℓq := by
        rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div]
        exact H.roundK_mem.2
    _ ≤ (ℓα - f - lgNoise N) / ℓα := by
        gcongr
        exacts [by linarith [H.le_gap, H.le_lg], mod_cast Nat.le_add_right ..]
    _ ≤ 3 / 4 := by
        rw [div_le_iff₀ rate_pos]
        linarith

/-- `q'^(k'/N) ≥ 2^((2 x - 1) f - c₂ - 2 ℓ_q'/N) ≥ C √N`, as `2 x - 1 ≥ 0.2` and `ℓ_q'/N ≤ 5`. -/
private theorem root_le : 2 ^ 8 * √N ≤ ((2 ^ ℓq : ℕ) : ℝ) ^ (k' / N : ℝ) := by
  have one_le := H.one_le_roundL
  have le_coef : 0.2 ≤ 2 * x - 1 := by linarith [H.ratio.1]
  have ratio_le : (ℓq / N : ℝ) ≤ 5 := by logs [H.roundL_le]
  have noise_le : lgNoise N ≤ 3 * logb 2 N := lgNoise_le (by linarith [H.le_N])
  have large : 2 * logb 2 N ≤ (2 * x - 1) * f - lgNoise N - 2 * (ℓq / N) := by
    linarith [mul_le_mul_of_nonneg_right le_coef H.f_pos.le, H.lg_le_f, H.le_lg]
  have le_exp : (2 * x - 1) * f - lgNoise N - 2 * (ℓq / N) ≤ ℓq * (k' / N) :=
    calc _ ≤ ℓα - f - lgNoise N - 2 * (ℓq / N) := by linarith [H.roundA_mem.1]
      _ = ℓq * (((ℓα - f - lgNoise N) * N / ℓq - 2) / N) := by field
      _ ≤ ℓq * (k' / N) := by gcongr; exact H.roundK_mem.1
  calc 2 ^ 8 * √N ≤ 2 ^ (2 * logb 2 N) := by logs [H.le_N]
    _ ≤ 2 ^ ((2 * x - 1) * f - lgNoise N - 2 * (ℓq / N)) := rpow_le_rpow_of_exponent_le one_le_two large
    _ ≤ 2 ^ (ℓq * (k' / N) : ℝ) := rpow_le_rpow_of_exponent_le one_le_two le_exp
    _ = _ := by logs

/-- `ℓ_q' ≤ 2^N` -/
private theorem lg_modulus_le : logb 2 (2 ^ ℓq : ℕ) ≤ 2 ^ N := by logs [H.roundL_le, H.le_N, 5 * N ≤ 2 ^ N]

/-- `1/α' ≥ 2^(f + c₂) q'^(k'/N)` -/
private theorem noise_le :
    2 ^ 8 * 2 ^ f * √(N * log (N / (1 / 4))) * ((2 ^ ℓq : ℕ) : ℝ) ^ (k' / N : ℝ) ≤ 1 / (args).α := by
  have exp_le : (ℓq * k' / N : ℝ) ≤ ℓα - (f + lgNoise N) := by logs [H.roundK_mem.2, H.one_le_roundL]
  calc _ = 2 ^ (f + lgNoise N) * ((2 ^ ℓq : ℕ) : ℝ) ^ (k' / N : ℝ) := by
        rw [rpow_add two_pos, two_rpow_lgNoise (by linarith [H.le_N])]
        ring
    _ ≤ 1 / (args).α := by
        rw [one_div_roundArgs_α]
        logs

private theorem lg_le_digits : logb 2 (2 ^ 8 * N / (args).α) ≤ (args).p := by
  rw [div_eq_mul_one_div, one_div_roundArgs_α]
  logs [roundArgs]

/-- The integers are as the proof chooses them. -/
theorem choice : RoundChoice C N f x ℓα ℓq k' (args).p where
  rate := H.roundA_mem
  modulus := H.roundL_mem
  dim := H.roundK_mem
  asked := askedSize_two_pow_le (le_trans (by norm_num) H.le_N) H.roundL_le
  digits.left := by
    have lg_le := H.lg_le_digits
    rwa [div_eq_mul_one_div, one_div_roundArgs_α, rpow_natCast] at lg_le
  digits.right := by
    have rate_le : ℓα ≤ 5 * N := (Nat.le_add_right ..).trans H.roundL_le
    have clog_le : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow N.lt_two_pow_self.le
    have := H.le_N
    simp only [roundArgs]
    omega

/-- The step «A solver for LWE». -/
theorem invertRange : InvertRange (2 ^ 8) N k' (2 ^ ℓq) (args).p (args).α (2 ^ f) (1 / 4) where
  rank := by linarith [H.le_cast_N]
  dim := ⟨H.one_le_roundK, H.roundK_le⟩
  modulus := ⟨Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 (mod_cast H.one_le_roundL)) 2, H.root_le, H.lg_modulus_le⟩
  reals := ⟨by simp [roundArgs], one_le_rpow one_le_two H.f_pos.le, by norm_num, by norm_num⟩
  noise := H.noise_le
  digits := H.lg_le_digits

/-- The solver reads `O(N)` digits of each `bᵢ`, so that its input has `O(N³)` bits. -/
theorem sampleSize_le : sampleSize k' N (2 ^ ℓq) (args).p ≤ 70 * N ^ 3 := by
  have le_N := H.le_N
  have dim_le : k' ≤ N := by logs [H.roundK_le]
  have size_le : ℓq + 1 ≤ 5 * N + 1 := Nat.succ_le_succ H.roundL_le
  grw [sampleSize, Nat.size_pow, size_le, dim_le, H.choice.digits.2]
  nlinarith [Nat.mul_le_mul_right (N * N) le_N, Nat.mul_le_mul_right N le_N]

/-- The bases that are asked have size `O(N³)`. -/
theorem qarySize_le_cube : qarySize N (2 ^ ℓq) ≤ 30 * N ^ 3 := by
  have le_N := H.le_N
  have size_le : ℓq + 1 ≤ 5 * N + 1 := Nat.succ_le_succ H.roundL_le
  grw [qarySize, Nat.size_pow, size_le]
  nlinarith [Nat.mul_le_mul_right (N * N) le_N, Nat.mul_le_mul_right N le_N]

theorem qarySize_le : qarySize N (2 ^ ℓq) ≤ N ^ c := by logs [H.qarySize_le_cube, H.le_N, H.le_c]

private theorem valid : (args).Valid := by
  have one_le_ℓα : (1 : ℝ) ≤ ℓα := by linarith [H.roundA_mem.1, H.le_two_mul, H.lg_le_f, H.le_lg]
  refine ⟨H.one_le_roundK, le_trans (by norm_num) H.le_N, H.invertRange.modulus.1, mod_cast H.invertRange.reals.1,
    ?_, by norm_num [roundArgs], by norm_num [roundArgs]⟩
  exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.one_le_iff_ne_zero.1 (mod_cast one_le_ℓα))

variable (hξ : 1 ≤ ξ ∧ ξ ≤ 2) (hr : 2 ≤ r ∧ r ≤ roundRank ξ c N f x + 1)
include hξ hr

/-- The step «An algorithm for SIVP»: the ranks are at most `ξ (k' - C √(2 N))`. -/
theorem le_rank : r ≤ ξ * (k' - cSlack * √(2 * N)) := by
  obtain ⟨one_le_ξ, ξ_le⟩ := hξ
  have x_pos : 0 < x := by linarith [H.ratio.1]
  have first_nonneg : 0 ≤ 1 - 1 / (2 * x) := by logs [H.ratio.1, 1 / (2 * x) ≤ 1]
  have main_le : ξ / 2 * (2 - 1 / x) * (1 - c * logb 2 N / f) * N ≤ ξ * (k' + 2) :=
    calc _ = ξ * ((1 - 1 / (2 * x)) * (1 - c * logb 2 N / f) * N) := by field_simp
      _ ≤ ξ * ((1 - 1 / (2 * x)) * (1 - 40 * logb 2 N / f) * N) := by gcongr; num [H.le_c]
      _ ≤ ξ * (k' + 2) := by gcongr; exact sub_le_iff_le_add.1 H.le_roundK
  have error_le : ξ * (cSlack * √(2 * N)) ≤ 3 * cSlack * √N := by logs
  have le_error : (3 * cSlack + 256) * √N ≤ c * √N := by logs [H.large]
  have rank_le : r ≤ ξ / 2 * (2 - 1 / x) * (1 - c * logb 2 N / f) * N - c * √N + 1 := hr.2
  linarith [one_le_sqrt.2 (show (1 : ℝ) ≤ N by linarith [H.le_cast_N])]

/-- These ranks are less than `2 N`. -/
theorem rank_lt_two_mul : r < 2 * N := by
  logs [H.le_rank hξ hr, H.roundK_le, H.le_N, ξ * k' ≤ 2 * (3 / 4 * N)]

theorem rank_le_two_mul : r ≤ 2 * N := (H.rank_lt_two_mul hξ hr).le

private theorem ell_le : (args).ell r ≤ log (4 * N ^ 2 : ℕ) := by logs [LweArgs.ell, roundArgs, H.rank_le_two_mul hξ hr]

/-- The number `Q` of Theorem B is at most `Q'`. -/
private theorem bigQ_le : (args).bigQ C r ≤ roundQ C N := by
  have rank_le := H.rank_le_two_mul hξ hr
  have log_mem : 0.5 ≤ log r ∧ log r ≤ log (2 * N : ℕ) := by logs [hr.1]
  logs [LweArgs.bigQ, roundQ, H.ell_le hξ hr, H.valid.log_le_ell hr.1]

/-- Theorem B applies. -/
theorem inRange : (args).InRange ξ C r := by
  have one_le_Q : 1 ≤ (args).bigQ C r := H.valid.one_le_bigQ hr.1 (mod_cast H.one_le)
  have modulus : (args).bigQ C r ≤ (args).α * (args).q :=
    calc (args).bigQ C r ≤ roundQ C N := H.bigQ_le hξ hr
      _ ≤ _ := by logs [roundArgs, H.roundL_mem.1, one_le_Q.trans (H.bigQ_le hξ hr)]
  refine Prelim.inRange_of_le H.valid hr.1 rfl (by linarith [hξ.1]) (mod_cast H.one_le) modulus
    ((H.le_rank hξ hr).trans ?_)
  gcongr
  exacts [by linarith [hξ.1], le_rfl, mod_cast H.rank_le_two_mul hξ hr]

/-- The factor is `N^O(1) 2^(ℓ_α'/2) ≤ 2^(x f + O(lg N))`. -/
theorem factor_le : (args).factor C r ≤ 2 ^ (x * f + c * logb 2 N) := by
  have le_N := H.le_N
  have ell_le : (args).ell r ≤ 4 * N ^ 2 := mod_cast (H.ell_le hξ hr).trans (log_le_self (by positivity))
  have rate_eq : ((args).α : ℝ) ^ (-1 / 2 : ℝ) = 2 ^ (ℓα / 2 : ℝ) := by logs [roundArgs]
  calc (args).factor C r ≤ N ^ 17 * 2 ^ (ℓα / 2 : ℝ) := by
        rw [LweArgs.factor, rate_eq]
        logs [H.C_le_pow, H.rank_le_two_mul hξ hr]
    _ ≤ 2 ^ (x * f + 18 * logb 2 N) := by logs [H.roundA_mem.2]
    _ ≤ _ := by logs [H.le_c]

/-- The solver is called `N^O(1)` times, and so is the oracle. -/
theorem count_le (he : 3 * e + 1 ≤ c) : (args).count r e * 3 ≤ N ^ c := by
  have inv_eq : ⌈1 / (1 / 2 : ℚ)⌉₊ = 2 := by norm_num
  simp only [LweArgs.count, roundArgs, inv_eq]
  logs [H.rank_le_two_mul hξ hr, H.le_N, r * N * 2 ≤ N ^ 3]

end RoundBig

/-! ## The composition -/

/-- The level that suffices for a given `ξ`. -/
theorem two_sub_xi_le (i : ℕ) : 2 - xi i ≤ 2⁻¹ ^ i := by
  induction i with
  | zero => norm_num [xi]
  | succ i ih =>
    obtain ⟨-, pos, solves⟩ := existsUnique_xSol (xi_spec.1 i)
    obtain ⟨one_le, lt_two⟩ := xi_spec.1 i
    have next_lt := (xi_spec.1 (i + 1)).2
    rw [xi] at next_lt ⊢
    set x := xSol (xi i)
    have exp_le : xi i * exp (-x) ≤ xi i * (1 - x + x ^ 2 / 2) := by gcongr; exact exp_neg_le_quadratic pos.le
    have gap_nonneg : 0 ≤ x * (2 - xi i * (1 + x)) := mul_nonneg pos.le (by linarith)
    rw [pow_succ]
    nlinarith

/-- PAPER. P03 Section 20.1: `lg γ` is multiplied by `x`, the rank by `2 - 1/x`, hence `(lg γ)/N` by this number. -/
theorem ratio_eq {x : ℝ} (h : 0.6 ≤ x) :
    x / (2 - 1 / x) = x ^ 2 / (2 * x - 1) ∧ x ^ 2 / (2 * x - 1) = 1 + (x - 1) ^ 2 / (2 * x - 1) := by
  have x_ne : x ≠ 0 := ne_of_gt (by linarith)
  have denom_ne : 2 * x - 1 ≠ 0 := ne_of_gt (by linarith)
  constructor
  · field_simp
  · rw [div_eq_iff denom_ne, add_mul, div_mul_cancel₀ _ denom_ne]
    ring

theorem RoundRange.lg_nonneg (c N : ℕ) : 0 ≤ c * logb 2 N := mul_nonneg c.cast_nonneg (logb_natCast_nonneg N)

theorem RoundRange.roundRank_mono (H : RoundRange c N f x f₀ x₀) {ξ' : ℝ} (le : ξ ≤ ξ') :
    roundRank ξ c N f x ≤ roundRank ξ' c N f x := by
  have f_nonneg : 0 ≤ f := (lg_nonneg c N).trans H.factor.1
  have second_nonneg : 0 ≤ 1 - c * logb 2 N / f := sub_nonneg.2 (div_le_one_of_le₀ H.factor.1 f_nonneg)
  have first_nonneg : 0 ≤ 2 - 1 / x :=
    sub_nonneg.2 ((div_le_iff₀ (by linarith [H.ratio.1])).2 (by linarith [H.ratio.1]))
  unfold roundRank
  gcongr

theorem RoundRange.le_of_le_ceil (H : RoundRange c N f x f₀ x₀) {ξ' : ℝ} (le : ξ ≤ ξ') (one_le : 1 ≤ r)
    (le_ceil : r ≤ ⌈roundRank ξ c N f x⌉₊) : 1 ≤ r ∧ r ≤ roundRank ξ' c N f x + 1 := by
  have pred_lt : (r - 1 : ℕ) < roundRank ξ c N f x := Nat.lt_ceil.1 (by omega)
  rw [Nat.cast_sub one_le, Nat.cast_one] at pred_lt
  exact ⟨one_le, by linarith [H.roundRank_mono le]⟩

/-- The constant of Lemma 20.3 for `ξ ≤ ξ_l`. -/
@[expose] def cRound (l : ℕ) : ℕ := 3 * cSlack + 256 + (3 * eCount l + 1)

theorem one_le_cB : 1 ≤ cB := by norm_num [cB, cSivp, cOne_eq, cLv]

theorem cB_le : cB ≤ 256 ^ 12 := by norm_num [cB, cSivp, cOne_eq, cLv]

theorem RoundRange.big {l : ℕ} (H : RoundRange (cRound l) N f x f₀ x₀) : RoundBig cB (cRound l) N f x f₀ x₀ :=
  ⟨H, one_le_cB, cB_le, Nat.le_add_right ..⟩

section
variable {Γ : Ctx} {N : Γ.ι → ℕ} {f₀ x₀ : Γ.ι → ℚ}

theorem polyA_lgNoise (hN : Poly Γ N) (pos : ∀ i, 1 ≤ N i) : PolyA Γ fun i => app (lgNoise (N i)) := by
  have noise : PolyA Γ fun i => app (2 ^ 8 * √(N i * log (4 * N i : ℕ))) := by poly
  have one_le i : 1 ≤ |2 ^ 8 * √(N i * log (4 * N i : ℕ))| :=
    le_trans (by linarith [one_le_noise (pos i)]) (le_abs_self _)
  exact (noise.log (fun i => abs_pos.1 (one_pos.trans_le (one_le i))) (PLog.of_one_le noise one_le)).logb .inv_log_two

/-- `ℓ_α'`, then `ℓ_q'`, then `k'`: each is computed once. -/
theorem poly_roundPick (C : ℕ) (hN : Poly Γ N) (pos : ∀ i, 1 ≤ N i) (hf : Poly Γ f₀) (hx : Poly Γ x₀) :
    Poly Γ fun i => roundPick C (N i) (f₀ i) (x₀ i) := by
  refine (show Poly Γ fun i => roundA (f₀ i) (x₀ i) by poly [roundA]).share ?_
  keep rate
  have : PolyA Γ fun i => app (roundQ C (N i)) := show PolyA Γ fun i =>
    app (C * √(((2 * N i) ^ 5 : ℕ) * (log (4 * N i ^ 2 : ℕ) * log (2 * N i : ℕ)))) by poly
  refine (show Poly Γ fun i => roundL C (N i) (f₀ i) (x₀ i) by poly [roundL, natAbove, appUp]).share ?_
  keep modulus
  have := polyA_lgNoise hN pos
  poly [roundPick, roundK]

end

theorem quickPick_roundPick (C : ℕ) : QuickPick (roundPick C) :=
  have input := Poly.given (x := fun p : ℕ+ × ℚ × ℚ => (p.1.1, p.2))
  (poly_roundPick C input.fst (·.1.2) input.snd.fst input.snd.snd).fp

variable {ι : Type} [Enc ι] {l : ℕ}

/-- The methods, constants and rules of the library. -/
@[instance_reducible]
noncomputable instance common : Common := ⟨sivpMethods, inferInstance, cLv, cB, cRound, roundPick cB⟩

theorem ForMethods.of_common {Φ : ∀ [Invert.Methods] [Common], Prop} (h : Φ) : ForMethods cB cRound Φ :=
  ⟨_, common, ⟨Invert.Methods.quick, ⟨SivpMethods.quick, LevelMeans.quick⟩, quickPick_roundPick cB⟩, cLv_le_cB, rfl,
    rfl, h⟩

/-- The algorithm and the implementations of Lemma 18.8, with their methods and constants. -/
noncomputable abbrev thmBBoth [Circuits] : ℕ → LweArgs → ∀ r, SivpAlg r := @thmBAlg sivpMethods _ _ nLv cLv

section
variable [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed] [tests : Fact HMode.allow] {b : ι → ℕ}
  (hb : PolyU (.of ι) b) (hξ : 1 ≤ ξ ∧ ξ ≤ xi l)
include hb hξ

/-- Theorem B and Lemma 18.8, for parameters that are computed. -/
theorem sivpBy_thmB {a : ι → LweArgs} {r : ι → ℕ} {f : ι → ℝ} (ha : Poly (.of ι) fun i => LweAt.mk (a i) (r i))
    (H : ∀ i, (a i).InRange ξ cB (r i)) (hf : ∀ i, (a i).factor cB (r i) ≤ 2 ^ f i) :
    SivpBy (fun w β => (a w.1).By β) r f (fun i => (a i).count (r i) (eCount l)) b
      fun i => thmBBoth l (a i) (r i) := by
  have count := poly_at_count ha (eCount l)
  have calls i : (a i).count (r i) (eB l) ≤ (a i).count (r i) (eCount l) :=
    Nat.pow_le_pow_right (one_le_two.trans ((H i).1.two_le_base (H i).2.1)) (by unfold eB eCount; omega)
  have red := (exists_carried hξ).comp (φ := fun i => ⟨⟨a i, r i⟩, H i⟩) (ha.of_enc fun _ => rfl) (fun _ _ h => h)
    (fun _ _ h => h)
    (Goal' := fun i => Wins (SIVP (r i) (2 ^ f i)) fun _ => 1 - 2⁻¹ ^ r i) (fun i _ _ wins same B hB =>
      same B hB ▸ (wins B hB).trans (sivp_wins_mono (hf i) ..)) count calls
  have box := ToBox.comp (exists_countUnits hξ) (φ := fun i => ⟨⟨a i, r i⟩, b i, H i⟩) (CountPar.poly_of ha hb)
  exact ⟨red, box.mono (fun _ _ h => h) (fun w _ post => post.mono (hf w.1)) count fun _ => le_rfl⟩

variable {N r : ι → ℕ} {f x : ι → ℝ} {f₀ x₀ : ι → ℚ} (hN : PolyU (.of ι) N)
  (hr : PolyU (.of ι) r) (hf : Poly (.of ι) f₀) (hx : Poly (.of ι) x₀)
  (H : ∀ i, RoundRange (cRound l) (N i) (f i) (x i) (f₀ i) (x₀ i))
include hN hr hf hx H

omit hf hx in
/-- Theorem B is applied to the solver of Lemma 19.3, for numbers that are at hand. -/
private theorem sivpBy_chosen (le : ∀ i, 2 ≤ r i ∧ r i ≤ roundRank ξ (cRound l) (N i) (f i) (x i) + 1)
    (hA : PolyU (.of ι) fun i => roundA (f₀ i) (x₀ i)) (hL : PolyU (.of ι) fun i => roundL cB (N i) (f₀ i) (x₀ i))
    (hK : PolyU (.of ι) fun i => roundK cB (N i) (f₀ i) (x₀ i))
    (hp : PolyU (.of ι) fun i => (roundArgs cB (N i) (f₀ i) (x₀ i)).p) :
    SivpBy (BySivp N f fun i => N i ^ cRound l) r (fun i => x i * f i + cRound l * logb 2 (N i))
      (fun i => N i ^ cRound l) b fun i => let a := roundArgs cB (N i) (f₀ i) (x₀ i)
        (thmBBoth l a (r i)).afterWriting [20, 3, 2] (threeCopies (threeRuns a.k (N i) a.q a.p))
          (Universal.OnFixed ·.steps) := by
  have ξ_mem : 1 ≤ ξ ∧ ξ ≤ 2 := ⟨hξ.1, hξ.2.trans (xi_spec.1 l).2.le⟩
  have hq : Poly (.of ι) fun i => 2 ^ roundL cB (N i) (f₀ i) (x₀ i) := by poly
  have input := PolyU.of_bd (sampleSize.polyU hK hN hq hp).toPoly
    (((PBd.const 70).mul (hN.bd.pow 3)).of_le fun i => (H i).big.sampleSize_le)
  obtain ⟨_, _, three, fixed⟩ :=
    (thrice_solve (fun i => (H i).big.invertRange) fun i => (H i).big.qarySize_le).exists_units input tests.out
  have lwe := three.mono (Post' := fun w β => (roundArgs cB (N w.1) (f₀ w.1) (x₀ w.1)).By β) (fun _ _ h => h)
    (fun _ _ => ByLwe.by) (.const _) fun _ => le_rfl
  have sivp := sivpBy_thmB hb hξ (a := fun i => roundArgs cB (N i) (f₀ i) (x₀ i))
    (poly_at_mk hK hN hq hp (by poly) (.const _) (.const _) (.const _) hr)
    (fun i => (H i).big.inRange ξ_mem (le i)) fun i => (H i).big.factor_le ξ_mem (le i)
  have written := sivp.afterWriting [20, 3, 2] lwe (fun _ _ _ _ => LweArgs.By.emb) (Universal.OnFixed ·.steps)
    fun w => (fixed w).template
  exact written.mono (fun _ _ h => h) (fun _ => le_rfl) (by poly)
    fun i => (H i).big.count_le ξ_mem (le i) (Nat.le_add_left ..)

private theorem sivpBy_round_of_two_le (le : ∀ i, 2 ≤ r i ∧ r i ≤ roundRank ξ (cRound l) (N i) (f i) (x i) + 1) :
    SivpBy (BySivp N f fun i => N i ^ cRound l) r (fun i => x i * f i + cRound l * logb 2 (N i))
      (fun i => N i ^ cRound l) b fun i => .stored [20, 3, 1] (roundPick cB (N i) (f₀ i) (x₀ i))
        fun (ℓα, ℓq, k, p) => .provided (RoundChoice cB (N i) (f i) (x i) ℓα ℓq k p) <|
          (thmBBoth l ⟨k, N i, 2 ^ ℓq, p, 2⁻¹ ^ ℓα, 1 / 2, true⟩ (r i)).afterWriting [20, 3, 2]
            (threeCopies (threeRuns k (N i) (2 ^ ℓq) p)) (Universal.OnFixed ·.steps) := by
  have dim_le i : roundK cB (N i) (f₀ i) (x₀ i) ≤ N i := by logs [(H i).big.roundK_le]
  have hL := ((PBd.const 5).mul hN.bd).of_le fun i => (H i).big.roundL_le
  have hA : PBd (.of ι) fun i => roundA (f₀ i) (x₀ i) := hL.of_le fun _ => Nat.le_add_right ..
  have hp := ((PBd.const 7).mul hN.bd).of_le fun i => (H i).big.choice.digits.2
  let numbers i := roundPick cB (N i) (f₀ i) (x₀ i)
  have par := Recorded.le (v := numbers)
  have read := Recorded.read (v := numbers)
  have chosen := sivpBy_chosen (hb.le par) hξ (hN.le par) (hr.le par) (fun z => H z.1.1) (fun z => le z.1.1)
    (.of_bd read.fst (hA.le par)) (.of_bd read.snd.fst (hL.le par))
    (.of_bd read.snd.snd.fst ((hN.bd.of_le dim_le).le par)) (.of_bd read.snd.snd.snd (hp.le par))
  have picked := poly_roundPick cB hN.toPoly (fun i => (H i).big.invertRange.pos.1) hf hx
  refine .stored (v := numbers) [20, 3, 1] picked ?_
  exact chosen.provided fun z => (H z.1.1).big.choice

/-- P03 Lemma 20.3, in the rank `r ≤ N'`, with the unitary implementation that Lemma 18.8 gives. -/
theorem sivpBy_round (le : ∀ i, 1 ≤ r i ∧ r i ≤ roundRank ξ (cRound l) (N i) (f i) (x i) + 1) :
    SivpBy (BySivp N f fun i => N i ^ cRound l) r (fun i => x i * f i + cRound l * logb 2 (N i))
      (fun i => N i ^ cRound l) b
      fun i => roundText (thmBBoth l) cB (roundPick cB) (N i) (f i) (x i) (f₀ i) (x₀ i) (r i) := by
  have hc : PolyU (.of ι) fun i => N i ^ cRound l := by poly
  have two_le (i : {i // ¬r i = 1}) : 2 ≤ r i := Nat.lt_of_le_of_ne (le i).1 (Ne.symm i.2)
  refine .ite (R := fun i => r i = 1) (by poly) hc hb
    (sivpBy_one (fun _ _ h => h.1) (polyU_on hc) (polyU_on hb) (·.2) fun i => ?_) ?_
  · have lg_nonneg := RoundRange.lg_nonneg (cRound l) (N i)
    exact add_nonneg (mul_nonneg (by linarith [(H i).ratio.1]) (lg_nonneg.trans (H i).factor.1)) lg_nonneg
  · have large := sivpBy_round_of_two_le (ι := {i // ¬r i = 1}) (polyU_on hb) hξ (polyU_on hN) (polyU_on hr)
      (poly_on hf) (poly_on hx) (fun i => H i) fun i => ⟨two_le i, (le i).2⟩
    exact large

end

variable (G : Type) [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Turned G]

/-- The situations of Lemma 20.3. -/
structure RoundAt (l : ℕ) : Type where
  (N r : ℕ)
  (f x : ℝ)
  (f₀ x₀ : ℚ)
  V : QuantumCircuit G
  range : RoundRange (cRound l) N f x f₀ x₀
  le : 1 ≤ r ∧ r ≤ roundRank (xi l) (cRound l) N f x + 1
  solves : SolvesUpTo V (SIVP N (2 ^ f)) (N ^ cRound l)

@[fields] instance : Enc (RoundAt G l) := ⟨fun z => enc (UnaryNumber.mk z.N, UnaryNumber.mk z.r, z.f₀, z.x₀)⟩

/-- The programs of Lemma 20.3, for the numbers `ξ` of the level `l`. -/
theorem exists_round {τ₀} (words : Words G τ₀) (l : ℕ) : ∃ᵈ (s : MadeA) (s' : MadeM) (e : ℕ),
    ∀ ξ, IsLevel ξ l → ∀ _ : Form, let _ := Form.circuits G τ₀; Round G l ξ (.made s s' e) := by
  have input : Poly (told (ι := Σ i : RoundAt G l, {B : RatMatrix i.r i.r // HasIndependentColumns B}) (fun j => j.1.N)
    fun j => (((j.1.N, j.1.f₀, j.1.x₀), j.2.1), unary j.1.V.inputQubits, unary j.1.V.outputQubits)) _ := .given
  have round [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow] :=
    (sivpBy_round (ι := RoundAt G l) (.un_const 0) ⟨(xi_spec.1 l).1, le_rfl⟩ (RoundAt.polyU_N .self)
      (RoundAt.polyU_r .self) (RoundAt.poly_f₀ .self) (RoundAt.poly_x₀ .self) (·.range) (·.le)).text
  obtain ⟨s, s', e, solves⟩ := ToSivp.exists_both words round (u := (·.N)) (g := fun z => (z.N, z.f₀, z.x₀))
    (V := (·.V)) (·.solves.1) (fun z E => z.solves.solver E)
    ((input.fst.mk (input.snd.fst.snd.enum_of_matrix.un.mk input.snd.fst.fst.snd)).of_enc fun _ => rfl)
    (·.fst) fun z => le_trans (by unfold cRound; omega) z.range.rank
  refine ⟨s, s', e, fun ξ hξ φ N f x f₀ x₀ V range hV => ?_⟩
  have each r one_le le_ceil := solves φ ⟨N, r, f, x, f₀, x₀, V, range, range.le_of_le_ceil hξ.le one_le le_ceil, hV⟩
  exact ⟨_, Nat.le_ceil _, fun r one_le le_ceil => (each r one_le le_ceil).1 _ (Nat.cast_pow ..).le,
    fun r one_le le_ceil => (each r one_le le_ceil).2⟩

end QL.P03

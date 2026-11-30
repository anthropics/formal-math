/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Schmidt.Law
import QL.Gauss.Int.Mass
import QL.Gauss.Int.Tail
import QL.Num.Logs.Basic

/-! # Truncations of the series for `ρ_s(ℤ - t)`; numbers of rounds -/

public section

open Real

namespace QL.Draw

variable {q t e : ℝ}

theorem log_div_pi_le {k n : ℕ} (hk : k ≤ n) (hn : 1 ≤ n) : log (2 * k + 4) / π ≤ n := by logs

/-- The series without the terms with `x^(j²) < e^(-π h²)`. -/
@[expose] noncomputable def thetaCut (q t : ℝ) (h : ℕ) : ℝ :=
  1 + 2 * ∑ j ∈ Finset.range (2 * h), if q * (j + 1) ^ 2 ≤ h ^ 2 then intThetaTerm q t j else 0

theorem abs_thetaCut_le (q t : ℝ) (h : ℕ) : |thetaCut q t h| ≤ thetaCut q 0 h ∧ 1 ≤ thetaCut q 0 h := by
  have termwise : |∑ j ∈ Finset.range (2 * h), if q * (j + 1) ^ 2 ≤ h ^ 2 then intThetaTerm q t j else 0| ≤
      ∑ j ∈ Finset.range (2 * h), if q * (j + 1) ^ 2 ≤ h ^ 2 then intThetaTerm q 0 j else 0 :=
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => by split <;> simp [abs_intThetaTerm_le_zero])
  rw [abs_le] at termwise ⊢
  unfold thetaCut
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith

theorem abs_thetaCut_sub_le (hq : 0.49 ≤ q) (t : ℝ) (h : ℕ) :
    |thetaCut q t h - intTheta q t| ≤ 4 * exp (-π * (h ^ 2 / 2)) := by
  have q0 : 0 < q := by linarith
  let P (j : ℕ) : Prop := q * (j + 1) ^ 2 ≤ h ^ 2
  have kept : HasSum (fun j => if P j then intThetaTerm q t j else 0)
      (∑ j ∈ Finset.range (2 * h), if P j then intThetaTerm q t j else 0) := by
    refine hasSum_sum_of_ne_finset_zero fun j hj => ite_eq_right fun (c : _ ≤ _) => ?_
    have : (2 * h : ℝ) ≤ j := by exact_mod_cast not_lt.1 (Finset.mem_range.not.1 hj)
    nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg ((j : ℝ) + 1))]
  have omitted := kept.sub (summable_intThetaTerm q0 t).hasSum
  have majorant := (summable_intThetaTerm_zero (half_pos q0)).hasSum.mul_left (exp (-π * (h ^ 2 / 2)))
  have le := omitted.norm_le_of_bounded majorant fun j => by
    by_cases c : P j
    · simp only [c, ite_true, sub_self, norm_zero]
      exact mul_nonneg (exp_pos _).le ((abs_nonneg _).trans (abs_intThetaTerm_le_zero _ 0 j))
    · simp only [c, ite_false, zero_sub, norm_neg]
      refine (abs_intThetaTerm_le_zero q t j).trans ?_
      simp only [intThetaTerm, mul_zero, cos_zero, mul_one, ← exp_add, exp_le_exp]
      nlinarith [mul_pos pi_pos (sub_pos.2 (not_le.1 c))]
  have sum_le : ∑' j, intThetaTerm (q / 2) 0 j ≤ 2 := by
    grw [tsum_intThetaTerm_zero_le (half_pos q0)]
    logs [exp (-π * (q / 2)) ≤ 2 / 3]
  rw [thetaCut, intTheta, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_two, ← norm_eq_abs]
  logs

private theorem abs_div_sub_div_le {a b A B : ℝ} (ha : |a - A| ≤ e) (hb : |b - B| ≤ e) (one_le : 1 ≤ b) (h0 : 0 ≤ A)
    (le : A ≤ B) (pos : 0 < B) : |a / b - A / B| ≤ 2 * e := by
  exact (norm_div_sub_le (F := ℝ) (α := e) (by rwa [div_mul_cancel₀ _ pos.ne']) hb one_pos
    (one_le.trans (le_abs_self _))).trans (by rw [Real.norm_of_nonneg (div_nonneg h0 pos.le)]; logs [0 ≤ e])

/-- The quotients `S(t) / S(0)` without the omitted terms. -/
theorem abs_ratio_sub_le (hq : 0.49 ≤ q) (h0 : 0 ≤ intTheta q t) (h : ℕ) :
    |thetaCut q t h / thetaCut q 0 h - intTheta q t / intTheta q 0| ≤ 8 * exp (-π * (h ^ 2 / 2)) := by
  have one_le : 1 ≤ intTheta q 0 := by
    unfold intTheta
    linarith [(abs_nonneg _).trans (abs_tsum_intThetaTerm_le (by linarith : 0 < q) 0)]
  exact (abs_div_sub_div_le (abs_thetaCut_sub_le hq t h) (abs_thetaCut_sub_le hq 0 h) (abs_thetaCut_le q t h).2 h0
    (intTheta_le_zero (by linarith) t) (by linarith)).trans_eq (by ring)

/-- The sum `ρ_s(ℤ - t)` itself, over the integers within `h` of `⌊t⌋`. -/
@[expose] noncomputable def massCut (q t : ℝ) (h : ℕ) : ℝ :=
  ∑ z ∈ Finset.Icc (⌊t⌋ - h) (⌊t⌋ + h), exp (-π * ((z - t) ^ 2 / q))

/-- For `s < 1` the sum decays fast ([BLPRS13], end of Section 5.2). -/
private theorem abs_massCut_sub_le (q0 : 0 < q) (hq : q < 1) (t : ℝ) (h : ℕ) :
    |massCut q t h - intMass √q t| ≤ 4 * exp (-π * (h ^ 2 / 2)) := by
  let W := Finset.Icc (⌊t⌋ - h) (⌊t⌋ + h)
  have all {r : ℝ} (pos : 0 < r) : HasSum (fun z : ℤ => exp (-π * ((z - t) ^ 2 / r))) (intMass √r t) := by
    simpa only [intMass, gaussianSum, sq_sqrt pos.le] using (gaussSummable_int (sqrt_pos.2 pos) t).hasSum
  have kept : HasSum (fun z : ℤ => if z ∈ W then exp (-π * ((z - t) ^ 2 / q)) else 0) (massCut q t h) :=
    (Finset.sum_ite_of_true (s := W) (fun _ => id) ..).subst (motive := HasSum _)
      (hasSum_sum_of_ne_finset_zero fun _ outside => ite_eq_right outside)
  have tail := (kept.sub (all q0)).norm_le_of_bounded ((all two_pos).mul_left (exp (-π * (h ^ 2 / 2)))) fun z => by
    split_ifs with inside
    · rw [sub_self, norm_zero]
      positivity
    have far : (h : ℝ) ≤ |z - t| := by
      obtain below | above := not_and_or.1 (Finset.mem_Icc.not.1 inside)
      · have : (z : ℝ) < ⌊t⌋ - h := mod_cast not_le.1 below
        exact le_abs.2 (.inr (by linarith [Int.floor_le t]))
      · have : (⌊t⌋ + h + 1 : ℝ) ≤ z := mod_cast not_le.1 above
        exact le_abs.2 (.inl (by linarith [Int.lt_floor_add_one t]))
    have square : (h : ℝ) ^ 2 ≤ (z - t) ^ 2 := sq_le_sq.2 (by simpa using far)
    rw [zero_sub, norm_neg, norm_of_nonneg (exp_pos _).le]
    logs [le_div_self (sq_nonneg (z - t)) q0 hq.le]
  have wide : intMass √2 t ≤ 4 := (intMass_le_one_add (by positivity) t).trans (by linarith [sqrt_two_lt_three_halves])
  rw [mul_comm]
  exact tail.trans (by gcongr)

theorem abs_massRatio_sub_le (q0 : 0 < q) (hq : q < 1) (t : ℝ) (h : ℕ) :
    |massCut q t h / massCut q 0 h - intMass √q t / intMass √q 0| ≤ 8 * exp (-π * (h ^ 2 / 2)) := by
  have pos := sqrt_pos.2 q0
  have one_le : 1 ≤ massCut q 0 h := le_of_eq_of_le (by simp)
    (Finset.single_le_sum (a := 0) (fun _ _ => (exp_pos _).le) (by simp))
  exact (abs_div_sub_div_le (abs_massCut_sub_le q0 hq t h) (abs_massCut_sub_le q0 hq 0 h) one_le (intMass_pos pos t).le
    (intMass_le_zero pos t) (intMass_pos pos 0)).trans_eq (by ring)

end QL.Draw

namespace QL.Klein

open Draw

variable {k : ℕ} {c : (Fin k → ℤ) → Fin k → ℝ}

/-- The probability `keep` without the small terms of the series. -/
theorem abs_cut_sub_keep_le {q : Fin k → ℝ} (hq : ∀ i, log (2 * k + 4) / π ≤ q i) (z) (h : ℕ) :
    |∏ i, thetaCut (q i) (c z i) h / thetaCut (q i) 0 h - keep (fun i => √(q i)) c z| ≤
    k * (8 * exp (-π * (h ^ 2 / 2))) := by
  have cut_le i : |thetaCut (q i) (c z i) h / thetaCut (q i) 0 h| ≤ 1 := by
    obtain ⟨le, one_le⟩ := abs_thetaCut_le (q i) (c z i) h
    rw [abs_div, abs_of_pos (one_pos.trans_le one_le)]
    exact div_le_one_of_le₀ le (zero_le_one.trans one_le)
  have full_le i : |intTheta (q i) (c z i) / intTheta (q i) 0| ≤ 1 := by
    rw [abs_of_pos (div_pos (theta_pos hq ..) (theta_pos hq ..))]
    exact (div_le_one (theta_pos hq ..)).2 (intTheta_mem i.pos (hq i) _).2.1
  have near i := abs_ratio_sub_le (le_of_log_le i.pos (hq i)) (theta_pos hq i (c z i)).le h
  rw [keep_eq hq]
  refine (Finset.norm_prod_sub_prod_le (R := ℝ) le_rfl (fun i _ => by exact cut_le i)
    fun i _ => by exact full_le i).trans ?_
  rw [one_pow, one_mul]
  simpa using Finset.sum_le_card_nsmul .univ _ _ fun i _ => near i

theorem le_exp_neg_two : 0.135 ≤ exp (-2) := by interval

/-- `5 n` iterations fail with probability at most `2⁻ⁿ`. -/
theorem one_sub_pow_le {a : ℝ} (ha : a ∈ Set.Icc (exp (-2)) 1) (n : ℕ) : (1 - a) ^ (5 * n) ≤ 2⁻¹ ^ n := by
  have nonneg : 0 ≤ 1 - a := sub_nonneg.2 ha.2
  have five : (1 - a) ^ 5 ≤ 0.865 ^ 5 := by gcongr; linarith [ha.1, le_exp_neg_two]
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (five.trans (by norm_num)) n

end QL.Klein

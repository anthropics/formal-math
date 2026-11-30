/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import all QLStatement.P01.Three.Numbers
import all QLStatement.P01.Lemmas.Three.Slack
import QL.P01.Boot.Params
import QL.P01.Numbers.Near
public import QLStatement.P01.Lemmas.Three.Slack
import QL.P01.Shape.Basic
import QL.Num.Logs.Basic

/-! The order of the constants of Part 3 (Remark 23.7): a chain of natural numbers, each of which meets conditions in
the preceding ones only. Their values are in `Const.values`; proofs use the lemmas below. -/

public section

open Real

namespace QL

section Delta

variable {N δ D : ℕ}

theorem two_le_lg (hD : 4 ≤ D) : 2 ≤ logb 2 D := le_logb_of_two_pow_le (k := 2) (mod_cast hD)

/-- Δ = 2^{δ²} N lg D ≥ 2 · 2^{δ²} N. -/
theorem two_mul_le_Delta (hD : 4 ≤ D) : 2 ^ δ ^ 2 * N * 2 ≤ Delta N δ D :=
  mul_le_mul_of_nonneg_left (two_le_lg hD) (by positivity)

/-- Δ ≥ 32 N, as δ² ≥ 4. -/
theorem mul_le_Delta (hδ : 2 ≤ δ) (hD : 4 ≤ D) : 32 * N ≤ Delta N δ D :=
  calc (32 * N : ℝ) = 2 ^ 2 ^ 2 * N * 2 := by ring
    _ ≤ 2 ^ δ ^ 2 * N * 2 := by gcongr; exact one_le_two
    _ ≤ _ := two_mul_le_Delta hD

theorem le_Delta (hN : 1 ≤ N) (hδ : 2 ≤ δ) (hD : 4 ≤ D) : 32 ≤ Delta N δ D :=
  (le_mul_of_one_le_right (by norm_num) (mod_cast hN)).trans (mul_le_Delta hδ hD)

/-- PAPER. The text before (22.1): log Δ = O(log 2N + δ² + log log D), with the constant one and even δ² log 2 in place
of δ². -/
theorem log_Delta_le (hN : 1 ≤ N) (hD : 4 ≤ D) :
    log (Delta N δ D) ≤ log (2 * N) + δ ^ 2 * log 2 + log (log D) := by
  have lg_pos : 0 < logb 2 D := two_pos.trans_le (two_le_lg hD)
  have log_pos : 0 < log D := log_pos (by norm_cast; omega)
  have lg_le : logb 2 D ≤ 2 * log D := by logs
  calc log (Delta N δ D) ≤ log (2 ^ δ ^ 2 * N * (2 * log D)) := by unfold Delta; gcongr
    _ = log (2 * N * 2 ^ δ ^ 2 * log D) := by ring_nf
    _ = _ := by rw [log_mul (by positivity) log_pos.ne', log_mul (by positivity) (by positivity), log_pow, Nat.cast_pow]

end Delta

namespace Const

@[sign] theorem six_le_Ca : 6 ≤ Ca := by
  unfold Ca
  generalize Cc = c
  have := (23 * c).two_pow_pos
  rw [pow_add]
  omega

theorem cast_Ca : (Ca : ℝ) = 2 ^ 880 := (Nat.cast_pow 2 (23 * Cc + 6)).trans (congrArg₂ _ Nat.cast_ofNat rfl)

/-- The choice of C_a in the proof of Proposition 23.5 (a), for C_c = 38. -/
theorem le_Ca : 2 * exp (1 + 16 * Cc) ≤ Ca :=
  calc 2 * exp (1 + 16 * Cc) ≤ 2 * exp ((879 : ℕ) * log 2) := by
        gcongr
        rw [Cc]
        push_cast
        linarith [log_two_gt_d9]
    _ = Ca := by rw [exp_nat_mul, exp_log two_pos, ← pow_succ', cast_Ca]

theorem le_CTheta : 152 ≤ CTheta := by decide

section Theta

variable {N δ D : ℕ} (hN : 1 ≤ N) (hδ : 2 ≤ δ) (hD : 4 ≤ D) {a₀ Θ : ℝ}

include hN in
/-- a_0 ≤ 4 C_a Θ_0(N)⁴ ≤ 2^899 N⁸, as C_a = 2^880 and Θ_0(N) ≤ 17 N². -/
private theorem a₀_le_mul (ha : Near a₀ (Ca * Theta0 N N ^ 4)) : a₀ ≤ 2 ^ 899 * (N : ℝ) ^ 8 := by
  have log_le : log (2 * (N : ℝ) * N) ≤ N ^ 2 := by logs [sq_nonneg ((N : ℝ) - 1)]
  have Theta0_le : Theta0 N N ≤ 17 * N * N := by
    unfold Theta0
    gcongr
    exact sqrt_le_iff.2 ⟨N.cast_nonneg, log_le⟩
  have Theta0_pos := Theta0_pos (N := N) (mZ := N) (mod_cast hN) (mod_cast hN)
  calc a₀ ≤ 4 * (Ca * (17 * N * N) ^ 4) := ha.le_four.trans (by gcongr)
    _ = 4 * 17 ^ 4 * (Ca * N ^ 8) := by ring
    _ ≤ 2 ^ 19 * (Ca * N ^ 8) := by gcongr; norm_num
    _ = _ := by rw [cast_Ca, ← mul_assoc, ← pow_add]

include hN hδ hD in
/-- 2^{δ²} a_0 ≤ 2^33 Δ^174, as 2^{δ²} N ≤ Δ/2, N ≤ Δ/32 and 32 ≤ Δ. -/
private theorem two_pow_mul_le_pow (ha : Near a₀ (Ca * Theta0 N N ^ 4)) :
    2 ^ δ ^ 2 * a₀ ≤ 2 ^ 33 * Delta N δ D ^ 174 := by
  have le_Δ := le_Delta hN hδ hD
  calc 2 ^ δ ^ 2 * a₀ ≤ 2 ^ δ ^ 2 * (2 ^ 899 * (N : ℝ) ^ 8) := by gcongr; exact a₀_le_mul hN ha
    _ = 2 ^ 33 * (32 ^ 166 * (2 ^ δ ^ 2 * N * 2) * (32 * N) ^ 7) := by
        rw [show (32 : ℝ) = 2 ^ 5 by norm_num, show 899 = 33 + 5 * 166 + 1 + 5 * 7 from rfl]
        simp only [pow_add, pow_mul, mul_pow]
        generalize ((2 : ℝ) ^ 5) ^ 166 = x
        ring
    _ ≤ 2 ^ 33 * (Delta N δ D ^ 166 * Delta N δ D * Delta N δ D ^ 7) := by
        gcongr
        exacts [two_mul_le_Delta hD, mul_le_Delta hδ hD]
    _ = _ := by ring

include hN hδ hD in
/-- The text after Convention 22.3, for a_0. -/
theorem a₀_le_Delta_pow (ha : Near a₀ (Ca * Theta0 N N ^ 4)) : a₀ ≤ Delta N δ D ^ 181 := by
  have le_Δ := le_Delta hN hδ hD
  calc a₀ ≤ 2 ^ δ ^ 2 * a₀ := le_mul_of_one_le_left ha.pos.le (one_le_pow₀ one_le_two)
    _ ≤ 2 ^ 33 * Delta N δ D ^ 174 := two_pow_mul_le_pow hN hδ hD ha
    _ ≤ 32 ^ 7 * Delta N δ D ^ 174 := by gcongr; norm_num
    _ ≤ Delta N δ D ^ 7 * Delta N δ D ^ 174 := by gcongr
    _ = _ := by ring

/-- PAPER. The text after Definition 22.2: the inequality Θ^{1/8} ≥ c Δ^c, for c = 87/4, holds by the choice of C_Θ. -/
theorem root_le (hN : 1 ≤ N) (hδ : 2 ≤ δ) (hD : 4 ≤ D) (hΘ : Delta N δ D ^ CTheta ≤ Θ) :
    87 / 4 * Delta N δ D ^ (87 / 4 : ℝ) ≤ Θ ^ (1 / 8 : ℝ) := by
  have le_Δ := le_Delta hN hδ hD
  have pos : 0 < Delta N δ D := by linarith
  calc _ ≤ Delta N δ D * Delta N δ D ^ (87 / 4 : ℝ) := by gcongr; linarith
    _ = (Delta N δ D ^ CTheta) ^ (1 / 8 : ℝ) := by
        rw [← rpow_natCast, ← rpow_mul pos.le, mul_comm, ← rpow_add_one pos.ne', CTheta]
        norm_num
    _ ≤ _ := by gcongr

/-- The eighth power of Θ^{1/8} ≥ c Δ^c, for c = 87/4. -/
theorem pow_le_of_root {Δ : ℝ} (hΔ : 0 ≤ Δ) (hΘ : 0 ≤ Θ) (root : 87 / 4 * Δ ^ (87 / 4 : ℝ) ≤ Θ ^ (1 / 8 : ℝ)) :
    2 ^ 33 * Δ ^ 174 ≤ Θ :=
  calc _ ≤ (87 / 4) ^ 8 * Δ ^ 174 := by gcongr; norm_num
    _ = (87 / 4 * Δ ^ (87 / 4 : ℝ)) ^ 8 := by
        rw [mul_pow, ← rpow_natCast (Δ ^ _), ← rpow_mul hΔ, ← rpow_natCast Δ]
        norm_num
    _ ≤ (Θ ^ (1 / 8 : ℝ)) ^ 8 := by gcongr
    _ = Θ := by rw [← rpow_natCast, ← rpow_mul hΘ]; norm_num

include hN hδ hD in
/-- The bound Θ ≥ 2^{δ²} a_0 follows from Θ^{1/8} ≥ c Δ^c (the text after Definition 22.2). -/
theorem two_pow_mul_le_of_root (ha : Near a₀ (Ca * Theta0 N N ^ 4)) (hΘ : 0 ≤ Θ)
    (root : 87 / 4 * Delta N δ D ^ (87 / 4 : ℝ) ≤ Θ ^ (1 / 8 : ℝ)) : 2 ^ δ ^ 2 * a₀ ≤ Θ :=
  (two_pow_mul_le_pow hN hδ hD ha).trans (pow_le_of_root (by linarith [le_Delta hN hδ hD]) hΘ root)

/-- PAPER. The text after Definition 22.2: Θ ≥ 2^{δ²} a_0. This bound determines C_Θ; it is used in Remark 23.9. -/
theorem two_pow_mul_le_theta (hN : 1 ≤ N) (hδ : 2 ≤ δ) (hD : 4 ≤ D) (ha : Near a₀ (Ca * Theta0 N N ^ 4))
    (hΘ : Near Θ (Delta N δ D ^ CTheta)) :
    2 ^ δ ^ 2 * a₀ ≤ Θ := two_pow_mul_le_of_root hN hδ hD ha hΘ.pos.le (root_le hN hδ hD hΘ.le)

end Theta

theorem CQ_eq : 22 * CTheta = CQ := by unfold CQ; rfl

/-- PAPER. (22.1), for c_Q = 22 log Θ and C = C_Θ. -/
theorem cQ_le {N δ D C : ℕ} (hN : 1 ≤ N) (hδ : 2 ≤ δ) (hD : 4 ≤ D) (hC : 3 ≤ C) {Θ : ℝ}
    (h : Near Θ (Delta N δ D ^ C)) :
    0 ≤ 22 * log Θ ∧ 22 * log Θ ≤ (22 * C : ℕ) * (log (2 * N) + δ ^ 2 + log (log D)) := by
  have le_Δ := le_Delta hN hδ hD
  have log_four_le : log 4 ≤ C * (δ ^ 2 * (1 - log 2)) :=
    calc log 4 ≤ 3 * (2 ^ 2 * (1 - log 2)) := by linarith [log_le_sub_one_of_pos four_pos, log_two_lt_d9]
      _ ≤ _ := by
          have nonneg : 0 ≤ 1 - log 2 := by linarith [log_two_lt_d9]
          gcongr <;> norm_cast
  have log_le : log Θ ≤ C * (log (2 * N) + δ ^ 2 + log (log D)) :=
    calc log Θ ≤ C * log (Delta N δ D) + log 4 := log_pow (Delta N δ D) C ▸ h.log_le
      _ ≤ C * (log (2 * N) + δ ^ 2 * log 2 + log (log D)) + C * (δ ^ 2 * (1 - log 2)) := by
          gcongr
          exact log_Delta_le hN hD
      _ = _ := by ring
  refine ⟨mul_nonneg (by norm_num) (log_nonneg ((one_le_pow₀ (by linarith)).trans h.le)), ?_⟩
  push_cast
  linarith

theorem Cm_pos : 0 < Cm := by decide

/-- The values of the constants; C_a = 2^880. -/
theorem values : Cz = 6 ∧ Cc = 38 ∧ CTheta = 182 ∧ CQ = 4004 ∧ Cm = 3400 ∧ CM = 27700000 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem boot_good : boot.Good := by
  obtain ⟨hz, hc, -, hQ, hm, hM⟩ := values
  have log_Cm := log_le_log_add (x := 4 * 3400) (c := 2 ^ 14) (by norm_num) (by norm_num)
  have log_CM := log_le_log_add (x := 27700000 + 3) (c := 2 ^ 25) (by norm_num) (by norm_num)
  have log_two := log_two_lt_d9
  rw [log_pow] at log_Cm log_CM
  simp only [boot, hz, hc, hQ, hm, hM, Nat.cast_ofNat] at *
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Boot.cRoot (by norm_num) (by norm_num),
    Boot.cExponent (by norm_num) (by norm_num) (by linarith),
    Boot.params_of_le (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by linarith) (by norm_num)⟩

/-- For given N, δ and η one chooses m_c, M and D, then Δ, Θ and c_Q = 22 log Θ (Remark 23.7). -/
@[expose] noncomputable def setting {N δ : ℕ} {η : ℝ} (hN : 1 ≤ N) (hδ : 2 ≤ δ) (h0 : 0 < η) (h1 : η ≤ 1)
    {mc M : ℕ} {Θ : ℝ} (hmc : Near mc (Boot.mcBound Cm N δ η)) (hM : Near M (exp (CM * Boot.bigL N δ η)))
    (hΘ : Near Θ (Delta N δ (16 * tau δ * M) ^ CTheta)) : Boot.Setting boot N δ η :=
  have hD : 4 ≤ 16 * tau δ * M := by
    have : 0 < M := by exact_mod_cast hM.pos
    nlinarith [tau_pos hδ]
  have h := cQ_le hN hδ hD (le_trans (by norm_num) le_CTheta) hΘ
  ⟨mc, M, 22 * log Θ, hN, hδ, h0, h1, hmc, hM, h.1, by have := h.2; rwa [CQ_eq] at this⟩

end Const

end QL

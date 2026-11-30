/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P04.Prelim.Par
public import QLStatement.P04.Main
import QL.Num.Logs.Basic
import Crypto.Util.Sqrt

/-! # Paper 4: sizes of the parameters, running times and approximation factors -/

public section

namespace QL.P04

open Real

attribute [sign] End.Numbers.Basic End.Moduli.dim_pos

/-! ## The sizes of the parameters in the proofs of Theorems 1.2 and 1.3 and in Remark 7.16 -/

/-- The first summand of `T₀` lies between `√(ln n)` and `ln n`. -/
theorem lnLead_mem (s : Bool) {n : ℕ} (hn : 3 ≤ n) : 1 ≤ lnLead s n ∧ √(log n) ≤ lnLead s n ∧ lnLead s n ≤ log n := by
  cases s <;> logs [lnLead, cond, 1 ≤ log n]

private theorem clog_le_log {n : ℕ} (hn : 3 ≤ n) : Nat.clog 2 n ≤ 3 * log n := by logs

namespace Par

variable {P : Par}

private theorem one_le_log_div : 1 ≤ log (4 / P.α) := by logs [P.α_lt]

theorem h_pos : 0 < P.h :=
  Nat.ceil_pos.2 (by logs [P.two_le_n, P.one_le_k, P.α_pos, P.α_lt])

private theorem logb_ms_le : logb 2 P.ms ≤ 14 + 8 * log (P.m * P.p) := by logs [ms_le (P := P)]

section

variable (hn : 3 ≤ P.n)
include hn

private theorem three_le_nk : 3 ≤ P.n * P.k * log (4 / P.α) := by logs [P.one_le_log_div]

private theorem three_le_logb : 3 ≤ logb 2 (4 * P.n * P.k / P.α) := by logs [P.α_lt]

private theorem lgM_le_log : P.lgM ≤ 34 * log (P.n * P.k * log (4 / P.α)) := by
  have M_lt : (2 : ℝ) ^ P.lgM < 2 * (2 ^ 30 * P.n * P.k * logb 2 (4 / P.α)) := mod_cast P.le_M.2
  logs [P.one_le_log_div, @two_le_log P, logb 2 (4 / P.α) ≤ 2 * log (4 / P.α)]

private theorem h_le_logb : P.h ≤ 2 ^ 2 * logb 2 (4 * P.n * P.k / P.α) := by
  logs [three_le_logb hn, 0 ≤ logb 2 (200 * P.n * P.k / P.α), h]

private theorem lgW_le_log : P.lgW ≤ 129 * log (logb 2 (4 * P.n * P.k / P.α)) := by
  have lgW_le : (P.lgW : ℝ) ≤ logb 2 (2 ^ 80 * P.h ^ 12) + 1 := mod_cast (Real.clog_bounds 2 (C₂ * P.h ^ 12)).2.le
  logs [h_pos (P := P), h_le_logb hn, three_le_logb hn]

/-- `log₂(m_*/ε) ≤ C λ` for the first reduction. -/
theorem Fine.logb_le (h : P.Fine) :
    logb 2 (P.ms / P.eps) ≤ 1000 * (P.k * log (P.n * P.k * log (4 / P.α)) + log (P.m * P.p)) := by
  have lg_le : (P.lg : ℝ) ≤ 22 * P.k * P.lgM := mod_cast h.le
  logs [logb_eq (P := P), P.logb_ms_le, lgM_le_log hn, one_le_log (three_le_nk hn)]

/-- `log₂(m_*/ε) ≤ C λ` for the second reduction. -/
theorem Coarse.logb_le (h : P.Coarse) : logb 2 (P.ms / P.eps) ≤
    1000 * (log (P.n * P.k * log (4 / P.α)) + P.k * log (logb 2 (4 * P.n * P.k / P.α)) + log (P.m * P.p)) := by
  have lg_le : (P.lg : ℝ) ≤ 20 * P.lgM + 2 * P.k * P.lgW := mod_cast h.le
  have one_le := one_le_log (three_le_logb hn)
  grw [lgM_le_log hn, lgW_le_log hn] at lg_le
  logs [logb_eq (P := P), P.logb_ms_le, one_le_log (three_le_nk hn)]

private theorem lead_le_lnLead : P.lead ≤ 80 * lnLead P.sharp P.n := by
  have clog_le := clog_le_log hn
  unfold lead lnLead
  cases P.sharp <;> simp only [Bool.false_eq_true, ite_false, ite_true, cond]
  · logs
  · logs [1 ≤ √(log P.n), √((200 * (Nat.clog 2 P.n + 1) : ℕ) : ℝ) ≤ 30 * √(log P.n)]

end

variable {A : ℕ} {l : ℝ}

/-- `T ≤ C (ln n + √λ)`, and `T ≤ C (√(ln n) + √λ)` for Remark 1.5. -/
theorem T_le (hn : 3 ≤ P.n) (hl : 1 ≤ l) (h : logb 2 (P.ms / P.eps) ≤ A * l) :
    P.T ≤ (168 + 2 * A) * (lnLead P.sharp P.n + √l) := by
  have clog_le : (Nat.clog 2 (8 * P.ms * 2 ^ P.lg) : ℝ) ≤ ((A + 4) * √l) ^ 2 :=
    calc (Nat.clog 2 (8 * P.ms * 2 ^ P.lg) : ℝ) ≤ 4 + logb 2 (P.ms / P.eps) := by rw [logb_eq]; logs
      _ ≤ (A + 4) * l := by linarith
      _ ≤ _ := by logs
  have lead_pos : 0 ≤ lnLead P.sharp P.n := zero_le_one.trans (lnLead_mem _ hn).1
  calc (P.T : ℝ) ≤ 2 * (P.lead + √(Nat.clog 2 (8 * P.ms * 2 ^ P.lg))) := P.pow_T.2.le
    _ ≤ 2 * (80 * lnLead P.sharp P.n + (A + 4) * √l) := by
        gcongr
        exacts [lead_le_lnLead hn, sqrt_le_of_le_sq (by positivity) clog_le]
    _ ≤ _ := by nlinarith [sqrt_nonneg l, mul_nonneg A.cast_nonneg lead_pos]

/-- `m_*/ε ≤ e^(C λ)` -/
theorem budget_le {u : ℕ} (hl : 0 ≤ l) (h : logb 2 (P.ms / P.eps) ≤ A * l) (hu : exp l ≤ u) :
    P.ms * 2 ^ P.lg ≤ u ^ A := by
  logs [logb_eq (P := P)]

/-- PAPER. P04, proofs of Theorem 1.3, and of Theorem 1.2: if `m_*/ε ≤ u`, then the bound `1/ε` for the estimates and
steps, the number `ε⁻³` of repetitions in an estimate, and `m_*` are at most `u³`. -/
theorem counts_le {u : ℕ} (h : P.ms * 2 ^ P.lg ≤ u) : 2 ^ P.lg ≤ u ^ 3 ∧ 2 ^ (3 * P.lg) ≤ u ^ 3 ∧ P.ms ≤ u ^ 3 := by
  logs [ms_pos (P := P)]

/-- If (Large rank) fails, then `n ≤ C λ`. -/
theorem rank_le_of_small (small : ¬P.LargeRank) (h : logb 2 (P.ms / P.eps) ≤ A * l) : P.n ≤ (C₁ * A : ℕ) * l :=
  calc (P.n : ℝ) ≤ C₁ * logb 2 (P.ms / P.eps) := (not_le.1 small).le
    _ ≤ C₁ * (A * l) := by gcongr
    _ = _ := by rw [Nat.cast_mul, mul_assoc]

/-- `2^n ≤ e^(C λ)` if `n ≤ C λ`. -/
theorem two_pow_le_pow {n u : ℕ} (h : n ≤ A * l) (hu : exp l ≤ u) : 2 ^ n ≤ u ^ A := by logs

end Par

namespace End

namespace Numbers

variable {x : Numbers} {h : x.Basic} {b : Bool}

theorem fine_fine : (x.fine h b).Fine := rfl

theorem coarse_coarse : (x.coarse h b).Coarse := rfl

theorem Basic.sq (h : x.Basic) : (x.a : ℝ) = x.α ^ 2 := (sq_sqrt (sqrt_pos.1 h.pos).le).symm

theorem Basic.one_le_n (h : x.Basic) : 1 ≤ x.n := le_trans (by norm_num) h.n

theorem Bounded.mono {c c' : ℝ} (h : x.Basic) (H : x.Bounded c') (le : c' ≤ c) : x.Bounded c := by
  obtain ⟨k_le, m_le, p_le, inv_le⟩ := H
  have pow_le : (x.n : ℝ) ^ c' ≤ x.n ^ c := rpow_le_rpow_of_exponent_le (mod_cast h.one_le_n) le
  exact ⟨k_le.trans pow_le, m_le.trans pow_le, p_le.trans pow_le, inv_le.trans pow_le⟩

/-! ### The approximation factors -/

variable {lg C D : ℕ} {T₀ : ℝ}

/-- The factor depends on `T₀` at most quadratically. -/
theorem factor_le_of_le (h : x.Basic) {D T T' : ℝ} (hD : 1 ≤ D) (h₀ : 0 ≤ T) (h₀' : 0 ≤ T') (le : T ≤ D * T') :
    x.factor T ≤ D ^ 2 * x.factor T' := by logs [factor]

/-- `γ` is at most the approximation factor of Theorem 1.3, by (3.3). -/
theorem γ_le (hD : 1 ≤ D) (h₀ : 0 ≤ T₀) (hT : (x.par h lg b).T ≤ D * T₀) :
    (x.par h lg b).γ ≤ (10 ^ 4 * D ^ 2 : ℕ) * x.factor T₀ := by
  have γ_le : ((x.par h lg b).γ : ℝ) ≤
      10 ^ 4 * (x.par h lg b).T * √(x.k * x.n) * ((x.par h lg b).T / x.α) ^ (1 / x.k : ℝ) := Par.γ_le
  logs [factor_le_of_le h (Nat.one_le_cast.2 hD) (by positivity) h₀ hT, factor]

/-- P04, after Theorem 1.3 and the proof of Theorem 1.2: `√n γ` is at most the approximation factor of Theorem 1.2. -/
theorem sqrt_mul_γ_le (hD : 1 ≤ D) (h₀ : 0 ≤ T₀) (hT : (x.par h lg b).T ≤ D * T₀) :
    √x.n * (x.par h lg b).γ ≤ (10 ^ 4 * D ^ 2 : ℕ) * √x.n * x.factor T₀ := by
  grw [γ_le hD h₀ hT, mul_left_comm, mul_assoc]

theorem sqrt_le_factor (h : x.Basic) (h₀ : 1 ≤ T₀) : √x.n ≤ x.factor T₀ := by logs [h.lt, factor]

@[sign] theorem one_le_factor (h : x.Basic) (h₀ : 1 ≤ T₀) : 1 ≤ x.factor T₀ :=
  (one_le_sqrt.2 (mod_cast h.one_le_n)).trans (sqrt_le_factor h h₀)

theorem one_le_add (h : x.Basic) (y : ℝ) (s : Bool := false) : 1 ≤ lnLead s x.n + √y :=
  le_add_of_le_of_nonneg (lnLead_mem s h.n).1 (sqrt_nonneg y)

/-! ### The numbers `λ` of Remark 7.16 -/

theorem one_le_lamFine (h : x.Basic) : 1 ≤ x.lamFine := by
  have first : 1 ≤ log (x.n * x.k * log (4 / x.α)) := one_le_log ((x.fine h).three_le_nk h.n)
  logs [lamFine]

theorem one_le_lamCoarse (h : x.Basic) : 1 ≤ x.lamCoarse := by
  have first : 1 ≤ log (x.n * x.k * log (4 / x.α)) := one_le_log ((x.fine h).three_le_nk h.n)
  have second : 1 ≤ log (logb 2 (4 * x.n * x.k / x.α)) := one_le_log ((x.fine h).three_le_logb h.n)
  logs [lamCoarse, 0 ≤ log (x.m * x.p)]

/-- `ln(kn) + ln m ≤ λ`, so `kn` and `m` are at most `e^λ`. -/
theorem log_le_lam (h : x.Basic) :
    log (x.k * x.n) + log x.m ≤ x.lamFine ∧ log (x.k * x.n) + log x.m ≤ x.lamCoarse := by
  have rate : 1 ≤ log (4 / x.α) := (x.fine h).one_le_log_div
  have second : 1 ≤ log (logb 2 (4 * x.n * x.k / x.α)) := one_le_log ((x.fine h).three_le_logb h.n)
  logs [lamFine, lamCoarse]

section

variable (h) {c : ℕ} (H : x.Bounded c)
include h H

private theorem log_four_le : log (4 * x.n * x.k / x.α) ≤ (2 * c + 3) * log x.n := by
  obtain ⟨k_le, -, -, inv_le⟩ := H
  logs

private theorem log_nk_le : log (x.n * x.k * log (4 / x.α)) ≤ (2 * c + 3) * log x.n := by
  have rate : 1 ≤ log (4 / x.α) := (x.fine h).one_le_log_div
  logs [log_four_le h H]

/-- `M ≤ n^C` -/
private theorem M_le : (x.par h 0).M ≤ x.n ^ (24 * (2 * c + 3)) := by
  have lgM_le : (x.par h 0).lgM ≤ 34 * log (x.n * x.k * log (4 / x.α)) := (x.par h 0).lgM_le_log h.n
  logs [Par.M, log_nk_le h H]

private theorem lgM_le : (x.par h 0).lgM ≤ 35 * (2 * c + 3) * log x.n := by
  have M_le : 2 ^ (x.par h 0).lgM ≤ x.n ^ (24 * (2 * c + 3)) := M_le h H
  logs

/-- `h ≤ C ln n` -/
private theorem h_le : (x.par h 0).h ≤ 8 * (2 * c + 3) * log x.n := by
  have h_le : (x.par h 0).h ≤ 2 ^ 2 * logb 2 (4 * x.n * x.k / x.α) := (x.par h 0).h_le_logb h.n
  logs [log_four_le h H]

private theorem lgW_le : (x.par h 0).lgW ≤ 2500 * (2 * c + 3) * log (log x.n) := by
  have le_log_log : 1 / 40 ≤ log (log x.n) := by logs [1.09 ≤ log x.n]
  calc ((x.par h 0).lgW : ℝ) ≤ logb 2 (2 ^ 80 * (x.par h 0).h ^ 12) + 1 :=
        mod_cast (Real.clog_bounds 2 (C₂ * (x.par h 0).h ^ 12)).2.le
    _ ≤ 117 + 17.4 * log (2 * c + 3) + 17.4 * log (log x.n) := by
        logs [Par.h_pos (P := x.par h 0), h_le h H, 1 ≤ log x.n, 0 ≤ log (log x.n)]
    _ ≤ _ := by nlinarith [log_le_self (x := 2 * c + 3) (by positivity), c.cast_nonneg (α := ℝ)]

private theorem log_mp_le : log (x.m * x.p) ≤ 2 * c * log x.n := by
  obtain ⟨-, m_le, p_le, -⟩ := H
  logs

/-- `log₂(m_*/ε) ≤ C k ln n` -/
private theorem logb_fine :
    logb 2 ((x.fine h).ms / (x.fine h).eps) ≤ (1000 * (4 * c + 3) : ℕ) * (x.k * log x.n) := by
  have samples : logb 2 (x.fine h).ms ≤ 14 + 8 * log (x.m * x.p) := (x.fine h).logb_ms_le
  have error : ((x.fine h).lg : ℝ) = 22 * x.k * (x.par h 0).lgM := mod_cast rfl
  grw [Par.logb_eq, samples, error, log_mp_le h H, lgM_le h H]
  logs [1 ≤ log x.n]

/-- `log₂(m_*/ε) ≤ C (ln n + k ln ln n)` -/
private theorem logb_coarse : logb 2 ((x.coarse h).ms / (x.coarse h).eps) ≤
    (1000 * (160 * c + 241) : ℕ) * (log x.n + x.k * log (log x.n)) := by
  have samples : logb 2 (x.coarse h).ms ≤ 14 + 8 * log (x.m * x.p) := (x.coarse h).logb_ms_le
  have error : ((x.coarse h).lg : ℝ) = 20 * (x.par h 0).lgM + 2 * x.k * (x.par h 0).lgW := mod_cast rfl
  grw [Par.logb_eq, samples, error, log_mp_le h H, lgM_le h H, lgW_le h H]
  logs [1 ≤ log x.n]

end

/-! ### The proofs of Theorems 1.2 and 1.3 -/

variable {c : ℕ}

private theorem one_le_mul_log (h : x.Basic) : 1 ≤ x.k * log x.n := by logs

private theorem one_le_log_add (h : x.Basic) : 1 ≤ log x.n + x.k * log (log x.n) := by logs [1 ≤ log x.n]

/-- `m_*/ε ≤ n^(Ck)` -/
theorem budget_easy (H : x.Bounded c) : (x.fine h).ms * 2 ^ (x.fine h).lg ≤ (x.n ^ x.k) ^ (1000 * (4 * c + 3)) := by
  exact Par.budget_le (zero_le_one.trans (one_le_mul_log h)) (logb_fine h H) (by logs)

/-- `m_*/ε ≤ (n (ln n)^k)^C` -/
theorem budget_main (H : x.Bounded c) :
    (x.coarse h).ms * 2 ^ (x.coarse h).lg ≤ ⌈x.n * log x.n ^ x.k⌉₊ ^ (1000 * (160 * c + 241)) := by
  exact Par.budget_le (zero_le_one.trans (one_le_log_add h)) (logb_coarse h H) (by logs [1 ≤ log x.n])

/-- The number `C` in the approximation factor of Theorem 1.3 is `10⁴` times the square of this number. -/
@[expose] def cEasy (c : ℕ) : ℕ := 168 + 2 * (1000 * (4 * c + 3))

/-- The number `C` in the approximation factor of Theorem 1.2 is `10⁴` times the square of this number. -/
@[expose] def cMain (c : ℕ) : ℕ := 2 * (168 + 2 * (1000 * (160 * c + 241)))

/-- P04, after Definition 3.7 and (proof of Theorem 1.3): `T ≤ C T₀`. -/
theorem T_easy (H : x.Bounded c) (s : Bool := false) :
    (x.fine h s).T ≤ cEasy c * (lnLead s x.n + √(x.k * log x.n)) := by
  rw [cEasy, Nat.cast_add, Nat.cast_mul 2]
  exact Par.T_le (P := x.fine h s) h.n (one_le_mul_log h) (logb_fine h H)

/-- P04, after Definition 3.7 and the proof of Theorem 1.2: `T ≤ C T₀`. -/
theorem T_main (H : x.Bounded c) (s : Bool := false) :
    (x.coarse h s).T ≤ cMain c * (lnLead s x.n + √(x.k * log (log x.n))) :=
  calc ((x.coarse h s).T : ℝ)
      ≤ (168 + 2 * (1000 * (160 * c + 241) : ℕ)) * (lnLead s x.n + √(log x.n + x.k * log (log x.n))) :=
        Par.T_le (P := x.coarse h s) h.n (one_le_log_add h) (logb_coarse h H)
    _ ≤ (168 + 2 * (1000 * (160 * c + 241) : ℕ)) * (2 * (lnLead s x.n + √(x.k * log (log x.n)))) := by
        gcongr
        linarith [Crypto.sqrt_add_le (log x.n) (x.k * log (log x.n)), (lnLead_mem s h.n).2.1,
          sqrt_nonneg (x.k * log (log x.n))]
    _ = _ := by
      rw [cMain]
      push_cast
      ring

/-- PAPER. P04, after Definition 3.7: `T` is at most a constant, which depends on `c` only, times the number `T₀` of
Theorem 1.3 or Theorem 1.2. -/
theorem exists_T_le (c : ℝ) : ∃ C : ℕ, ∀ (x : Numbers) (h : x.Basic), x.Bounded c →
    (x.fine h).T ≤ C * (log x.n + √(x.k * log x.n)) ∧ (x.coarse h).T ≤ C * (log x.n + √(x.k * log (log x.n))) := by
  have le : cEasy ⌈c⌉₊ ≤ cMain ⌈c⌉₊ := by unfold cEasy cMain; omega
  refine ⟨cMain ⌈c⌉₊, fun x h H => ?_⟩
  have bounded := Bounded.mono h H (Nat.le_ceil c)
  refine ⟨(T_easy bounded).trans ?_, T_main bounded⟩
  exact mul_le_mul_of_nonneg_right (mod_cast le) (by rw [lnLead, Bool.cond_false]; positivity)

/-- PAPER. P04, proof of Theorem 1.3: `γ` is at most the approximation factor of Theorem 1.3; (after Theorem 1.3):
`√n γ` is at most that of Theorem 1.2. -/
theorem exists_γ_le (c : ℝ) : ∃ C C' : ℕ, ∀ (x : Numbers) (h : x.Basic), x.Bounded c →
    (x.fine h).γ ≤ C * x.factor (log x.n + √(x.k * log x.n)) ∧
      √x.n * (x.coarse h).γ ≤ C' * √x.n * x.factor (log x.n + √(x.k * log (log x.n))) := by
  refine ⟨10 ^ 4 * cEasy ⌈c⌉₊ ^ 2, 10 ^ 4 * cMain ⌈c⌉₊ ^ 2, fun x h H => ?_⟩
  have bounded := Bounded.mono h H (Nat.le_ceil c)
  exact ⟨γ_le (by unfold cEasy; omega) (by positivity) (T_easy bounded),
    sqrt_mul_γ_le (by unfold cMain; omega) (by positivity) (T_main bounded)⟩

/-- PAPER. P04 Section 2.2: Lemma 2.5 is used in the cases `n = O(ln n + k ln ln n)` and `n = O(k ln n)`. -/
theorem rank_le_of_small (h : x.Basic) (H : x.Bounded c) :
    (¬(x.coarse h b).LargeRank → x.n ≤ (C₁ * (1000 * (160 * c + 241)) : ℕ) * (log x.n + x.k * log (log x.n))) ∧
      (¬(x.fine h b).LargeRank → x.n ≤ (C₁ * (1000 * (4 * c + 3)) : ℕ) * (x.k * log x.n)) :=
  ⟨fun small => Par.rank_le_of_small small (logb_coarse h H), fun small => Par.rank_le_of_small small (logb_fine h H)⟩

/-- (Large rank) holds for the second reduction if `n > C (ln n + k ln ln n)`. -/
theorem largeRank_coarse (h : x.Basic) (H : x.Bounded c) {C : ℕ} (le : C₁ * (1000 * (160 * c + 241)) ≤ C)
    (large : C * (log x.n + x.k * log (log x.n)) < x.n) : (x.coarse h b).LargeRank := by
  have : 0 ≤ log (log x.n) := log_nonneg (one_le_log (mod_cast h.n))
  by_contra small
  exact large.not_ge (((rank_le_of_small h H).1 small).trans (mul_le_mul_of_nonneg_right (mod_cast le) (by positivity)))

/-- `2^n ≤ n^(Ck)` if (Large rank) fails. -/
theorem two_pow_easy (H : x.Bounded c) (small : ¬(x.fine h b).LargeRank) :
    2 ^ x.n ≤ (x.n ^ x.k) ^ (C₁ * (1000 * (4 * c + 3))) :=
  Par.two_pow_le_pow ((rank_le_of_small h H).2 small) (by logs)

/-- `2^n ≤ (n (ln n)^k)^C` if (Large rank) fails. -/
theorem two_pow_main (H : x.Bounded c) (small : ¬(x.coarse h b).LargeRank) :
    2 ^ x.n ≤ ⌈x.n * log x.n ^ x.k⌉₊ ^ (C₁ * (1000 * (160 * c + 241))) :=
  Par.two_pow_le_pow ((rank_le_of_small h H).1 small) (by logs [1 ≤ log x.n])

end Numbers

/-! ## The approximation factors in the proofs of Corollaries 1.4 and 8.3 -/

variable {n k c₀ : ℕ}

theorem pow_le_two_pow {j : ℕ} (hn : 36 ≤ n) (hj : j ^ 2 ≤ n) : n ^ j ≤ 2 ^ n := by
  have succ_sq_le (s) (hs : 6 ≤ s) : (s + 1) ^ 2 ≤ 2 ^ s := (one_mul _).ge.trans (Nat.mul_add_pow_le_pow_of_base hs)
  calc n ^ j ≤ (2 ^ n.sqrt) ^ j := by grw [← succ_sq_le _ (Nat.le_sqrt'.2 hn), ← (Nat.lt_succ_sqrt' n).le]
    _ ≤ (2 ^ n.sqrt) ^ n.sqrt := Nat.pow_le_pow_right (by positivity) (Nat.le_sqrt'.2 hj)
    _ ≤ 2 ^ n := by grw [← pow_mul, Nat.sqrt_le]

theorem pow_le_two_rpow_half {j : ℕ} (h : n ^ (2 * j) ≤ 2 ^ n) : (n : ℝ) ^ j ≤ 2 ^ (n / 2 : ℝ) := by
  refine (le_rpow_div_iff two_ne_zero zero_le_two (by positivity) n).2 ?_
  rw [← pow_mul']
  exact_mod_cast h

/-- `α q ≥ 2^(n/2)` for `q = 2^n`. -/
theorem modulus_of_inv_le {α : ℝ} (hα : 0 < α) (h : 1 / α ≤ 2 ^ (n / 2 : ℝ)) :
    2 ^ (n / 2 : ℝ) ≤ α * (2 ^ n : ℕ) := by
  logs

/-- `1/α ≤ C k n ln n` -/
theorem inv_rate_le (hn : 3 ≤ n) (hk : 1 ≤ k) : 1 / rate n (pairCount k n) ≤ 48 * k * n * log n := by
  have count_le : pairCount k n ≤ (2 * k * n) ^ 2 := by logs [pairCount]
  rw [rate, one_div_one_div]
  logs [clog_le_log hn]

/-- `T₀ ≤ C ln n` for fixed `k`. -/
theorem add_sqrt_le (hn : 3 ≤ n) (hk : 1 ≤ k) {y : ℝ} (hy : y ≤ log n) : log n + √(k * y) ≤ 2 * k * log n := by
  logs [1 ≤ log n, k * y ≤ (k * log n) ^ 2, √(k * y) ≤ k * log n]

/-- The approximation factor for fixed `k`: of Theorem 1.2 for `y = ln ln n`, of Theorem 1.3 for `y = ln n`. -/
theorem factor_fixed (hn : 3 ≤ n) (hk : 1 ≤ k) {α y : ℝ} (hα : 0 < α) (h : 1 / α ≤ 48 * k * n * log n)
    (hy : y ≤ log n) : √n * (√(k * n) * (log n + √(k * y)) * ((log n + √(k * y)) / α) ^ (1 / k : ℝ)) ≤
      192 * k ^ 4 * n ^ (1 + 1 / k : ℝ) * log n ^ (1 + 2 / k : ℝ) := by
  have one_le : 1 ≤ log n := one_le_log (mod_cast hn)
  have sum_le : log n + √(k * y) ≤ 2 * k * log n := add_sqrt_le hn hk hy
  have div_le : (log n + √(k * y)) / α ≤ 96 * k ^ 2 * n * log n ^ 2 := by logs
  have root_le : ((log n + √(k * y)) / α) ^ (1 / k : ℝ) ≤ 96 * k ^ 2 * n ^ (1 / k : ℝ) * log n ^ (2 / k : ℝ) := by logs
  grw [root_le, sum_le]
  logs

section

variable (hn : 4 ≤ n) (h₀ : 1 ≤ c₀)
include hn

@[sign] private theorem two_le_clog : 2 ≤ Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega)

theorem pow_growing_le : Nat.clog 2 n ^ growing c₀ n ≤ n ^ c₀ := Nat.pow_log_le_self _ (by positivity)

theorem log_pow_growing_le : log n ^ growing c₀ n ≤ n ^ c₀ := by
  grw [log_natCast_le_clog n]
  exact_mod_cast pow_growing_le hn

theorem growing_le : growing c₀ n ≤ n ^ c₀ := by
  grw [← pow_growing_le hn, ← two_le_clog hn, ← Nat.lt_two_pow_self]

/-- `k ≤ c₀ log₂ n / log₂ l` -/
private theorem growing_mul_le : growing c₀ n * log (Nat.clog 2 n) ≤ c₀ * log n := by
  logs [two_le_clog hn, pow_growing_le (c₀ := c₀) hn]

theorem growing_le_log : growing c₀ n ≤ 2 * c₀ * log n := by logs [two_le_clog hn, growing_mul_le (c₀ := c₀) hn]

/-- `l^(k+1) > n^(c₀)` -/
private theorem le_growing_succ_mul : c₀ * log n ≤ (growing c₀ n + 1) * log (Nat.clog 2 n) := by
  have lt : n ^ c₀ < Nat.clog 2 n ^ (growing c₀ n + 1) := Nat.lt_pow_succ_log_self (two_le_clog hn) _
  logs

include h₀

@[sign] theorem one_le_growing : 1 ≤ growing c₀ n :=
  Nat.log_pos (two_le_clog hn) ((Nat.clog_le_self 2 n).trans (Nat.le_self_pow (by omega) n))

theorem dim_le : dim c₀ n ≤ 4 * growing c₀ n * n ^ 2 := by logs [dim]

/-- `l^(1/k)` is bounded. -/
private theorem clog_rpow_le : (Nat.clog 2 n : ℝ) ^ (1 / growing c₀ n : ℝ) ≤ 3 ^ 24 := by
  have log_sq_le : log (Nat.clog 2 n) ^ 2 ≤ 24 * growing c₀ n * log (Nat.clog 2 n) :=
    calc _ ≤ 4 * (Nat.clog 2 n : ℝ) := by logs [log (Nat.clog 2 n) ≤ 2 * √(Nat.clog 2 n)]
      _ ≤ 12 * (c₀ * log n) := by logs
      _ ≤ _ := by logs [le_growing_succ_mul (c₀ := c₀) hn]
  logs [log (Nat.clog 2 n) ≤ 24 * growing c₀ n]

/-- `n^(1/k) ≤ l^((1/c₀)(1 + 1/k))`, and so `n^(1/k) ≤ C (ln n)^(1/c₀)`. -/
private theorem rpow_growing_le : (n : ℝ) ^ (1 / growing c₀ n : ℝ) ≤ 3 * 3 ^ 24 * log n ^ (1 / c₀ : ℝ) := by
  calc (n : ℝ) ^ (1 / growing c₀ n : ℝ) ≤ (Nat.clog 2 n : ℝ) ^ (1 / c₀ * (1 + 1 / growing c₀ n) : ℝ) := by
        logs [two_le_clog hn, le_growing_succ_mul (c₀ := c₀) hn]
    _ = (Nat.clog 2 n : ℝ) ^ (1 / c₀ : ℝ) * ((Nat.clog 2 n : ℝ) ^ (1 / growing c₀ n : ℝ)) ^ (1 / c₀ : ℝ) := by
        rw [← rpow_mul (by positivity), ← rpow_add (by positivity)]
        ring_nf
    _ ≤ _ := by logs [clog_rpow_le hn h₀, clog_le_log (n := n) (by omega), 0 < log n]

private theorem div_rpow_growing_le {x a K : ℝ} {j : ℕ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hK : 1 ≤ K)
    (h : x ≤ K * (n ^ a * log n ^ j)) :
    x ^ (1 / growing c₀ n : ℝ) ≤ K * ((3 * 3 ^ 24) ^ a * log n ^ (a / c₀ : ℝ) * (3 ^ 24) ^ j) := by
  have pow_le : (n ^ a) ^ (1 / growing c₀ n : ℝ) ≤ (3 * 3 ^ 24) ^ a * log n ^ (a / c₀ : ℝ) := by
    logs [rpow_growing_le hn h₀, 0 < log n]
  have log_pow_le : (log n ^ j) ^ (1 / growing c₀ n : ℝ) ≤ (3 ^ 24) ^ j := by
    logs [clog_rpow_le hn h₀, 0 < log n, log_natCast_le_clog n]
  logs [0 < log n]

/-- `k ln ln n ≤ C ln n`, hence `T₀ ≤ C ln n`, and `T₀ ≤ C √(ln n)` for Remark 1.5. -/
private theorem add_sqrt_growing_le (s : Bool) :
    lnLead s n + √(growing c₀ n * log (log n)) ≤ 2 * c₀ * lnLead s n := by
  obtain ⟨one_le, sqrt_le, -⟩ := lnLead_mem s (n := n) (by omega)
  have mul_le : growing c₀ n * log (log n) ≤ c₀ * log n := by
    grw [← growing_mul_le hn, ← log_natCast_le_clog n]
    logs
  have root_le : √(growing c₀ n * log (log n)) ≤ c₀ * √(log n) := by
    grw [mul_le, sqrt_mul c₀.cast_nonneg, sqrt_natCast_le]
  logs

/-- The approximation factor of Theorem 1.2 for the largest `k` with `⌈log₂ n⌉^k ≤ n^(c₀)`. -/
theorem factor_growing (s : Bool) {α a K : ℝ} {j : ℕ} (hα : 0 < α) (ha : 0 ≤ a) (hK : 1 ≤ K)
    (h : 1 / α ≤ K * n ^ a * log n ^ j) :
    √n * (√(growing c₀ n * n) * (lnLead s n + √(growing c₀ n * log (log n))) *
      ((lnLead s n + √(growing c₀ n * log (log n))) / α) ^ (1 / growing c₀ n : ℝ)) ≤
      8 * c₀ ^ 3 * K * (3 * 3 ^ 24) ^ a * (3 ^ 24) ^ (j + 1) * n *
        log n ^ ((bif s then 1 else 3 / 2) + a / c₀ : ℝ) := by
  obtain ⟨one_le, -, le_log⟩ := lnLead_mem s (n := n) (by omega)
  have log_pos : 0 < log n := by linarith
  have hc : (1 : ℝ) ≤ c₀ := mod_cast h₀
  have sum_le := add_sqrt_growing_le hn h₀ s
  -- `T₀/α ≤ C n^a (ln n)^(j+1)` and `√k ≤ C √(ln n)`
  have div_le : (lnLead s n + √(growing c₀ n * log (log n))) / α ≤ 2 * c₀ * K * (n ^ a * log n ^ (j + 1)) := by logs
  have root_le : √(growing c₀ n) ≤ 2 * c₀ * √(log n) := by logs [growing_le_log (c₀ := c₀) hn]
  have lead_mul : lnLead s n * √(log n) = log n ^ (bif s then 1 else 3 / 2 : ℝ) := by
    cases s <;> simp only [lnLead, cond]
    · rw [sqrt_eq_rpow, ← rpow_one_add' log_pos.le (by norm_num)]
      norm_num
    · rw [mul_self_sqrt log_pos.le, rpow_one]
  have power_le : ((lnLead s n + √(growing c₀ n * log (log n))) / α) ^ (1 / growing c₀ n : ℝ) ≤
      2 * c₀ * K * ((3 * 3 ^ 24) ^ a * log n ^ (a / c₀ : ℝ) * (3 ^ 24) ^ (j + 1)) :=
    div_rpow_growing_le hn h₀ (by positivity) ha (by nlinarith) div_le
  grw [sqrt_mul (growing c₀ n).cast_nonneg, root_le, power_le, sum_le]
  logs

end

/-- The text after Corollary 1.4: `k = Θ(log n / log log n)`. -/
theorem growing_mem (h₀ : 1 ≤ c₀) (hn : 27 ≤ n) :
    c₀ / 6 * (log n / log (log n)) ≤ growing c₀ n ∧ growing c₀ n ≤ c₀ * (log n / log (log n)) := by
  have four_le : 4 ≤ n := by omega
  have one_le : 1 ≤ log (log n) := one_le_log (by logs)
  have lower : log (log n) ≤ log (Nat.clog 2 n) := by logs [0 < log n, log_natCast_le_clog n]
  have upper : log (Nat.clog 2 n) ≤ 3 * log (log n) := by logs [two_le_clog four_le, clog_le_log (n := n) (by omega)]
  logs [one_le_growing four_le h₀, le_growing_succ_mul (c₀ := c₀) four_le, growing_mul_le (c₀ := c₀) four_le]

end End

end QL.P04

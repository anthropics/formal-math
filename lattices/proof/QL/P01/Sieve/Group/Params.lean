/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.One.Group
public import QL.Data.Number.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import QL.Num.Logs.Basic

/-! # The parameters of the circuit of Theorem 5.2 (Sections 4 and 5.1) -/

public section

namespace QL.Sieve

open Real

/-! ## Table 5.1 -/

variable {r : ℕ} {R : ℚ}

theorem parLam_le_iff {l : ℕ} : parLam r R ≤ l ↔ 4 * r * R ≤ 2 ^ l := by
  rw [parLam, ← ceilLog_eq, ceilLog_le_iff]

theorem parKappa_le_iff {κ : ℕ} : parKappa r R ≤ κ ↔ 2 * parD r R * R ≤ 2 ^ κ := by
  rw [parKappa, ← ceilLog_eq, ceilLog_le_iff]

theorem parLam_le {a b : ℕ} (rank : r ≤ 2 ^ a) (bound : R ≤ 2 ^ b) : parLam r R ≤ a + b + 2 :=
  parLam_le_iff.2 ((mul_le_mul_of_nonneg_left bound (by positivity)).trans (by logs))

/-- The decoder has `r = m + 1` and `R = 145 m²`. -/
theorem two_le_decoder {m : ℕ} (hm : 1 ≤ m) : (2 : ℚ) ≤ 145 * m ^ 2 := by logs

theorem parLam_le_of_le {m s : ℕ} (hrm : r ≤ m + 1) (hRm : R ≤ 147 * m ^ 2) (h : m + 1 ≤ 2 ^ s) :
    parLam r R ≤ 3 * s + 10 := by
  refine (parLam_le (b := 8 + s * 2) (hrm.trans h) (hRm.trans ?_)).trans_eq (by ring)
  logs

theorem outcomes_eq (r κ : ℕ) : outcomes r κ = r ^ 2 + ⌈logb 2 (16 * κ * (r + 1))⌉₊ := by
  rw [outcomes, clog_eq_ceil_logb, sq]
  push_cast
  rfl

variable (hr : 1 ≤ r) (hR : 2 ≤ R)
include hr hR

theorem parLam_eq : parLam r R = ⌈logb 2 (4 * r * R)⌉₊ := by
  rw [parLam, ← ceilLog_eq, ← ceilLog_ratCast (K := ℝ), ceilLog_eq_ceil_logb (by positivity)]
  push_cast
  rfl

omit hr in
theorem eight_mul_le_two_pow_parLam : 8 * r ≤ 2 ^ parLam r R := by logs [(parLam_le_iff (r := r) (R := R)).1 le_rfl]

theorem four_mul_le_two_pow_parLam : 4 * R ≤ 2 ^ parLam r R := by logs [(parLam_le_iff (r := r) (R := R)).1 le_rfl]

@[sign] theorem three_le_parLam : 3 ≤ parLam r R := by logs [eight_mul_le_two_pow_parLam (r := r) hR]

/-- Proof of 5.1: `λ ≥ lg 8r`, … -/
private theorem logb_eight_mul_le : logb 2 (8 * r) ≤ parLam r R := by logs [eight_mul_le_two_pow_parLam (r := r) hR]

/-- … so `lg r ≤ λ - 3`. -/
private theorem logb_rank_le : logb 2 r ≤ parLam r R - 3 := by logs [logb_eight_mul_le hr hR]

/-- Proof of 5.1: `lg R ≤ λ - 2`. -/
private theorem logb_bound_le : logb 2 R ≤ parLam r R - 2 := by logs [four_mul_le_two_pow_parLam hr hR]

omit hr hR in
/-- PAPER. Lemma 5.1 (a). -/
theorem par_read (hr : 1 ≤ r) (hR : 2 ≤ R) : 9 + 4 * log r ≤ parD r R ∧ R < 2 ^ ((parKappa r R : ℤ) - 2) := by
  constructor
  · calc 9 + 4 * log r ≤ 144 + 16 * ((parLam r R : ℝ) ^ 2 - 9) := by logs [logb_rank_le hr hR]
      _ = parD r R := by push_cast [parD]; ring
  · have reading : 2 * parD r R * R ≤ 2 ^ parKappa r R := parKappa_le_iff.1 le_rfl
    calc R < 1 / 2 * parD r R * R := by logs [parD]
      _ ≤ 2 ^ ((parKappa r R : ℤ) - 2) := by
          rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_ofNat]
          linarith

/-- By Lemma 5.1 (a), as `R > 1`. -/
theorem two_le_parKappa : 2 ≤ parKappa r R := by
  have pos := (one_lt_zpow_iff_right₀ one_lt_two).1 ((one_lt_two.trans_le hR).trans (par_read hr hR).2)
  omega

omit hR in
theorem parN_pos : 0 < parN r R := by
  unfold parN copies outcomes; positivity

omit hr hR in
/-- Proof of 5.1 (b): `lg λ ≤ 0.53 λ` for `λ ≥ 3`. -/
private theorem logb_le_mul {x : ℝ} (hx : 3 ≤ x) : logb 2 x ≤ 0.53 * x := by logs

/-- `κ` is the least such number. -/
theorem two_pow_parKappa_lt : (2 : ℝ) ^ parKappa r R < 2 * (2 * parD r R * R) := by
  have large : ¬2 * parD r R * R ≤ 2 ^ 0 := mt parKappa_le_iff.2 (by have := two_le_parKappa hr hR; omega)
  have least : (2 : ℚ) ^ parKappa r R < 2 * (2 * parD r R * R) := by
    rw [parKappa, ← ceilLog_eq]
    exact two_pow_ceilLog_lt (by simpa using (not_le.1 large).le)
  exact_mod_cast least

/-- Proof of 5.1 (b): `κ ≤ lg (4 d R)`, by the choice of `κ`, … -/
private theorem parKappa_le_logb : parKappa r R ≤ logb 2 (4 * parD r R * R) :=
  le_logb_of_two_pow_le (by linarith [two_pow_parKappa_lt hr hR])

/-- … `lg (4 d R) ≤ 2 + (4 + 2 lg λ) + (λ - 2) = λ + 2 lg λ + 4`, … -/
private theorem logb_reading_le : logb 2 (4 * parD r R * R) ≤ parLam r R + 2 * logb 2 (parLam r R) + 4 :=
  calc _ ≤ 2 + (4 + 2 * logb 2 (parLam r R)) + (parLam r R - 2) := by logs [logb_bound_le hr hR, parD]
    _ = _ := by ring

/-- … and `λ + 2 lg λ + 4 ≤ 4 λ`. -/
theorem parKappa_le_mul : (parKappa r R : ℝ) ≤ 4 * parLam r R := by
  have h3 : (3 : ℝ) ≤ parLam r R := by exact_mod_cast three_le_parLam hr hR
  linarith [parKappa_le_logb hr hR, logb_reading_le hr hR, logb_le_mul h3]

/-- Proof of 5.1 (b): `lg (16 κ (r + 1)) ≤ 4 + (2 + lg λ) + (λ - 2) = λ + lg λ + 4`. -/
private theorem logb_simon_le : logb 2 (16 * parKappa r R * (r + 1)) ≤ parLam r R + logb 2 (parLam r R) + 4 :=
  calc _ ≤ 4 + (2 + logb 2 (parLam r R)) + (parLam r R - 2) := by logs [parKappa_le_mul hr hR, logb_rank_le hr hR]
    _ = _ := by ring

/-- Proof of 5.1 (b): `μ ≤ 2^(2λ-6) + λ + lg λ + 5` … -/
private theorem outcomes_le_add : (outcomes r (parKappa r R) : ℝ) ≤
    2 ^ (2 * parLam r R - 6) + parLam r R + logb 2 (parLam r R) + 5 := by
  have rank : (r : ℝ) ^ 2 ≤ 2 ^ (2 * parLam r R - 6) := by logs [eight_mul_le_two_pow_parLam (r := r) hR]
  have lg_nonneg : 0 ≤ logb 2 (16 * parKappa r R * (r + 1)) := by logs [two_le_parKappa hr hR]
  rw [outcomes_eq]
  push_cast
  linarith [logb_simon_le hr hR, Nat.ceil_lt_add_one lg_nonneg]

/-- … `≤ 2^(2λ)`. -/
private theorem outcomes_le : outcomes r (parKappa r R) ≤ 2 ^ (2 * parLam r R) := by
  have power : (2 : ℝ) ^ (2 * parLam r R - 6) ≤ 2 ^ (2 * parLam r R) / 2 := by logs [6 ≤ 2 * parLam r R]
  have rest : parLam r R + logb 2 (parLam r R) + 5 ≤ 2 ^ (2 * parLam r R) / 2 := by logs
  rify
  linarith [outcomes_le_add hr hR]

private theorem logb_outcomes_le : logb 2 (outcomes r (parKappa r R)) ≤ 2 * parLam r R := by
  logs [outcomes_le hr hR]

/-- Proof of 5.1 (b): `lg w ≤ 2λ - 5`, as `r² + 1 ≤ 2r²`. -/
private theorem logb_width_le : logb 2 (r * r + 1) ≤ 2 * parLam r R - 5 := by
  have width : (r * r + 1 : ℝ) ≤ 2 * r ^ 2 := by nlinarith [Nat.one_le_cast (α := ℝ).2 hr]
  logs [logb_rank_le hr hR]

private theorem logb_parN :
    logb 2 (parN r R) = 1 + logb 2 (outcomes r (parKappa r R)) + (parKappa r R - 2) * logb 2 (r * r + 1) := by
  have pos : (0 : ℝ) < outcomes r (parKappa r R) := by unfold outcomes; positivity
  logs [two_le_parKappa hr hR, parN, copies]

/-- Proof of 5.1 (b): `lg N ≤ 1 + 2λ + (λ + 2 lg λ + 2) 2λ = 2λ² + 4λ lg λ + 6λ + 1 ≤ 7λ²`. -/
private theorem logb_parN_le : logb 2 (parN r R) ≤ 7 * parLam r R ^ 2 := by
  have h3 : (3 : ℝ) ≤ parLam r R := by exact_mod_cast three_le_parLam hr hR
  have hw := logb_nonneg one_lt_two (x := r * r + 1) (le_add_of_nonneg_left (by positivity))
  calc _ = 1 + logb 2 (outcomes r (parKappa r R)) + (parKappa r R - 2) * logb 2 (r * r + 1) := logb_parN hr hR
    _ ≤ 1 + 2 * parLam r R + (parLam r R + 2 * logb 2 (parLam r R) + 2) * (2 * parLam r R) := by
        gcongr
        · exact logb_outcomes_le hr hR
        · linarith [parKappa_le_logb hr hR, logb_reading_le hr hR]
        · linarith [logb_width_le hr hR]
    _ = 2 * parLam r R ^ 2 + 4 * parLam r R * logb 2 (parLam r R) + 6 * parLam r R + 1 := by ring
    _ ≤ _ := by nlinarith [logb_le_mul h3]

/-- Proof of 5.1 (b): `3 (ν + r + r ν) ≤ 9 r ν = 36 r² d = 576 r² λ²`, as `ν ≥ r ≥ 1`, … -/
private theorem three_mul_le :
    (3 * (4 * r * parD r R + r + r * (4 * r * parD r R)) : ℝ) ≤ 576 * r ^ 2 * parLam r R ^ 2 := by
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hν : (r : ℝ) ≤ 4 * r * parD r R := by nlinarith [(par_read hr hR).1, log_natCast_nonneg r]
  calc _ ≤ 9 * r * (4 * r * parD r R : ℝ) := by nlinarith
    _ = 36 * r ^ 2 * parD r R := by ring
    _ = _ := by push_cast [parD]; ring

/-- … so that `lg (3 (ν + r + r ν) e^(-d)) ≤ 9.2 + 2 (λ - 3) + 2 lg λ - 23 λ² ≤ -8 - 14 λ²`. -/
private theorem logb_error_le : logb 2 (3 * (4 * r * parD r R + r + r * (4 * r * parD r R)) * exp (-parD r R)) ≤
    -8 - 14 * parLam r R ^ 2 := by
  have h3 : (3 : ℝ) ≤ parLam r R := by exact_mod_cast three_le_parLam hr hR
  calc _ ≤ logb 2 (576 * r ^ 2 * parLam r R ^ 2 * exp (-parD r R)) := by logs [three_mul_le hr hR]
    _ ≤ 9.2 + 2 * (parLam r R - 3) + 2 * logb 2 (parLam r R) - 23 * parLam r R ^ 2 := by
        logs [logb_rank_le hr hR, parD]
    _ ≤ _ := by nlinarith [logb_le_mul h3]

omit hr hR in
/-- PAPER. Lemma 5.1 (b). -/
theorem par_error (hr : 1 ≤ r) (hR : 2 ≤ R) :
    let ν : ℝ := 4 * r * parD r R
    logb 2 (parN r R) ≤ 7 * parLam r R ^ 2 ∧ √(3 * (ν + r + r * ν) * exp (-parD r R)) ≤ 1 / (16 * parN r R) := by
  have half_bound_le : (-8 - 14 * parLam r R ^ 2) / 2 ≤ -logb 2 (16 * parN r R) := by
    logs [logb_parN_le hr hR, parN_pos (R := R) hr]
  exact ⟨logb_parN_le hr hR, by logs [logb_error_le hr hR, parN_pos (R := R) hr]⟩

theorem parN_le : parN r R ≤ 2 ^ (7 * parLam r R ^ 2) := by logs [(par_error hr hR).1]

/-- Proof of Theorem 5.2: with `ε = 1 / (16 N)` the error `ε₁` of one copy of the class state is at most `1 / (8 N)`. -/
theorem parN_mul_error_le : parN r R * (√(3 * (4 * r * parD r R + r + r * (4 * r * parD r R)) * exp (-parD r R)) +
    (1 / (16 * parN r R) : ℚ)) ≤ 1 / 8 := by
  have pos : (0 : ℝ) < parN r R := mod_cast parN_pos hr
  have error : √(3 * (4 * r * parD r R + r + r * (4 * r * parD r R)) * exp (-parD r R)) +
      (1 / (16 * parN r R) : ℚ) ≤ 1 / (8 * parN r R) :=
    calc _ ≤ 1 / (16 * parN r R) + 1 / (16 * parN r R : ℝ) := add_le_add (par_error hr hR).2 (by simp)
      _ = _ := by field
  calc _ ≤ parN r R * (1 / (8 * parN r R) : ℝ) := by gcongr
    _ = 1 / 8 := by field

section
variable {m : ℕ} (hm : 1 ≤ m) (hrm : r ≤ m + 1) (hRm : R ≤ 147 * m ^ 2)
include hm hrm hRm

/-- Proof of 5.1 (c): `λ = O(lg 4m)`. -/
theorem parLam_le_logb : parLam r R ≤ 7 * logb 2 (4 * m) := by
  have lg_nonneg : 0 ≤ logb 2 (4 * r * R) := by logs
  have lg_le : logb 2 (4 * r * R) + 1 ≤ 7 * logb 2 (4 * m) := by logs [r ≤ 2 * m]
  rw [parLam_eq hr hR]
  linarith [Nat.ceil_lt_add_one lg_nonneg]

/-- By Lemma 5.1 (b), `N` has `O(m)` bits. -/
theorem parN_le_two_pow : parN r R ≤ 2 ^ (2 ^ 11 * m) := by
  have square (s : ℕ) : s ^ 2 ≤ 2 * 2 ^ s := by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ 2]; nlinarith [s.lt_two_pow_self]
  have below : 2 ^ m.log2 ≤ m := Nat.log2_self_le (by omega)
  have digits : parLam r R ≤ 3 * (m.log2 + 1) + 10 := parLam_le_of_le hrm hRm Nat.lt_log2_self
  refine (parN_le hr hR).trans (Nat.pow_le_pow_right two_pos ?_)
  nlinarith [Nat.pow_le_pow_left digits 2, square m.log2, m.log2.lt_two_pow_self]

/-- Proof of 5.1 (c): `lg λ ≤ lg lg 4m + C`, … -/
private theorem logb_parLam_le : logb 2 (parLam r R) ≤ logb 2 (logb 2 (4 * m)) + 3 := by
  logs [parLam_le_logb hr hR hm hrm hRm]

/-- … `κ - 2 ≤ lg (d R) ≤ 2 lg m + 2 lg lg 4m + C` … -/
private theorem parKappa_sub_le : (parKappa r R : ℝ) - 2 ≤ 2 * logb 2 m + 2 * logb 2 (logb 2 (4 * m)) + 18 :=
  calc _ ≤ logb 2 (parD r R * R) := by logs [parKappa_le_logb hr hR, parD]
    _ ≤ _ := by logs [logb_parLam_le hr hR hm hrm hRm, parD]

omit hR hRm in
/-- … and `lg w ≤ 2 lg m + C`; … -/
private theorem logb_width_le_of_le : logb 2 (r * r + 1) ≤ 2 * logb 2 m + 3 := by logs [r ≤ 2 * m]

/-- … so `(κ - 2) lg w ≤ 4 lg² m + 4 lg m lg lg 4m + C lg 4m`, … -/
private theorem parKappa_mul_le : (parKappa r R - 2) * logb 2 (r * r + 1) ≤
    4 * logb 2 m ^ 2 + 4 * logb 2 m * logb 2 (logb 2 (4 * m)) + 48 * logb 2 (4 * m) := by
  have four : logb 2 (4 * m) = 2 + logb 2 m := by rw [logb_mul four_ne_zero (by positivity), logb_four]
  have lglg : logb 2 (logb 2 (4 * m)) ≤ logb 2 (4 * m) := logb_le_self (by rw [four]; positivity)
  have two_le : (2 : ℝ) ≤ parKappa r R := mod_cast two_le_parKappa hr hR
  have kappa := parKappa_sub_le hr hR hm hrm hRm
  calc _ ≤ (2 * logb 2 m + 2 * logb 2 (logb 2 (4 * m)) + 18) * (2 * logb 2 m + 3) :=
        mul_le_mul kappa (logb_width_le_of_le hr hm hrm)
          (logb_nonneg one_lt_two (le_add_of_nonneg_left (by positivity))) (by linarith)
    _ ≤ _ := by nlinarith

/-- … and `lg μ ≤ C lg 4m`. -/
private theorem logb_outcomes_le_of_le : logb 2 (outcomes r (parKappa r R)) ≤ 14 * logb 2 (4 * m) := by
  linarith [logb_outcomes_le hr hR, parLam_le_logb hr hR hm hrm hRm]

omit hr hR hm hrm hRm in
/-- PAPER. Proof of Theorem 26.1 (a): the bound of Lemma 5.1 (c) holds for `R ≤ 147 m²`, with `C = 80`. -/
theorem parN_le_of_le (hr : 1 ≤ r) (hR : 2 ≤ R) (hm : 1 ≤ m) (hrm : r ≤ m + 1) (hRm : R ≤ 147 * m ^ 2) :
    (parN r R : ℝ) ≤ (m : ℝ) ^ (4 * logb 2 m + 4 * logb 2 (logb 2 (4 * m))) * (4 * m) ^ 80 := by
  have one_le : 1 ≤ logb 2 (4 * m) := by logs
  rw [← logb_le_logb one_lt_two (mod_cast parN_pos (R := R) hr) (by positivity), logb_parN hr hR,
    logb_mul (by positivity) (by positivity), logb_rpow_eq_mul_logb_of_pos (by positivity), logb_pow]
  push_cast
  linarith [parKappa_mul_le hr hR hm hrm hRm, logb_outcomes_le_of_le hr hR hm hrm hRm]

end

omit hr hR in
/-- PAPER. Lemma 5.1 (c), with the absolute constant `C = 80`. -/
theorem par_count (hr : 1 ≤ r) (hR : 2 ≤ R) {m : ℕ} (hm : 1 ≤ m) (hrm : r ≤ m + 1) (hRm : R ≤ 145 * m ^ 2) :
    (parN r R : ℝ) ≤ (m : ℝ) ^ (4 * logb 2 m + 4 * logb 2 (logb 2 (4 * m))) * (4 * m) ^ 80 :=
  parN_le_of_le hr hR hm hrm (hRm.trans (by gcongr; norm_num))

end QL.Sieve

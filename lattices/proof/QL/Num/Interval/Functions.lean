/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Interval.Ball
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.Complex.ExponentialBounds
import QL.Num.Round.Floor

/-! # Enclosures of `exp`, `log`, `π`, powers and roots -/

public section

namespace QL.Interval.Ball

open Finset Real

variable {a b : Ball} {x y : ℝ}

/-- The exponential function: zero up to one unit below `-129`; else eight terms of the series at `x / 2^k`, where
`|x / 2^k| ≤ 1/256` and the remainder is at most `2^49` units, and `k` squarings. -/
@[expose] def exp (a : Ball) : Ball := a.on fun m r =>
  bif (mk m r).lt (ofNat 129).neg then mk 0 1 else
    strict (((m.natAbs.add r).log2.add 9).sub 128) fun k => bif (m.natAbs.add r).ble (Nat.pow 2 (k.add 120)) then
      ((mk m r).divNat (Nat.pow 2 k)).on fun m' r' =>
        sqIter k ((horner 8 (mk m' r') (fun _ => one) Nat.succ).widen (Nat.pow 2 49)) else top

@[enclosure] theorem mem_exp (ha : x ∈ a) : Real.exp x ∈ a.exp := mem_on ha fun m r h => by
  have hU := U_pos
  cases hc : (mk m r).lt (ofNat 129).neg
  · simp only [Bool.cond_false, strict_eq, Nat.sub_eq, Nat.add_eq]
    generalize (m.natAbs + r).log2 + 9 - 128 = k
    cases hk : (m.natAbs + r).ble (Nat.pow 2 (k + 120))
    · trivial
    have hx : |x / (2 ^ k : ℕ)| ≤ 1 / 256 := by
      have point : |x| * U ≤ 2 ^ (k + 120) := mod_cast abs_mul_le_of_ble h hk
      rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]
      rw [pow_add] at point
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left le_U (abs_nonneg x)]
    refine mem_on (mem_divNat (mem_mk.2 h) (2 ^ k)) fun m' r' h' => mem_congr
      (mem_sqIter (x := Real.exp (x / (2 ^ k : ℕ))) (mem_widen (mem_horner (mem_mk.2 h') fun _ _ => mem_one) ?_) k) ?_
    · have := Real.exp_bound (hx.trans (by norm_num)) (n := 8) (by norm_num)
      simp only [one_mul, ← Nat.cast_prod, Nat.succ_eq_add_one, prod_range_add_one_eq_factorial]
      refine (mul_le_mul_of_nonneg_right (this.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) hx 8) (by positivity))) hU.le).trans ?_
      norm_num [U, Nat.factorial]
    · rw [← exp_nat_mul, mul_div_cancel₀ _ (by positivity)]
  · have hx : x ≤ -129 := (lt_of_lt (mem_mk.2 h) (mem_neg (mem_ofNat 129)) hc).le
    have tiny : Real.exp x * U ≤ 1 := by
      calc Real.exp x * U ≤ Real.exp (-129) * Real.exp 1 ^ 129 := by
            gcongr; exact U_le.trans (by gcongr; exact exp_one_gt_two.le)
        _ = 1 := by rw [← exp_nat_mul, ← Real.exp_add]; simp
    simp only [Bool.cond_true, mem_mk, Int.cast_zero, sub_zero, Nat.cast_one]
    rwa [abs_of_pos (by positivity)]

/-- `t ∑_k y^k / (2k + 1)` for `|t| ≤ 1/4` and `|y| ≤ 1/16`. -/
@[expose] def oddSeries (n : ℕ) (t y : Ball) : Ball :=
  (t.mul (horner n y (fun i => ofFrac 1 (i.mul 2).succ) fun _ => 1)).widen (U.div (Nat.pow 16 n)).succ

theorem mem_oddSeries {t s : ℝ} (n : ℕ) (ha : t ∈ a) (hb : y ∈ b) (ht : |t| ≤ 1 / 4) (hy : |y| ≤ 1 / 16)
    (hs : HasSum (fun k : ℕ => t * (y ^ k / (2 * k + 1))) s) : s ∈ oddSeries n a b := by
  refine mem_widen (mem_mul ha (mem_horner hb fun i _ => mem_ofFrac 1 _)) ?_
  have h := norm_sub_le_of_geometric_bound_of_hasSum (r := 1 / 16) (C := 1 / 4) (by norm_num) (fun k => by
    rw [norm_mul, norm_div, norm_pow]
    refine mul_le_mul ht ((div_le_self (by positivity) ?_).trans (pow_le_pow_left₀ (norm_nonneg _) hy k))
      (by positivity) (by norm_num)
    rw [norm_eq_abs, abs_of_pos (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]) hs n
  have radius := (Nat.cast_div_bounds U (16 ^ n)).2.le
  rw [norm_eq_abs, abs_sub_comm, ← mul_sum] at h
  have e : ∑ k ∈ range n, ((1 : ℕ) : ℝ) / ((k.mul 2).succ : ℕ) * y ^ k / ∏ _i ∈ range k, ((1 : ℕ) : ℝ) =
      ∑ k ∈ range n, y ^ k / (2 * k + 1) := sum_congr rfl fun k _ => by simp; ring
  rw [e]
  refine (mul_le_mul_of_nonneg_right h U_pos.le).trans (le_trans ?_ (radius.trans_eq (by simp; rfl)))
  have : (0 : ℝ) < U / 16 ^ n := div_pos U_pos (by positivity)
  push_cast
  rw [one_div_pow, show 1 / 4 * (1 / 16 ^ n) / (1 - 1 / 16) * (U : ℝ) = 4 / 15 * (U / 16 ^ n) by ring]
  linarith

/-- The logarithm near `1`: `log y = 2 artanh((y - 1) / (y + 1))`. -/
@[expose] def logNear (n : ℕ) (a : Ball) : Ball := ((a.sub one).div (a.add one)).on fun m r =>
  bif (m.natAbs.add r).ble (U.div 4) then
    ((mk m r).mul (mk m r)).on fun m' r' => (oddSeries n (mk m r) (mk m' r')).mulNat 2 else top

theorem mem_logNear (n : ℕ) (ha : x ∈ a) (hx : 0 < x) : log x ∈ a.logNear n :=
  mem_on (mem_div (mem_sub ha mem_one) (mem_add ha mem_one)) fun m r h => by
    cases hc : (m.natAbs.add r).ble (U.div 4)
    · trivial
    set t := (x - 1) / (x + 1) with ht
    have quarter : |t| ≤ 1 / 4 :=
      le_of_mul_le_mul_right ((abs_mul_le_of_ble h hc).trans (Nat.cast_div_le.trans_eq (by push_cast; ring))) U_pos
    have hs := (hasSum_log_sub_log_of_abs_lt_one (quarter.trans_lt (by norm_num))).div_const 2
    refine mem_on (mem_mul (mem_mk.2 h) (mem_mk.2 h)) fun m' r' square =>
      mem_congr (mem_mulNat (mem_oddSeries n (mem_mk.2 h) (mem_mk.2 square) quarter
      (by rw [abs_mul]; nlinarith [abs_nonneg t]) (by convert hs using 2; rw [← sq, ← pow_mul, pow_succ]; ring)) 2) ?_
    rw [Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, ← log_div]
    · congr 1
      rw [ht]
      field
    all_goals linarith [abs_le.1 quarter]

/-- `log 2`. -/
@[expose] def ln2 : Ball := mk 235865763225513294145846516097536345724 1000

theorem mem_ln2 : log 2 ∈ ln2 :=
  mem_of_within (mem_congr (mem_add (mem_logNear 32 (mem_ofFrac 4 3) (by norm_num))
    (mem_logNear 32 (mem_ofFrac 3 2) (by norm_num))) (by rw [← log_mul] <;> norm_num)) (by decide +kernel)

/-- `π`. -/
@[expose] def pi : Ball := mk 1069028584064966747895496775083928830607 1000

private theorem mem_arctan {n : ℕ} (hn : 4 ≤ n) :
    arctan (n : ℝ)⁻¹ ∈ oddSeries 32 (ofFrac 1 n) ((ofFrac 1 n).mul (ofFrac 1 n)).neg := by
  have h : (n : ℝ)⁻¹ ∈ ofFrac 1 n := mem_congr (mem_ofFrac 1 n) (by simp)
  have quarter : |(n : ℝ)⁻¹| ≤ 1 / 4 := by
    rw [abs_inv, Nat.abs_cast, one_div]
    gcongr
    exact_mod_cast hn
  refine mem_oddSeries 32 h (mem_neg (mem_mul h h)) quarter
    (by rw [abs_neg, abs_mul]; nlinarith [abs_nonneg (n : ℝ)⁻¹]) ?_
  convert hasSum_arctan (x := (n : ℝ)⁻¹) (quarter.trans_lt (by norm_num)) using 2
  rw [neg_pow]
  push_cast
  ring

/-- Machin's formula. -/
@[enclosure] theorem mem_pi : π ∈ pi :=
  mem_of_within (mem_congr (mem_mulNat (mem_sub (mem_mulNat (mem_arctan (n := 5) (by norm_num)) 4)
    (mem_arctan (n := 239) (by norm_num))) 4)
    (by push_cast; linarith [four_mul_arctan_inv_5_sub_arctan_inv_239])) (by decide +kernel)

/-- The logarithm. -/
@[expose] def log (a : Ball) : Ball := a.onPos fun n r => strict ((n.mul 3).log2.sub 1) fun e =>
  ((logNear 12 (((mk (.ofNat n) r).mulNat (Nat.pow 2 (Nat.sub 128 e))).divNat (Nat.pow 2 (e.sub 128)))).add
    (ln2.mulNat (e.sub 128))).sub (ln2.mulNat (Nat.sub 128 e))

@[enclosure] theorem mem_log (ha : x ∈ a) : Real.log x ∈ a.log := mem_onPos ha fun n r _ hx h => by
  rw [strict_eq]
  generalize Nat.sub 128 _ = p
  generalize Nat.sub _ 128 = q
  refine mem_congr (mem_sub (mem_add (mem_logNear 12 (mem_divNat (mem_mulNat h (2 ^ p)) (2 ^ q)) (by positivity))
    (mem_mulNat mem_ln2 q)) (mem_mulNat mem_ln2 p)) ?_
  push_cast
  rw [log_div (by positivity) (by positivity), log_mul hx.ne' (by positivity), log_pow, log_pow]; ring

/-- `1 / log 2 = log₂ e`. -/
@[expose] def log2e : Ball := mk 490923683258796565762817101018520130424 10000

theorem mem_log2e : (Real.log 2)⁻¹ ∈ log2e := mem_of_within (mem_inv mem_ln2) (by decide +kernel)

/-- The logarithm to the base `2`. -/
@[expose] def log2 (a : Ball) : Ball := a.log.mul log2e

@[enclosure] theorem mem_log2 (ha : x ∈ a) : logb 2 x ∈ a.log2 := mem_mul (mem_log ha) mem_log2e

/-! ## Powers and roots -/

/-- Natural powers. -/
@[expose] def pow (a : Ball) (n : ℕ) : Ball := a.on fun m r => iter n (fun _ c => c.mul (mk m r)) one

@[enclosure] theorem mem_pow (ha : x ∈ a) (n : ℕ) : x ^ n ∈ a.pow n := mem_on ha fun _ _ h =>
  mem_iter (fun i => x ^ (n - i)) (fun i hi _ hc => mem_congr (mem_mul hc (mem_mk.2 h))
    (by rw [← pow_succ, Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hi)])) (by simpa using mem_one)

/-- Real powers of a ball of positive numbers. -/
@[expose] def rpow (a b : Ball) : Ball := a.onPos fun n r => ((mk (.ofNat n) r).log.mul b).exp

@[enclosure] theorem mem_rpow (ha : x ∈ a) (hb : y ∈ b) : x ^ y ∈ a.rpow b :=
  mem_onPos ha fun _ _ _ pos h => rpow_def_of_pos pos y ▸ mem_exp (mem_mul (mem_log h) hb)

@[enclosure] theorem mem_sqrt (ha : x ∈ a) : √x ∈ a.rpow (ofFrac 1 2) :=
  mem_congr (mem_rpow ha (mem_ofFrac 1 2)) (by rw [sqrt_eq_rpow, Nat.cast_one, Nat.cast_ofNat])

end QL.Interval.Ball

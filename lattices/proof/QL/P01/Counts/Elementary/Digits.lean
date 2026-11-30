/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Data.Input.Bits
public import QL.Data.Real.Basic
import QL.Num.Logs.Basic
public import QLStatement.P01.Three.Numbers
import QL.P01.Numbers.Near

/-! # Bit lengths of numbers (proof of Proposition D.4, Step 1) -/

public section

namespace QL.Approx

open Real

/-! ## Step 1: powers of two and arithmetic expressions -/

/-- Convention 17.6, last sentence: `|lg x| ≤ |lg B| + 2`. -/
theorem abs_logb_le {x B : ℝ} (h : Near x B) : |logb 2 x| ≤ |logb 2 B| + 2 := by
  have h₁ : logb 2 B ≤ logb 2 x := by logs [h.base_pos, h.le]
  have h₂ : logb 2 x ≤ logb 2 B + 2 := by logs [h.pos, h.le_four]
  exact abs_le.2 ⟨by linarith [neg_abs_le (logb 2 B)], by linarith [le_abs_self (logb 2 B)]⟩

private theorem bits_two_zpow (z : ℤ) : bits ((2 : ℚ) ^ z) = z.natAbs + 2 := by
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [zpow_natCast, show (2 : ℚ) ^ n = (2 ^ n : ℕ) by simp, bits_rat, Rat.num_natCast, Rat.den_natCast,
      Int.natAbs_natCast, Int.natAbs_natCast, Nat.size_pow, Nat.size_one]
    omega
  · rw [_root_.zpow_neg, zpow_natCast, show (2 : ℚ) ^ n = (2 ^ n : ℕ) by simp, bits_rat,
      Rat.inv_natCast_num_of_pos (by positivity), Rat.inv_natCast_den_of_pos (by positivity), Nat.size_pow]
    simp; omega

theorem _root_.QL.IsPow2.bits_eq {x : ℚ} (h : IsPow2 x) : (bits x : ℝ) = |logb 2 x| + 2 := by
  obtain ⟨z, hz⟩ := h
  obtain rfl : x = 2 ^ z := Rat.cast_injective (α := ℝ) (by rw [hz]; simp)
  rw [hz, ← rpow_intCast, logb_rpow two_pos (by norm_num), bits_two_zpow]
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem abs_logb_two_le (x : ℝ) : |logb 2 x| ≤ 2 * |log x| := by logs

/-- Proof of D.4, Step 1: a number `x ≃ B` has at most `|lg B| + 4` bits. -/
theorem bits_le_of_near {x : ℚ} {B : ℝ} (h : Near x B) : (bits x : ℝ) ≤ |logb 2 B| + 4 := by
  linarith [h.pow.bits_eq, abs_logb_le h]

private theorem small_of_bits {Γ : Ctx} {b : Γ.ι → ℕ} (hb : PBd Γ b) : Small Γ (fun _ => ℚ) fun i x => bits x ≤ b i :=
  (Small.rat hb hb).mono fun _ x short => ⟨Nat.size_le.1 ((Nat.le_add_left ..).trans short) |>.le,
    (abs_lt_two_pow_bits x).le.trans (pow_le_pow_right₀ one_le_two (by omega))⟩

/-- The same for families: it suffices to bound `|log B|`. -/
theorem _root_.QL.Small.near {Γ : Ctx} {B : Γ.ι → ℝ} (h : PLog Γ fun i => B i) :
    Small Γ (fun _ => ℚ) fun i x => Near x (B i) := by
  obtain ⟨n, hn, le⟩ := h
  refine (small_of_bits (((PBd.const 2).mul hn).add (.const 4))).mono fun i x hx => ?_
  exact_mod_cast (bits_le_of_near hx).trans (by linarith [abs_logb_two_le (B i), le i] : _ ≤ 2 * (n i : ℝ) + 4)

/-- Arithmetic expressions, formed by additions, multiplications and divisions (proof of D.4, Step 1). -/
inductive Expr where
  | num (q : ℚ)
  | add (a b : Expr)
  | mul (a b : Expr)
  | div (a b : Expr)

/-- The value. -/
@[expose] def Expr.val : Expr → ℚ
  | num q => q
  | add a b => a.val + b.val
  | mul a b => a.val * b.val
  | div a b => a.val / b.val

/-- The numbers that occur, with repetitions. -/
@[expose] def Expr.nums : Expr → List ℚ
  | num q => [q]
  | add a b | mul a b | div a b => a.nums ++ b.nums

private def IsFraction (q : ℚ) (n : ℕ) : Prop := ∃ a d : ℤ, d ≠ 0 ∧ q = a / d ∧ 2 * |a| ≤ 2 ^ n ∧ 2 * |d| ≤ 2 ^ n

private theorem IsFraction.mul_le {a b : ℤ} {m n : ℕ} (h : 2 * |a| ≤ 2 ^ m) (h' : 2 * |b| ≤ 2 ^ n) :
    4 * |a * b| ≤ 2 ^ (m + n) := by
  rw [abs_mul, pow_add]; nlinarith [mul_le_mul h h' (by positivity) (by positivity)]

private theorem Expr.isFraction : ∀ e : Expr, IsFraction e.val (bits e.nums + e.nums.length)
  | num q => ⟨q.num, q.den, mod_cast q.den_nz, by simp [val, Rat.num_div_den], by
      simp only [nums, bits_list, List.map, List.sum_cons, List.sum_nil, List.length_singleton, bits_rat, pow_succ',
        Int.abs_eq_natAbs, Int.natAbs_natCast]
      constructor <;> gcongr <;> exact_mod_cast (Nat.size_le.1 (by omega)).le⟩
  | add a b | mul a b | div a b => by
    obtain ⟨x, d, hd, e, h₁, h₂⟩ := a.isFraction
    obtain ⟨y, d', hd', e', h₃, h₄⟩ := b.isFraction
    have l : bits (a.nums ++ b.nums) + (a.nums ++ b.nums).length =
        bits a.nums + a.nums.length + (bits b.nums + b.nums.length) := by simp [bits_list]; omega
    have := IsFraction.mul_le h₁ h₃
    have := IsFraction.mul_le h₁ h₄
    have := IsFraction.mul_le h₂ h₃
    have := IsFraction.mul_le h₂ h₄
    have := abs_nonneg (x * y)
    have := abs_nonneg (x * d')
    have := abs_nonneg (d * y)
    have := Int.one_le_abs (mul_ne_zero hd hd')
    have hd₁ : (d : ℚ) ≠ 0 := mod_cast hd
    have hd₂ : (d' : ℚ) ≠ 0 := mod_cast hd'
    rw [val, nums, l, e, e']
    first
    | exact ⟨x * d' + d * y, d * d', mul_ne_zero hd hd', by push_cast; exact div_add_div _ _ hd₁ hd₂,
        by linarith [abs_add_le (x * d') (d * y)], by linarith⟩
    | exact ⟨x * y, d * d', mul_ne_zero hd hd', by push_cast; exact div_mul_div_comm .., by linarith, by linarith⟩
    | rcases eq_or_ne y 0 with rfl | hy
      · exact ⟨0, 1, one_ne_zero, by simp, by simp, by rw [abs_one]; linarith⟩
      · exact ⟨x * d', d * y, mul_ne_zero hd hy, by push_cast; exact div_div_div_eq .., by linarith, by linarith⟩

/-- Proof of D.4, Step 1, first sentence: if at most `l` numbers of at most `Y` bits occur in an arithmetic expression,
its value has at most `2 l (Y + 1)` bits. -/
theorem Expr.bits_val_le (e : Expr) {l Y : ℕ} (h : e.nums.length ≤ l) (h' : ∀ q ∈ e.nums, bits q ≤ Y) :
    bits e.val ≤ 2 * (l * (Y + 1)) := by
  obtain ⟨a, d, hd, eq, h₁, h₂⟩ := e.isFraction
  have h₃ : bits e.nums ≤ l * Y := (List.sum_le_length_nsmul _ Y (by simpa using h')).trans (by simpa using by gcongr)
  have size {n : ℕ} {z : ℤ} (hn : n ≤ z.natAbs) (hz : 2 * |z| ≤ 2 ^ (bits e.nums + e.nums.length)) :
      n.size ≤ l * Y + l := by
    rw [Int.abs_eq_natAbs] at hz
    have hz : 2 * z.natAbs ≤ 2 ^ (bits e.nums + e.nums.length) := mod_cast hz
    have := Nat.two_pow_pos (bits e.nums + e.nums.length)
    exact (Nat.size_le.2 (by omega)).trans (add_le_add h₃ h)
  rw [← Rat.divInt_eq_div] at eq
  have h₄ := size (Nat.le_of_dvd (Int.natAbs_pos.2 hd) (Int.natAbs_dvd_natAbs.2 (eq ▸ Rat.den_dvd a d))) h₂
  have h₅ : e.val.num.natAbs.size ≤ l * Y + l := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp [eq]
    · exact size (Nat.le_of_dvd (Int.natAbs_pos.2 ha) (Int.natAbs_dvd_natAbs.2 (eq ▸ Rat.num_dvd a hd))) h₁
  have := Nat.size_pos.2 e.val.pos
  rw [Int.natAbs_natCast] at h₄
  rw [bits_rat, mul_add]
  omega

/-- The product of `a` and a power of `q`. -/
private def Expr.power (q a : ℚ) : ℕ → Expr
  | 0 => num a
  | n + 1 => mul (num q) (power q a n)

private theorem Expr.val_power (q a : ℚ) (n : ℕ) : (power q a n).val = q ^ n * a := by
  induction n with
  | zero => simp [power, val]
  | succ n ih => rw [power, val, val, ih, pow_succ', mul_assoc]

private theorem Expr.nums_power (q a : ℚ) (n : ℕ) : (power q a n).nums = List.replicate n q ++ [a] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power, nums, ih, nums, List.replicate_succ, List.singleton_append, List.cons_append]

/-- Proof of D.4, Step 1, second item: the product of `a` and a power of `q` with a bounded exponent. -/
theorem _root_.QL.Small.pow_mul {Γ : Ctx} {q a : Γ.ι → ℚ} {l : Γ.ι → ℕ} (hq : Poly Γ q) (ha : Poly Γ a) (hl : PBd Γ l) :
    Small Γ (fun _ => ℚ) fun i x => ∃ n ≤ l i, x = q i ^ n * a i := by
  have bound := (PBd.const 2).mul ((hl.add (.const 1)).mul ((hq.bits_bd.max ha.bits_bd).add (.const 1)))
  refine (small_of_bits bound).mono ?_
  rintro i _ ⟨n, le, rfl⟩
  rw [← Expr.val_power]
  refine Expr.bits_val_le _ (by simpa [Expr.nums_power] using le) fun x mem => ?_
  obtain factor | last := List.mem_append.1 (Expr.nums_power .. ▸ mem)
  · exact List.eq_of_mem_replicate factor ▸ le_max_left ..
  · exact List.mem_singleton.1 last ▸ le_max_right ..

end QL.Approx

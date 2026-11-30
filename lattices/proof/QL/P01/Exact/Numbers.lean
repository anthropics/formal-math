/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Approx.Output
public import QL.P01.Oracle.GivenSolver
public import QL.P01.Oracle.Units
import QL.Close.Format.Printed
import QL.P01.Constants
import QL.Num.Logs.Basic

/-! # The number `m_*` of Theorem A; the two numbers in which the time of Corollary 9.9 is polynomial -/

public section

namespace QL

open Real
open ModuleLattices (samplingRank)
open Part3 (mStarOver mSharp)

/-- The constant in `m_*` that bounds the dimensions in Theorem A; it does not depend on `c_s`. -/
@[expose] def Const.CA : ℕ := 16 * Const.CR

theorem Const.CA_pos : 0 < Const.CA := by
  have := Const.four_le_CR
  unfold Const.CA
  omega

/-- The exponent in `m_♯ ≤ (2kn) ^ C` (proof of Theorem A, Step 2). -/
@[expose] def Const.CSharp : ℕ := (Const.CR + 2).size + 5

theorem Const.CSharp_le : 4 * Const.CSharp ≤ Const.CA := by
  have := Const.four_le_CR
  have := Nat.size_le.2 (Const.CR + 2).lt_two_pow_self
  unfold Const.CSharp Const.CA
  omega

namespace ModuleLattices

variable {C C' n n' k k' : ℕ}

@[sign] theorem mStar_pos (hn : 1 ≤ n) : 0 < samplingRank C n k := by
  unfold samplingRank
  positivity

theorem mStar_mono (pos : 1 ≤ n') (h : C ≤ C') (hn : n ≤ n' := by rfl) (hk : k ≤ k' := by rfl) :
    samplingRank C n k ≤ samplingRank C' n' k' := by
  unfold samplingRank
  gcongr
  omega

theorem two_pow_le_mStar (hn : 1 ≤ n) (hk : 1 ≤ k) : 2 ^ C ≤ samplingRank C n k :=
  (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (Nat.pow_pos hk))).trans
    (Nat.le_mul_of_pos_left _ (by positivity))

theorem two_le_mStar (hC : 1 ≤ C) (hn : 1 ≤ n) (hk : 1 ≤ k) : 2 ≤ samplingRank C n k :=
  (Nat.le_self_pow (by omega) 2).trans (two_pow_le_mStar hn hk)

theorem mStar_two_pow (C a k : ℕ) : samplingRank C (2 ^ a) k = 2 ^ (C * (k ^ 2 * (a + 1) + k ^ 4)) := by
  rw [samplingRank, ← pow_succ', ← pow_mul, ← pow_add]
  congr 1
  ring

theorem log_mStar (hn : 1 ≤ n) : log (samplingRank C n k) = C * (k ^ 2 * log (2 * n) + k ^ 4 * log 2) := by
  rw [samplingRank]
  push_cast
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
  push_cast
  ring

end ModuleLattices

/-- Proof of Theorem A, Step 3: for `η = 1/N`, `δ ≤ 2k` and `N ≤ n` the number `m_*` of Theorem 14.1 is at most
`(2n)^(C' k²) 2^(C' k⁴)`, with `C' = 16 C`. -/
theorem mStarOver_le {C l δ n k : ℕ} (hN : 2 ^ l ≤ n) (hδ : δ ≤ 2 * k) :
    mStarOver C l δ (1 / 2 ^ l) ≤ samplingRank (16 * C) n k := by
  have one_le : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ one_le_two
  have le_n : (2 : ℝ) ^ l ≤ n := mod_cast hN
  have base : (2 * 2 ^ l / (1 / 2 ^ l : ℚ) : ℝ) ≤ (2 * n) ^ 2 := by
    push_cast
    rw [div_div_eq_mul_div, div_one]
    nlinarith
  rw [mStarOver, Nat.ceil_le, samplingRank]
  push_cast [-Rat.cast_div]
  calc _ ≤ ((2 * n : ℝ) ^ 2) ^ (C * (2 * k) ^ 2) * 2 ^ (C * (2 * k) ^ 4) := by
        grw [base]
        gcongr
        exacts [one_le_pow₀ (by linarith), one_le_two]
    _ ≤ _ := by
        rw [← pow_mul]
        gcongr ?_ * ?_
        exacts [pow_le_pow_right₀ (by linarith) (by nlinarith [Nat.zero_le (C * k ^ 2)]), le_of_eq (by ring)]

/-- Proof of Theorem A, Step 2: `m_♯ = ⌈C δ² N log(2δN²)⌉` for `η = 1/N`. -/
private theorem mSharp_inv (C l δ : ℕ) :
    mSharp C l δ (1 / 2 ^ l) = ⌈(C * δ ^ 2 * 2 ^ l * log (2 * δ * (2 ^ l) ^ 2) : ℝ)⌉₊ := by
  rw [mSharp]
  push_cast
  rw [div_div_eq_mul_div, div_div_eq_mul_div, div_one, div_one]
  ring_nf

/-- Proof of Theorem A, Step 2: `m_♯ ≤ (2kn) ^ C` for `η = 1/N`; here `M = 2kn ≥ δ N`. -/
theorem mSharp_le {l δ M : ℕ} (hM : 2 ≤ M) (hδ : δ * 2 ^ l ≤ M) :
    2 + mSharp Const.CR l δ (1 / 2 ^ l) ≤ M ^ Const.CSharp := by
  unfold Const.CSharp
  generalize Const.CR = C
  have cube : mSharp C l δ (1 / 2 ^ l) ≤ C * (2 * (δ * 2 ^ l) ^ 3) := by
    rw [mSharp_inv, Nat.ceil_le]
    grw [log_le_self (by positivity)]
    exact le_of_eq (by push_cast; ring)
  calc _ ≤ 2 * M ^ 4 + C * (M * M ^ 3) :=
        add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) (cube.trans (by gcongr))
    _ = (C + 2) * M ^ 4 := by ring
    _ ≤ M ^ (C + 2).size * M ^ 5 := Nat.mul_le_mul ((C + 2).lt_size_self.le.trans (Nat.pow_le_pow_left hM _))
        (Nat.pow_le_pow_right (by omega) (by omega))
    _ = _ := (pow_add ..).symm

section
variable {C n k : ℕ} {C' : ℝ} (hn : 1 ≤ n)
include hn

/-- Proof of Theorem A: `(2kn)^(c k²) ≤ m_*` for `c ≤ C`. The case `c = 1` is the last sentence of Step 3; larger `c`
bound the parts of `π` in Step 2. -/
theorem mul_pow_sq_le_mStar {c : ℕ} (hC : c ≤ C) : ((2 * k * n) ^ k ^ 2) ^ c ≤ samplingRank C n k := by
  refine le_trans ?_ (ModuleLattices.mStar_mono hn hC)
  rw [samplingRank, mul_comm c, mul_comm c, pow_mul, pow_mul, ← mul_pow, mul_right_comm, mul_pow 2]
  refine Nat.pow_le_pow_left ?_ c
  rw [← mul_pow, mul_pow _ k]
  refine Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le _).trans ?_)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.le_mul_self k])

theorem log_two_le_log_two_mul : log 2 ≤ log (2 * n) := by num

/-- The powers of `budget n k` are at most `2 ^ (C' log² m_*)`; the constant `C` of `m_*` enters with its square. -/
theorem budget_pow_le {c : ℕ} (hC' : 0 ≤ C') (h : 3 * c ≤ C' * C ^ 2) :
    (budget n k ^ c : ℕ) ≤ (2 : ℝ) ^ (C' * log (samplingRank C n k) ^ 2) := by
  set y : ℕ := k ^ 2 * (n.log2 + 1) + k ^ 4 with hy
  have degree : (n.log2 + 1 : ℕ) * log 2 ≤ log (2 * n) := by
    rw [← log_pow]
    exact log_le_log (by positivity)
      (mod_cast by rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega)))
  have le_log : C * log 2 * y ≤ log (samplingRank C n k) := by
    rw [ModuleLattices.log_mStar hn, hy]
    push_cast at degree ⊢
    nlinarith [mul_le_mul_of_nonneg_left degree (show (0 : ℝ) ≤ C * k ^ 2 by positivity)]
  have log_sq : 1 ≤ 3 * log 2 ^ 2 := by nlinarith [log_two_gt_d9]
  rw [budget, ← hy, ← pow_mul, Nat.cast_pow, ← rpow_natCast, Nat.cast_mul, Nat.cast_pow, mul_comm]
  refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
  calc (c : ℝ) * y ^ 2 ≤ 3 * c * log 2 ^ 2 * y ^ 2 := by gcongr; nlinarith [c.cast_nonneg (α := ℝ)]
    _ ≤ C' * C ^ 2 * log 2 ^ 2 * y ^ 2 := by gcongr
    _ = C' * (C * log 2 * y) ^ 2 := by ring
    _ ≤ _ := by gcongr

omit hn in
/-- PAPER. Text after Theorem A: `log 2n ≤ log m_*` and `k⁴ ≤ log m_*` for `C ≥ 2`. -/
theorem le_log_mStar (hn : 1 ≤ n) (hk : 1 ≤ k) (hC : 2 ≤ C) :
    log (2 * n) ≤ log (samplingRank C n k) ∧ (k : ℝ) ^ 4 ≤ log (samplingRank C n k) := by
  have two_le : (2 : ℝ) ≤ C := mod_cast hC
  have degree := log_two_le_log_two_mul hn
  have square : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ (mod_cast hk)
  have fourth : (1 : ℝ) ≤ k ^ 4 := one_le_pow₀ (mod_cast hk)
  have log_two := log_two_gt_d9
  have first : log (2 * n) ≤ C * k ^ 2 * log (2 * n) := le_mul_of_one_le_left (by linarith) (by nlinarith)
  have second : (k : ℝ) ^ 4 ≤ C * k ^ 4 * log 2 := by
    nlinarith [mul_le_mul two_le log_two.le (by norm_num) (by linarith)]
  rw [ModuleLattices.log_mStar hn]
  constructor <;> linarith

omit hn in
/-- PAPER. Text after Theorem A: `log m_* ≤ C (k² log 2n + k⁴)`. -/
theorem log_mStar_le_mul (hn : 1 ≤ n) : log (samplingRank C n k) ≤ C * (k ^ 2 * log (2 * n) + k ^ 4) := by
  rw [ModuleLattices.log_mStar hn]
  gcongr
  exact mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])

/-- The numbers `2 ^ (C' log² m_*)` are at most powers of `budget n k`. -/
theorem le_budget_pow {c : ℕ} (h₀ : 0 ≤ C') (h : 1.1 * C ^ 2 * C' ≤ c) :
    (2 : ℝ) ^ (C' * log (samplingRank C n k) ^ 2) ≤ (budget n k ^ c : ℕ) := by
  set y : ℕ := k ^ 2 * (n.log2 + 1) + k ^ 4 with hy
  have degree : log (2 * n) ≤ (n.log2 + 2 : ℕ) * log 2 := by
    rw [← log_pow]
    exact log_le_log (by positivity) (mod_cast by rw [pow_succ']; exact Nat.mul_le_mul_left 2 Nat.lt_log2_self.le)
  have square : 2 * k ^ 2 ≤ y := by nlinarith [Nat.le_self_pow two_ne_zero (k ^ 2)]
  have star : log (samplingRank C n k) ≤ 1.04 * C * y :=
    calc _ ≤ C * (k ^ 2 * ((n.log2 + 2 : ℕ) * log 2) + k ^ 4 * log 2) := by rw [ModuleLattices.log_mStar hn]; gcongr
      _ = C * log 2 * (y + k ^ 2) := by rw [hy]; push_cast; ring
      _ ≤ C * 0.6931471808 * (y + y / 2) := by
        gcongr
        exacts [log_two_lt_d9.le, (le_div_iff₀' two_pos).2 (mod_cast square)]
      _ ≤ _ := by nlinarith [show (0 : ℝ) ≤ C * y by positivity]
  rw [budget, ← hy, ← pow_mul, Nat.cast_pow, ← rpow_natCast _ (_ * c), Nat.cast_mul, Nat.cast_pow, mul_comm _ (c : ℝ)]
  refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
  grw [star, ← h]
  nlinarith [show (0 : ℝ) ≤ C ^ 2 * C' * y ^ 2 by positivity]

end

/-! ## The two numbers

A number of the size `2 ^ (C log² m_*)`, whose powers bound the number of elementary circuits of a call to the sampler
and `2 ^ (log² 2n)`, and a bound of the size `m_*` for everything else. The degrees in the two are kept apart. -/

/-- The binary logarithm of `mStar Const.CA n k`, if `n` is a power of two. -/
@[expose] def mExp (n k : ℕ) : ℕ := Const.CA * (k ^ 2 * (n.log2 + 1) + k ^ 4)

/-- The binary logarithm of the bound for the dimensions in Theorem A, its constants being named apart: the ranks
over `𝒪_N` are at most `2k` in Find and four in RankTwo_N. -/
@[expose] def dimExp (n k : ℕ) : ℕ :=
  (Const.CM + 4) * (2 * max k 2) ^ 2 * (2 * n.log2 + 1) + Const.CD * (2 * max k 2) ^ 4

/-- Its 33rd power bounds the number of elementary circuits of a call to the sampler. -/
@[expose] def unitsA (n k : ℕ) : ℕ := 2 ^ ((dimExp n k + 1) ^ 2 / 8 + 2 ^ 10)

/-- A bound for the other numbers. -/
@[expose] def restA (n k : ℕ) : ℕ := 2 ^ (mExp n k + dimExp n k)

/-- Proof of Theorem A, Step 3, for the dimensions. -/
theorem mDim_le_two_pow {n k l δ : ℕ} (hN : 2 ^ l ≤ n) (hδ : δ ≤ 2 * k) :
    mDim (2 ^ l) (max δ 4) (1 / 2 ^ l : ℚ) ≤ 2 ^ dimExp n k := by
  have level : l ≤ n.log2 := (Nat.le_log2 (by have := l.two_pow_pos; omega)).2 hN
  have rank : max δ 4 ≤ 2 * max k 2 := by omega
  have base : (2 * (2 ^ l : ℕ) / (1 / 2 ^ l : ℚ) : ℝ) = 2 ^ (2 * l + 1) := by
    push_cast
    field_simp
    ring
  rw [mDim, base, Nat.ceil_le, ← pow_mul, ← pow_add, dimExp, mul_comm (2 * l + 1)]
  push_cast
  gcongr
  exact one_le_two

theorem two_pow_dimExp_le {a k : ℕ} (hk : 1 ≤ k) : 2 ^ dimExp (2 ^ a) k ≤ samplingRank Const.CA (2 ^ a) k := by
  have rank : 2 * max k 2 ≤ 4 * k := by omega
  have constant : 272 * Const.CD ≤ Const.CA := by unfold Const.CA Const.CR; omega
  rw [ModuleLattices.mStar_two_pow]
  refine Nat.pow_le_pow_right two_pos ?_
  calc _ ≤ Const.CD * (4 * k) ^ 2 * (2 * (2 ^ a).log2 + 1) + Const.CD * (4 * k) ^ 4 := by
        unfold dimExp
        gcongr
        exact Const.lt_CD.le
    _ ≤ 272 * Const.CD * (k ^ 2 * ((2 ^ a).log2 + 1) + k ^ 4) := by
        ring_nf
        omega
    _ ≤ _ := Nat.log2_two_pow ▸ Nat.mul_le_mul_right _ constant

/-- A linear bound for the logarithm of the dimensions gives the exponent of `unitsA`. -/
private theorem unitsA_le {n k u y : ℕ} (hy : 1 ≤ y) (h : dimExp n k + 1 ≤ u * y) :
    unitsA n k ≤ 2 ^ (y ^ 2 * (u ^ 2 / 8 + 1 + 2 ^ 10)) := by
  refine Nat.pow_le_pow_right two_pos ?_
  have square : (dimExp n k + 1) ^ 2 ≤ y ^ 2 * u ^ 2 := (Nat.pow_le_pow_left h 2).trans_eq (by ring)
  have eighth : y ^ 2 * u ^ 2 ≤ 8 * (y ^ 2 * (u ^ 2 / 8 + 1)) :=
    (Nat.mul_le_mul_left _ (by omega)).trans_eq (mul_left_comm ..)
  rw [mul_add (y ^ 2)]
  exact add_le_add (Nat.div_le_of_le_mul (square.trans eighth)) (Nat.le_mul_of_pos_left _ (by positivity))

/-- The number `k² lg n + k⁴` for the rank `max k 2`. -/
@[expose] def wideExp (n k : ℕ) : ℕ := max k 2 ^ 2 * n.log2 + max k 2 ^ 4

private theorem four_mul_sq_le (k : ℕ) : 4 * max k 2 ^ 2 ≤ max k 2 ^ 4 :=
  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_max_right k 2) 2)).trans_eq (by ring)

private theorem sixteen_le_wideExp (n k : ℕ) : 16 ≤ wideExp n k :=
  le_add_left (Nat.pow_le_pow_left (le_max_right k 2) 4)

/-- `17 = 2⁴ + 1`: the term `4 k²` is at most `k⁴`. -/
private theorem dimExp_lt (n k : ℕ) : dimExp n k + 1 ≤ 17 * Const.CD * wideExp n k :=
  calc dimExp n k + 1
      ≤ Const.CD * (2 * max k 2) ^ 2 * (2 * n.log2 + 1) + Const.CD * (2 * max k 2) ^ 4 := by
        refine Nat.add_lt_add_right ?_ _
        gcongr
        exact Const.lt_CD
    _ = Const.CD * (8 * (max k 2 ^ 2 * n.log2) + 4 * max k 2 ^ 2 + 16 * max k 2 ^ 4) := by ring
    _ ≤ Const.CD * (17 * wideExp n k) := Nat.mul_le_mul_left _ (by have := four_mul_sq_le k; unfold wideExp; omega)
    _ = _ := by ring

private theorem mExp_le (n k : ℕ) : mExp n k ≤ 2 * Const.CA * wideExp n k :=
  calc mExp n k ≤ Const.CA * (max k 2 ^ 2 * (n.log2 + 1) + max k 2 ^ 4) := by
        unfold mExp
        gcongr <;> exact le_max_left ..
    _ ≤ Const.CA * (2 * wideExp n k) :=
        Nat.mul_le_mul_left _ (by have := four_mul_sq_le k; rw [mul_add_one]; unfold wideExp; omega)
    _ = _ := by ring

/-- The slope of `dimExp` in `lg n` is at least `32 C_M > 3 · 2^28`, and `(3 · 2^28)² / 8 > 2^56`. -/
private theorem sq_mul_le_dimExp (a k : ℕ) : (a + 2) ^ 2 * 2 ^ 56 ≤ (dimExp (2 ^ a) k + 1) ^ 2 / 8 := by
  obtain ⟨-, -, -, -, -, value⟩ := Const.values
  have rank : 4 ≤ 2 * max k 2 := by omega
  have large : 3 * 2 ^ 28 * (a + 2) ≤ dimExp (2 ^ a) k + 1 :=
    calc _ ≤ (Const.CM + 4) * 4 ^ 2 * (2 * a + 1) + (Const.CM + 4) * 4 ^ 4 := by rw [value]; omega
      _ ≤ _ := by
        rw [dimExp, Nat.log2_two_pow]
        exact le_add_right (by gcongr; exact Const.lt_CD.le)
  rw [Nat.le_div_iff_mul_le (by decide)]
  calc _ = 8 * 2 ^ 56 * (a + 2) ^ 2 := by ring
    _ ≤ (3 * 2 ^ 28) ^ 2 * (a + 2) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ _ := (mul_pow ..).ge.trans (Nat.pow_le_pow_left large 2)

/-- The exponent `dimExp + 1` is `s lg n + t` with `4 t ≤ (4k)² s`, because `C_D ≤ 3 (C_M + 4) / 2`. -/
private theorem exists_dimExp_eq (k : ℕ) :
    ∃ᵈ (s : ℕ) (t : ℕ), (∀ a, dimExp (2 ^ a) k + 1 = s * a + t) ∧ 4 * t ≤ 16 * max k 2 ^ 2 * s := by
  refine ⟨2 * ((Const.CM + 4) * (2 * max k 2) ^ 2),
    (Const.CM + 4) * (2 * max k 2) ^ 2 + Const.CD * (2 * max k 2) ^ 4 + 1,
    fun a => by rw [dimExp, Nat.log2_two_pow]; ring, ?_⟩
  have constant : 2 * Const.CD ≤ 3 * (Const.CM + 4) := by unfold Const.CD; omega
  have fourth : 2 * Const.CD * max k 2 ^ 4 ≤ 3 * (Const.CM + 4) * max k 2 ^ 4 := Nat.mul_le_mul_right _ constant
  have second : (Const.CM + 4) * (4 * max k 2 ^ 2) ≤ (Const.CM + 4) * max k 2 ^ 4 :=
    Nat.mul_le_mul_left _ (four_mul_sq_le k)
  have pos : 0 < (Const.CM + 4) * max k 2 ^ 4 := by positivity
  linarith

/-- The square of `s a + t` in terms of `e a + 2 a²`. -/
private theorem sq_linear_le {s t e : ℕ} (h : 4 * t ≤ e * s) (a : ℕ) :
    (s * a + t) ^ 2 / 8 ≤ (a * e + 2 * a ^ 2) * (s ^ 2 / 16 + 1) + (t ^ 2 / 8 + 1) := by logs

/-- The two numbers are polynomially bounded. -/
structure Room (Γ : Ctx) (n k : Γ.ι → ℕ) : Prop where
  units : PBd Γ fun i => unitsA (n i) (k i)
  rest : PBd Γ fun i => restA (n i) (k i)

variable {Γ : Ctx} {n k n' k' : Γ.ι → ℕ}

namespace Room

theorem mono (h : Room Γ n k) (hn : ∀ i, n' i ≤ n i) (hk : ∀ i, k' i ≤ k i) : Room Γ n' k' :=
  have lg (i) : (n' i).log2 ≤ (n i).log2 := by simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (hn i)
  have exp (i) : mExp (n' i) (k' i) ≤ mExp (n i) (k i) := by
    have := lg i
    have := hk i
    unfold mExp
    gcongr
  have dim (i) : dimExp (n' i) (k' i) ≤ dimExp (n i) (k i) := by
    have := lg i
    have := hk i
    unfold dimExp
    gcongr
  ⟨h.units.of_le fun i => by have := dim i; unfold unitsA; gcongr,
    h.rest.of_le fun i => by have := exp i; have := dim i; unfold restA; gcongr⟩

local_rules [weaken] Room

theorem units_dim (h : Room Γ n k) : PBd Γ fun i => QL.units (2 ^ dimExp (n i) (k i)) :=
  (h.units.pow 33).of_le fun i => by
    rw [QL.units, unitsExp_two_pow, unitsA, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)

theorem mStar (h : Room Γ n k) (hn : ∀ i, ∃ a, n i = 2 ^ a) :
    PBd Γ fun i => samplingRank Const.CA (n i) (k i) := h.rest.of_le fun i => by
  obtain ⟨a, e⟩ := hn i
  rw [e, ModuleLattices.mStar_two_pow, restA, mExp, Nat.log2_two_pow]
  exact Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)

theorem quasi_pow (h : Room Γ n k) (hn : ∀ i, ∃ a, n i = 2 ^ a) (c : ℕ) :
    PBd Γ fun i => quasi (n i) ^ c := (h.units.pow (c / 2 ^ 56 + 1)).of_le fun i => by
  obtain ⟨a, e⟩ := hn i
  rw [e, QL.quasi, Nat.size_pow, unitsA, ← pow_mul, ← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  calc (a + 2) ^ 2 * c ≤ (a + 2) ^ 2 * (2 ^ 56 * (c / 2 ^ 56 + 1)) :=
        Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ c (by norm_num)).le
    _ ≤ _ := (mul_assoc ..).ge.trans (Nat.mul_le_mul_right _ (le_add_right (sq_mul_le_dimExp ..)))

/-- For all ranks. -/
theorem of_two_pow (h : PBd Γ fun i => 2 ^ wideExp (n i) (k i) ^ 2) : Room Γ n k := by
  have power (e : ℕ) : PBd Γ fun i => 2 ^ (wideExp (n i) (k i) ^ 2 * e) := (h.pow e).of_le fun i => (pow_mul ..).le
  let c := 2 * Const.CA + 17 * Const.CD
  refine ⟨(power _).of_le fun i => unitsA_le (le_trans (by decide) (sixteen_le_wideExp ..)) (dimExp_lt ..),
    (power (c / 16 + 1)).of_le fun i => Nat.pow_le_pow_right two_pos ?_⟩
  calc mExp (n i) (k i) + dimExp (n i) (k i) ≤ c * wideExp (n i) (k i) :=
        (add_le_add (mExp_le ..) ((Nat.le_succ _).trans (dimExp_lt ..))).trans_eq (add_mul ..).symm
    _ ≤ 16 * (c / 16 + 1) * wideExp (n i) (k i) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ wideExp (n i) (k i) * (c / 16 + 1) * wideExp (n i) (k i) := by gcongr; exact sixteen_le_wideExp ..
    _ = _ := by ring

theorem of_budget (h : PBd Γ fun i => budget (n i) (max (k i) 2)) : Room Γ n k :=
  of_two_pow (h.of_le fun i => by unfold budget wideExp; gcongr; omega)

/-- For a fixed rank the terms below `lg² n` in the exponents are paid by a power of `n` and by constants. -/
theorem of_level {a : Γ.ι → ℕ} {k : ℕ} (h : PBd Γ fun i => (2 ^ a i) ^ (16 * max k 2 ^ 2) * 2 ^ (2 * a i ^ 2)) :
    Room Γ (fun i => 2 ^ a i) fun _ => k := by
  have power (m d : ℕ) : PBd Γ fun i => 2 ^ ((a i * (16 * max k 2 ^ 2) + 2 * a i ^ 2) * m + d) :=
    ((h.pow m).mul ((PBd.two_pow d).add (.const 1))).of_le fun _ => by
      rw [Nat.sub_add_cancel Nat.one_le_two_pow, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
  obtain ⟨s, t, dim, small⟩ := exists_dimExp_eq k
  obtain ⟨s', t', star⟩ : ∃ᵈ (s' : ℕ) (t' : ℕ), ∀ a, mExp (2 ^ a) k = s' * a + t' :=
    ⟨Const.CA * k ^ 2, Const.CA * (k ^ 2 + k ^ 4), fun a => by rw [mExp, Nat.log2_two_pow]; ring⟩
  let m := (s' + s) / (16 * max k 2 ^ 2) + 1
  have slope : s' + s ≤ 16 * max k 2 ^ 2 * m := (Nat.lt_mul_div_succ _ (by positivity)).le
  refine ⟨(power (s ^ 2 / 16 + 1) (t ^ 2 / 8 + 1 + 2 ^ 10)).of_le fun i => ?_,
    (power m (t' + t)).of_le fun i => Nat.pow_le_pow_right two_pos ?_⟩
  · rw [unitsA, dim, ← add_assoc]
    exact Nat.pow_le_pow_right two_pos (Nat.add_le_add_right (sq_linear_le small _) _)
  · calc mExp (2 ^ a i) k + dimExp (2 ^ a i) k ≤ a i * (s' + s) + (t' + t) := by linarith [star (a i), dim (a i)]
      _ ≤ a i * (16 * max k 2 ^ 2) * m + (t' + t) := by rw [mul_assoc]; gcongr
      _ ≤ _ := by gcongr; exact Nat.le_add_right ..

variable (h : Room Γ n k) (hn : Poly Γ n) (hk : Poly Γ k)
include h hn hk

/-- In binary, in a time that does not depend on the number itself. -/
theorem poly_units : Poly Γ fun i => unitsA (n i) (k i) :=
  have exp (i) : dimExp (n i) (k i) + 1 ≤ restA (n i) (k i) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..))
  (Poly.const 2).nat_pow (.of_bd (by poly [dimExp]) (((h.rest.pow 2).add (.const (2 ^ 10))).of_le
    fun i => Nat.add_le_add_right ((Nat.div_le_self ..).trans (by gcongr; exact exp i)) _))

theorem poly_rest : Poly Γ fun i => restA (n i) (k i) :=
  (Poly.const 2).nat_pow (.of_bd (by poly [mExp, dimExp]) (h.rest.of_le fun _ => Nat.lt_two_pow_self.le))

end Room

end QL

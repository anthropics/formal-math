/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.KEM.Family
import QL.P01.KEM.Codec
import QL.Comb.Sums
import Mathlib.Tactic.NormNum.Prime
import QL.Num.Logs.Basic

/-! Section 12.5: Table 12.1, the parameter sets of the standards, and the remarks before and after the table. -/

public section

open scoped QL.P01.ModuleLWE

namespace QL.KEM

open MLWE Real

/-! ### The conditions of the table -/

/-- `σ_s`, `σ_e`, `B₀` for the keys of ML-KEM-512. -/
@[expose] noncomputable def errKey512 : ErrParams := errOf (3 / 2) (3 / 2) (5 / 2) (by norm_num)

/-- `σ_s`, `σ_e`, `B₀` for the keys of ML-KEM-768 and ML-KEM-1024. -/
@[expose] noncomputable def errKey768 : ErrParams := errOf 1 1 2 (by norm_num)

/-- `σ_s`, `σ_e`, `B₀` for the ciphertexts of ML-KEM-512. -/
@[expose] noncomputable def errCipher512 : ErrParams := errOf (3 / 2) (193 / 100) (29 / 10) (by norm_num)

/-- `σ_s`, `σ_e`, `B₀` for the ciphertexts of ML-KEM-768. -/
@[expose] noncomputable def errCipher768 : ErrParams := errOf 1 (193 / 100) (29 / 10) (by norm_num)

/-- `σ_s`, `σ_e`, `B₀` for the ciphertexts of ML-KEM-1024. -/
@[expose] noncomputable def errCipher1024 : ErrParams := errOf 1 (1387 / 1000) (13 / 5) (by norm_num)

/-- `σ_s`, `σ_e`, `B₀` for ML-DSA-44 and ML-DSA-87. -/
@[expose] noncomputable def errDsa44 : ErrParams := errOf 2 5620369 (7 / 4) (by norm_num)

/-- `σ_s`, `σ_e`, `B₀` for ML-DSA-65. -/
@[expose] noncomputable def errDsa65 : ErrParams := errOf (20 / 3) 5620374 (7 / 4) (by norm_num)

private theorem sum_sq_Ioc : ∑ r ∈ Finset.Ioc (-2 ^ 12 : ℤ) (2 ^ 12), r ^ 2 = 45812985856 := by
  have sum_Icc := Finset.sum_Icc_neg_intCast_sq (K := ℚ) 4096
  rw [← Finset.Ioc_insert_left (by norm_num), Finset.sum_insert (by simp)] at sum_Icc
  refine Int.cast_injective (α := ℚ) ?_
  norm_num at sum_Icc ⊢
  linarith

theorem dsaKey_moment (k l η : ℕ) : (dsaKey k l η).moment = 1023 * 45812985856 / 8380417 := by
  simp only [dsaKey, sum_sq_Ioc]
  norm_num

section

variable {k l η₁ R a₀ k' : ℕ} {M V V' B₀ ωsq γ₀ η : ℚ} {h : 0 < V ∧ V ≤ V' ∧ 1 ≤ B₀} {c : ℝ} (hη : 1 ≤ η₁)
include hη

private theorem kemKey_meets (listed : kemKey k η₁ ∈ families)
    (H : (kemKey k η₁).Checks (η₁ / 2) (η₁ / 2) η₁ η₁ 0 1 V V' B₀ c ωsq γ₀ η a₀ k') :
    (kemKey k η₁).Meets (errOf V V' B₀ h) c ωsq γ₀ η a₀ k' :=
  H.meets listed (centered_binomial η₁) (centered_binomial η₁) (binomial_zero_le hη)

private theorem kemCipher_meets (listed : kemCipher k η₁ R M ∈ families)
    (H : (kemCipher k η₁ R M).Checks (η₁ / 2) 1 η₁ 2 R 2 V V' B₀ c ωsq γ₀ η a₀ k') :
    (kemCipher k η₁ R M).Meets (errOf V V' B₀ h) c ωsq γ₀ η a₀ k' :=
  H.meets listed (centered_binomial η₁) (by simpa [kemCipher] using centered_binomial 2) (binomial_zero_le hη)

private theorem dsaKey_meets (listed : dsaKey k l η₁ ∈ families)
    (H : (dsaKey k l η₁).Checks (η₁ * (η₁ + 1) / 3) (η₁ * (η₁ + 1) / 3) η₁ η₁ 4096 1677 V V' B₀ c ωsq γ₀ η a₀ k') :
    (dsaKey k l η₁).Meets (errOf V V' B₀ h) c ωsq γ₀ η a₀ k' :=
  H.meets listed (centered_flat η₁) (centered_flat η₁) (flat_zero_le hη)

end

/-- Table 12.1, the keys of ML-KEM-512. -/
theorem meets_key512 : (kemKey 2 3).Meets errKey512 0.86 1 (291 / 200) (1 / 64) 29 (2 ^ 16) := by
  refine kemKey_meets (by norm_num) (by simp [families]) ?_
  constructor <;> norm_num [kemKey, decays_iff]

/-- Table 12.1, the keys of ML-KEM-768. -/
theorem meets_key768 : (kemKey 3 2).Meets errKey768 0.86 1 (137 / 100) (1 / 10) 29 (2 ^ 9) := by
  refine kemKey_meets (by norm_num) (by simp [families]) ?_
  constructor <;> norm_num [kemKey, decays_iff]

/-- Table 12.1, the keys of ML-KEM-1024. -/
theorem meets_key1024 : (kemKey 4 2).Meets errKey768 0.86 1 (1271 / 1000) (1 / 256) 29 (2 ^ 18) := by
  refine kemKey_meets (by norm_num) (by simp [families]) ?_
  constructor <;> norm_num [kemKey, decays_iff]

/-- Table 12.1, the ciphertexts of ML-KEM-512. -/
theorem meets_cipher512 :
    (kemCipher 2 3 2 (3076 / 3329)).Meets errCipher512 0.86 (193 / 150) (171 / 125) (1 / 80) 30 (2 ^ 18) := by
  refine kemCipher_meets (by norm_num) (by simp [families]) ?_
  constructor <;> norm_num [kemCipher, decays_iff]

/-- Table 12.1, the ciphertexts of ML-KEM-768. -/
theorem meets_cipher768 :
    (kemCipher 3 2 2 (3076 / 3329)).Meets errCipher768 0.86 (193 / 100) (1241 / 1000) (1 / 128) 30 (2 ^ 19) := by
  refine kemCipher_meets (by norm_num) (by simp [families]) ?_
  constructor <;> norm_num [kemCipher, decays_iff]

/-- Table 12.1, the ciphertexts of ML-KEM-1024. -/
theorem meets_cipher1024 :
    (kemCipher 4 2 1 (1281 / 3329)).Meets errCipher1024 0.86 (1387 / 1000) (117 / 100) (1 / 200) 30 (2 ^ 19) := by
  refine kemCipher_meets (by norm_num) (by simp [families]) ?_
  constructor <;> norm_num [kemCipher, decays_iff]

/-- Table 12.1, ML-DSA-44. -/
theorem meets_dsa44 : (dsaKey 4 4 2).Meets errDsa44 0.95 (5620369 / 2) (26 / 25) (1 / 100) 30 (2 ^ 15) := by
  refine dsaKey_meets (by norm_num) (by simp [families]) ?_
  simp only [dsaKey, sum_sq_Ioc]
  constructor <;> norm_num [decays_iff]

/-- Table 12.1, ML-DSA-65. -/
theorem meets_dsa65 : (dsaKey 6 5 4).Meets errDsa65 0.95 (8430561 / 10) (26 / 25) (1 / 100) 30 (2 ^ 14) := by
  refine dsaKey_meets (by norm_num) (by simp [families]) ?_
  simp only [dsaKey, sum_sq_Ioc]
  constructor <;> norm_num [decays_iff]

/-- Table 12.1, ML-DSA-87. -/
theorem meets_dsa87 : (dsaKey 8 7 2).Meets errDsa44 0.95 (5620369 / 2) (26 / 25) (1 / 100) 30 (2 ^ 14) := by
  refine dsaKey_meets (by norm_num) (by simp [families]) ?_
  simp only [dsaKey, sum_sq_Ioc]
  constructor <;> norm_num [decays_iff]

/-! ### Members of the families for ML-KEM -/

theorem member_kemKey (k η : ℕ) {a q : ℕ} (ha : 8 ≤ a) (hq : q.Prime) (h : 13 * 2 ^ a ≤ q) :
    (kemKey k η).Member a (0 : ZMod q → ℤ) :=
  ⟨ha, hq, h, by simp [kemKey], by simp [kemKey]⟩

/-- The rounding `χ = -c` of the ciphertexts. -/
theorem member_kemCipher (k η : ℕ) {a q d R : ℕ} {M : ℚ} (ha : 8 ≤ a) (hq : q.Prime) (h : 13 * 2 ^ a ≤ q)
    (hR : ∀ y : ZMod q, |roundErr d y| ≤ R) (hM : ∑ y ∈ Finset.range q, roundErr d (y : ZMod q) ^ 2 ≤ 1.005 * M * q) :
    (kemCipher k η R M).Member a fun y : ZMod q => -roundErr d y :=
  ⟨ha, hq, h, fun y => abs_le.1 ((abs_neg _).trans_le (hR y)), by simpa [kemCipher] using hM⟩

/-- PAPER. After Lemma 12.13, first item: in the standard, where `d_u ≥ 10`, the coefficients of `c(ŭ)` have absolute
values at most `3329 / 2^11 + 1/2 < 3`. -/
theorem abs_roundErr_standard {d : ℕ} (hd : 10 ≤ d) (y : ZMod 3329) :
    |(roundErr d y : ℚ)| ≤ 3329 / 2 ^ 11 + 1 / 2 ∧ (3329 / 2 ^ 11 + 1 / 2 : ℚ) < 3 := by
  have scaled : 2 ^ (d + 1) * |(roundErr d y : ℚ)| ≤ 3329 + 2 ^ d := mod_cast abs_roundErr_le (d := d) y
  refine ⟨?_, by norm_num⟩
  calc |(roundErr d y : ℚ)| ≤ (3329 + 2 ^ d) / 2 ^ (d + 1) := (le_div_iff₀' (by positivity)).2 scaled
    _ = 3329 / 2 ^ (d + 1) + 1 / 2 := by field
    _ ≤ _ := by gcongr; exacts [one_le_two, by omega]

private theorem member_kemCipher_standard (k η : ℕ) {d R M : ℕ} (hR : ∀ y : ZMod 3329, |roundErr d y| ≤ R)
    (hM : ∑ y ∈ Finset.range 3329, roundErr d (y : ZMod 3329) ^ 2 = M) :
    (kemCipher k η R (M / 3329)).Member 8 fun y : ZMod 3329 => -roundErr d y := by
  refine member_kemCipher k η le_rfl (by norm_num) (by norm_num) hR ?_
  rw [hM]
  push_cast
  linarith [M.cast_nonneg (α := ℚ)]

/-- The parameter sets of the standard are members, with the second moments of the families. -/
theorem member_standard : (kemKey 2 3).Member 8 (0 : ZMod 3329 → ℤ) ∧ (kemKey 3 2).Member 8 (0 : ZMod 3329 → ℤ) ∧
    (kemKey 4 2).Member 8 (0 : ZMod 3329 → ℤ) ∧
    (kemCipher 2 3 2 (3076 / 3329)).Member 8 (fun y : ZMod 3329 => -roundErr 10 y) ∧
    (kemCipher 3 2 2 (3076 / 3329)).Member 8 (fun y : ZMod 3329 => -roundErr 10 y) ∧
    (kemCipher 4 2 1 (1281 / 3329)).Member 8 (fun y : ZMod 3329 => -roundErr 11 y) ∧
    ∑ y ∈ Finset.range 3329, roundErr 10 (y : ZMod 3329) ^ 2 = 3076 ∧
    ∑ y ∈ Finset.range 3329, roundErr 11 (y : ZMod 3329) ^ 2 = 1281 := by
  have key (k η) : (kemKey k η).Member 8 (0 : ZMod 3329 → ℤ) := member_kemKey k η le_rfl (by norm_num) (by norm_num)
  have range_ten (y : ZMod 3329) : |roundErr 10 y| ≤ (2 : ℕ) :=
    have ⟨le, lt⟩ := abs_roundErr_standard le_rfl y
    Int.le_of_lt_add_one (mod_cast le.trans_lt lt)
  have range_eleven (y : ZMod 3329) : |roundErr 11 y| ≤ (1 : ℕ) := by
    have := abs_roundErr_le (d := 11) y
    omega
  have moment_ten : ∑ y ∈ Finset.range 3329, roundErr 10 (y : ZMod 3329) ^ 2 = (3076 : ℕ) := by decide +kernel
  have moment_eleven : ∑ y ∈ Finset.range 3329, roundErr 11 (y : ZMod 3329) ^ 2 = (1281 : ℕ) := by decide +kernel
  exact ⟨key .., key .., key .., member_kemCipher_standard 2 3 range_ten moment_ten,
    member_kemCipher_standard 3 2 range_ten moment_ten, member_kemCipher_standard 4 2 range_eleven moment_eleven,
    moment_ten, moment_eleven⟩

/-! ### The condition of Theorem 9.1 may fail -/

/-- For `m = d` and `q < 4 ρ n`, where `ρ n` is the lower bound in Table 12.1, the condition `3 σ √(kn) ≤ q^(m/k)` of
Theorem 9.1 fails. -/
theorem not_rate_three_of_mem {F : Family} (hF : F ∈ families) (square : F.m = F.d) {n q : ℕ}
    (hq : q < 4 * F.ratio * n) {σ : ℝ} (h0 : 0 ≤ σ) (hσ : ∫ x : ℤ, (x : ℝ) ^ 2 ∂F.lawE + F.moment ≤ σ ^ 2) :
    ¬3 * σ * √((F.d + F.m) * n) ≤ (q : ℝ) ^ ((F.m : ℝ) / (F.d + F.m)) := by
  have ⟨η, ratio, moment⟩ :
      ∃ η : ℕ, 4 * F.ratio ≤ 9 * η * F.d ∧ (η : ℝ) / 2 ≤ ∫ x : ℤ, (x : ℝ) ^ 2 ∂F.lawE + F.moment := by
    have key (k η) (h : 52 ≤ 9 * η * k) : ∃ η' : ℕ, 4 * (kemKey k η).ratio ≤ 9 * η' * (kemKey k η).d ∧
        (η' : ℝ) / 2 ≤ ∫ x : ℤ, (x : ℝ) ^ 2 ∂(kemKey k η).lawE + (kemKey k η).moment :=
      ⟨η, h, by simp [kemKey, (centered_binomial η).moment]⟩
    have cipher (k η R M) (η' : ℕ) (h : 52 ≤ 9 * η' * k) (h' : (η' : ℚ) / 2 ≤ 1 + M) :
        ∃ η' : ℕ, 4 * (kemCipher k η R M).ratio ≤ 9 * η' * (kemCipher k η R M).d ∧
          (η' : ℝ) / 2 ≤ ∫ x : ℤ, (x : ℝ) ^ 2 ∂(kemCipher k η R M).lawE + (kemCipher k η R M).moment :=
      ⟨η', h, by simpa [kemCipher, (centered_binomial 2).moment] using Rat.cast_le (K := ℝ).2 h'⟩
    simp only [families, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    iterate 3 exact key _ _ (by norm_num)
    · exact cipher _ _ _ _ 3 (by norm_num) (by norm_num)
    iterate 2 exact cipher _ _ _ _ 2 (by norm_num) (by norm_num)
    · refine ⟨4000, by norm_num [dsaKey],
        le_add_of_nonneg_of_le (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) ?_⟩
      norm_num [dsaKey_moment]
    all_goals exact absurd square (by norm_num [dsaKey])
  rw [square]
  exact not_rate_three (hq.trans_le (Nat.mul_le_mul_right _ ratio)) h0 (moment.trans hσ)

/-! ### Members of the families for ML-DSA -/

/-- Samples in ML-DSA: for `t = A s₁ + s₂`, the rows of `(A, 2^13 t₁)` are rounded samples with `χ = -t_l`. -/
theorem isSolution_highPart {n q k l : ℕ} [NeZero n] [NeZero q] (A : Matrix (Fin k) (Fin l) (NegacyclicMod n q))
    (s₁ : Fin l → Negacyclic ℤ n) (s₂ : Fin k → Negacyclic ℤ n) :
    IsSolution A (reduceVector q ((2 ^ 13 : ℤ) • roundBy highPart (MLWE.sample A s₁ s₂))) s₁
      (roundedErr (fun y => -lowPart y) A s₁ s₂) := by
  have sample_eq : MLWE.sample A s₁ (roundedErr (fun y => -lowPart y) A s₁ s₂) =
      MLWE.sample A s₁ s₂ + reduceVector q (roundBy (fun y => -lowPart y) (MLWE.sample A s₁ s₂)) := by
    funext i
    simp [MLWE.sample, roundedErr, add_assoc, reduceVector]
  rw [IsSolution, sample_eq]
  refine funext fun i => Negacyclic.coefficients_injective (funext fun j => ?_)
  simp only [Pi.add_apply, map_add, Negacyclic.coefficients_reduce, Pi.smul_apply,
    map_smul, roundBy,
    Negacyclic.coefficients_ofCoefficients, smul_eq_mul, mul_highPart]
  simp [sub_eq_add_neg]

/-- The squares of `t_l` over one full system of residues modulo `2^13`. -/
private theorem sum_period : ∑ y ∈ Finset.range (2 ^ 13), (y : ZMod (2 ^ 13)).valMinAbs ^ 2 = 45812985856 := by
  rw [← sum_sq_Ioc]
  refine Finset.sum_nbij' (fun y => (y : ZMod (2 ^ 13)).valMinAbs) (fun r => (r : ZMod (2 ^ 13)).val)
    (fun y _ => ?_) (fun r _ => Finset.mem_range.2 (ZMod.val_lt _)) (fun y hy => ?_) (fun r hr => ?_) fun _ _ => rfl
  · have range := ZMod.valMinAbs_mem_Ioc (y : ZMod (2 ^ 13))
    simp only [Set.mem_Ioc, Finset.mem_Ioc] at range ⊢
    omega
  · rw [ZMod.coe_valMinAbs, ZMod.val_cast_of_lt (Finset.mem_range.1 hy)]
  · rw [ZMod.natCast_zmod_val, ZMod.valMinAbs_spec]
    simp only [Set.mem_Ioc, Finset.mem_Ioc] at hr ⊢
    exact ⟨trivial, by omega⟩

private theorem sum_periods (j : ℕ) :
    ∑ y ∈ Finset.range (2 ^ 13 * j), (y : ZMod (2 ^ 13)).valMinAbs ^ 2 = j * 45812985856 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ, add_one_mul, ← sum_period]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

private theorem sum_lowPart_sq_eq (q : ℕ) : ∑ y ∈ Finset.range q, lowPart (y : ZMod q) ^ 2 =
    ∑ y ∈ Finset.range q, (y : ZMod (2 ^ 13)).valMinAbs ^ 2 :=
  Finset.sum_congr rfl fun y hy => by rw [lowPart, ZMod.val_cast_of_lt (Finset.mem_range.1 hy)]

/-- The second moment of `t_l` at `q = 8380417` is that of the family. -/
theorem sum_lowPart_sq (k l η : ℕ) :
    ∑ y ∈ Finset.range 8380417, lowPart (y : ZMod 8380417) ^ 2 = (dsaKey k l η).moment * 8380417 := by
  have sum_eq : ∑ y ∈ Finset.range 8380417, lowPart (y : ZMod 8380417) ^ 2 = 1023 * 45812985856 := by
    rw [sum_lowPart_sq_eq, show 8380417 = 2 ^ 13 * 1023 + 1 by norm_num, Finset.sum_range_succ, sum_periods]
    simp only [Nat.cast_mul, ZMod.natCast_self, zero_mul, ZMod.valMinAbs_zero]
    norm_num
  rw [dsaKey_moment, div_mul_cancel₀ _ (by norm_num)]
  exact_mod_cast sum_eq

/-- The numbers below `q` lie in `⌊q / 2^13⌋ + 1` full systems of residues. -/
private theorem sum_lowPart_sq_le (q : ℕ) :
    ∑ y ∈ Finset.range q, lowPart (y : ZMod q) ^ 2 ≤ (q / 2 ^ 13 + 1 : ℕ) * 45812985856 := by
  rw [sum_lowPart_sq_eq, ← sum_periods]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => sq_nonneg _

/-- The rounding `χ = -t_l` gives a member for every degree `n ≥ 256` and every prime `q ≥ 32736 n`. -/
theorem member_lowPart (k l η : ℕ) {a q : ℕ} (ha : 8 ≤ a) (hq : q.Prime) (h : 32736 * 2 ^ a ≤ q) :
    (dsaKey k l η).Member a fun y : ZMod q => -lowPart y := by
  refine ⟨ha, hq, h, fun y => ?_, ?_⟩
  · have := lowPart_spec y
    simp only [dsaKey]
    omega
  · have degree : 2 ^ 8 ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha
    have periods_le : (q / 2 ^ 13 + 1) * (1023 * 2 ^ 13) ≤ 1024 * q := by omega
    simp only [even_two, Even.neg_pow, dsaKey_moment]
    calc _ ≤ ((q / 2 ^ 13 + 1 : ℕ) : ℚ) * 45812985856 := by exact_mod_cast Int.cast_le.2 (sum_lowPart_sq_le q)
      _ ≤ 1024 * q / (1023 * 2 ^ 13) * 45812985856 := by
          gcongr
          rw [le_div_iff₀ (by norm_num)]
          exact_mod_cast periods_le
      _ ≤ 1.005 * (1023 * 45812985856 / 8380417) * q := by num

/-- The parameter sets of the standard (`n = 256`, `q = 8380417`) are members. -/
theorem member_dsa (k l η : ℕ) : (dsaKey k l η).Member 8 fun y : ZMod 8380417 => -lowPart y :=
  member_lowPart k l η le_rfl (by norm_num) (by norm_num)

/-! ### The parameter sets of ML-DSA: the bound of Theorem C exceeds one -/

private theorem le_two_rpow_sq {η : ℝ} (hη : 5 / 32 ≤ η) : (1.24 : ℝ) ≤ (2 ^ η) ^ 2 := by interval

/-- (Small ratio) leaves little room for `η`. -/
private theorem le_of_smallRate {d m : ℕ} {E : ErrParams} {γ₀ η V V' : ℝ} (hk : d + m ≠ 0) (hγ : 1 < γ₀) (hV : 0 ≤ V)
    (hV' : 0 ≤ V') (hs : V ≤ E.σs ^ 2) (he : V' ≤ E.σe ^ 2) (h : SmallRate 256 8380417 d m E γ₀ η)
    (large : (8380417 ^ 2) ^ m < V ^ d * V' ^ m * (1.24 * ((d + m) * 256)) ^ (d + m)) : η ≤ 5 / 32 := by
  rw [smallRate_iff_mul_le hk (by norm_num) (by norm_num) (by linarith), mul_left_comm, ← one_mul (_ ^ (_ / _ : ℝ)),
    rate_iff _ hk (by positivity) zero_le_one (by positivity)] at h
  refine le_of_not_gt fun hη => large.not_ge ?_
  have factor : 1.24 * ((d + m) * 256) ≤ (2 ^ η * γ₀ * √((d + m) * (256 : ℕ))) ^ 2 := by
    logs [le_two_rpow_sq hη.le, 0 < d + m]
  calc _ ≤ (E.σs ^ 2) ^ d * (E.σe ^ 2) ^ m * ((2 ^ η * γ₀ * √((d + m) * (256 : ℕ))) ^ 2) ^ (d + m) := by gcongr
    _ ≤ _ := by simpa using h

private theorem one_lt_first_term_of_le {k : ℕ} {η : ℝ} (hk : 8 ≤ k) (hη : η ≤ 5 / 32) :
    1 < 12 * (3 / 2) ^ k * log (2 * (8380417 : ℕ)) * exp (-(η / 5) * (256 : ℕ)) := by interval

/-- Section 12.5, "Parameter sets of ML-KEM and ML-DSA": for the rounded samples of ML-DSA-44, -65 and -87 the first
term of the bound in Theorem C (a), (c) exceeds `1` for all `γ₀` and `η` that satisfy (Small ratio). The
coefficients of `s` have the second moment `η₁ (η₁ + 1) / 3`, and those of `e` this number plus the second moment of the
rounding error. -/
theorem one_lt_first_term {k l η₁ : ℕ} (h : (k, l, η₁) ∈ [(4, 4, 2), (6, 5, 4), (8, 7, 2)]) {E : ErrParams}
    (hs : (η₁ * (η₁ + 1) / 3 : ℚ) ≤ E.σs ^ 2) (he : (η₁ * (η₁ + 1) / 3 + (dsaKey k l η₁).moment : ℚ) ≤ E.σe ^ 2)
    {γ₀ η : ℝ} (hγ : 1 < γ₀) (hr : SmallRate 256 8380417 l k E γ₀ η) :
    1 < 12 * (3 / 2) ^ (l + k) * log (2 * (8380417 : ℕ)) * exp (-(η / 5) * (256 : ℕ)) := by
  rw [dsaKey_moment] at he
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    exact one_lt_first_term_of_le (by norm_num)
      (le_of_smallRate (by norm_num) hγ (by positivity) (by positivity) hs he hr (by norm_num))

end QL.KEM

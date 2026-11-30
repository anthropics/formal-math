/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Cases
public import QL.P01.KEM.Codec
public import QL.P01.KEM.Table

/-! # Compression that is no coarser than in the standard gives a member of the families of Section 12.5 -/

public section

namespace QL.Minimal.MLKEMLike

open KEM

variable {q d : ℕ}

private theorem round_div (a : ℤ) {b : ℕ} (hb : 0 < b) : round (a / b : ℚ) = (2 * a + b) / (2 * b) := by
  have sum : (a / b + 1 / 2 : ℚ) = ((2 * a + b : ℤ) : ℚ) / (2 * b : ℕ) := by
    push_cast
    field_simp
  rw [round_eq, sum, Rat.floor_intCast_div_natCast, Nat.cast_mul, Nat.cast_two]

/-- Compression of an integer is that of its class. -/
theorem compress_eq [NeZero q] (x : ℤ) : compress q d x = KEM.compress d (x : ZMod q) := by
  have pos : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have split : 2 * (2 ^ d * x) + q = 2 ^ (d + 1) * (x % q) + q + 2 * q * (2 ^ d * (x / q)) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv x q]
    ring
  have := round_div (2 ^ d * x) (NeZero.pos q)
  push_cast at this
  rw [compress, this, split, Int.add_mul_ediv_left _ _ (by omega), Int.add_mul_emod_self_left, KEM.compress]
  push_cast
  rw [ZMod.val_intCast]

theorem decompressBit_eq (bit : Bool) : (decompressBit q bit : ZMod q) = decompress q 1 bit.toNat := by
  cases bit
  · simp [decompressBit, decompress]
  · have := round_div q (b := 2) two_pos
    push_cast at this
    have half : ((2 * q + 2 : ℤ) / 4) = ((2 * q + 2) / 4 : ℕ) := by omega
    simp only [decompressBit, decompress, ite_true, this, half, Int.cast_natCast]
    simp

/-- The numbers within `r` of a decompressed value are compressed to this value. -/
private theorem compress_near [NeZero q] {r y : ℕ} {z : ℤ} (fine : (2 * r + 1) * 2 ^ d < q) (hy : y < 2 ^ d)
    (hz : |z| ≤ r) : KEM.compress d (decompress q d y + (z : ZMod q)) = y := by
  have pos : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  let c := (2 * q * y + 2 ^ d) / 2 ^ (d + 1)
  have le : 2 ^ (d + 1) * c ≤ 2 * q * y + 2 ^ d := Nat.mul_div_le ..
  have lt : 2 * q * y + 2 ^ d < 2 ^ (d + 1) * (c + 1) := Nat.lt_mul_div_succ _ (by positivity)
  have cast : decompress q d y + (z : ZMod q) = ((c + z : ℤ) : ZMod q) := by
    rw [Int.cast_add, Int.cast_natCast, decompress]
  clear_value c
  have := round_div (2 ^ d * (c + z)) (NeZero.pos q)
  push_cast at this
  rw [cast, ← Int.natCast_inj, ← compress_eq, compress, Int.cast_add, Int.cast_natCast, this]
  zify at le lt fine hy
  rw [pow_succ] at le lt
  obtain ⟨low, high⟩ := abs_le.1 hz
  have power : (0 : ℤ) < 2 ^ d := by positivity
  generalize (2 : ℤ) ^ d = p at *
  have value : (2 * (p * (c + z)) + q) / (2 * q) = y := by
    refine le_antisymm (Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul (by omega) ?_))
      (Int.le_ediv_of_mul_le (by omega) ?_)
    · nlinarith
    · nlinarith
  rw [value, Int.emod_eq_of_lt (by positivity) hy]

/-- Each of the `2^d` values is met with each of the errors in `[-r, r]`. -/
private theorem sum_sq_le [NeZero q] {r R : ℕ} (fine : (2 * r + 1) * 2 ^ d < q)
    (bound : ∀ x : ZMod q, |roundErr d x| ≤ R) :
    ∑ x ∈ Finset.range q, roundErr d (x : ZMod q) ^ 2 + 2 ^ d * ∑ z ∈ Finset.Icc (-r : ℤ) r, ((R : ℤ) ^ 2 - z ^ 2) ≤
      R ^ 2 * q := by
  let near (p : ℕ × ℤ) : ZMod q := decompress q d p.1 + p.2
  let pairs := Finset.range (2 ^ d) ×ˢ Finset.Icc (-r : ℤ) r
  have value (p) (hp : p ∈ pairs) : KEM.compress d (near p) = p.1 :=
    compress_near fine (Finset.mem_range.1 (Finset.mem_product.1 hp).1)
      (abs_le.2 (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2))
  have error (p) (hp : p ∈ pairs) : roundErr d (near p) = p.2 := by
    have range := Finset.mem_Icc.1 (Finset.mem_product.1 hp).2
    have small : 2 * r + 1 < q := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt fine
    rw [roundErr, value p hp, add_sub_cancel_left, ZMod.valMinAbs_spec]
    exact ⟨rfl, by omega, by omega⟩
  have injective : Set.InjOn near pairs := fun p hp p' hp' same =>
    Prod.ext (by rw [← value p hp, same, value p' hp']) (by rw [← error p hp, same, error p' hp'])
  have all : ∑ x ∈ Finset.range q, roundErr d (x : ZMod q) ^ 2 = ∑ x : ZMod q, roundErr d x ^ 2 :=
    Finset.sum_nbij' (fun y => y) (fun y => y.val) (by simp) (by simp [ZMod.val_lt])
      (fun y hy => ZMod.val_cast_of_lt (by simpa using hy)) (by simp) fun _ _ => rfl
  have gain : 2 ^ d * ∑ z ∈ Finset.Icc (-r : ℤ) r, ((R : ℤ) ^ 2 - z ^ 2) ≤ ∑ x : ZMod q, (R ^ 2 - roundErr d x ^ 2) :=
    calc _ = ∑ p ∈ pairs, ((R : ℤ) ^ 2 - p.2 ^ 2) := by
          rw [Finset.sum_product]
          dsimp only
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_two]
      _ = ∑ p ∈ pairs, (R ^ 2 - roundErr d (near p) ^ 2) := Finset.sum_congr rfl fun p hp => by rw [error p hp]
      _ = ∑ x ∈ pairs.image near, (R ^ 2 - roundErr d x ^ 2) :=
          (Finset.sum_image (f := fun x => (R : ℤ) ^ 2 - roundErr d x ^ 2) injective).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
          sub_nonneg.2 (sq_le_sq' (abs_le.1 (bound x)).1 (abs_le.1 (bound x)).2)
  rw [Finset.sum_sub_distrib (s := Finset.univ), Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at gain
  linarith

private theorem abs_roundErr_le_of_lt [NeZero q] {R : ℕ} (fine : q < (2 * R + 1) * 2 ^ d) (x : ZMod q) :
    |roundErr d x| ≤ R := by
  have bound := abs_roundErr_le (d := d) x
  zify at fine
  rw [pow_succ] at bound
  by_contra! large
  have power : (0 : ℤ) < 2 ^ d := by positivity
  nlinarith

/-- With two bits or more the error is at most about `q / 8`. -/
theorem eight_mul_abs_roundErr_le [NeZero q] (hd : 2 ≤ d) (x : ZMod q) : 8 * |roundErr d x| ≤ q + 4 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hd
  have bound := abs_roundErr_le (d := 2 + i) x
  have power : (1 : ℤ) ≤ 2 ^ i := one_le_pow₀ one_le_two
  rw [pow_succ, pow_add] at bound
  refine le_of_mul_le_mul_left (a := 2 ^ i) ?_ (by positivity)
  nlinarith [Int.natCast_nonneg q]

/-- Errors of at most one: all but the `2^d` decompressed values may be off. -/
private theorem sum_sq_le_of_one (prime : q.Prime) (odd : q ≠ 2) (fine : q < 3 * 2 ^ d) {M : ℚ} (nonneg : 0 ≤ M)
    (rest : (q : ℚ) - 2 ^ d ≤ M * q) : ∑ x ∈ Finset.range q, roundErr d (x : ZMod q) ^ 2 ≤ M * q := by
  have := NeZero.mk prime.ne_zero
  obtain lossy | rfl | lossless := lt_trichotomy (2 ^ d) q
  · have sum := sum_sq_le (r := 0) (R := 1) (by simpa using lossy) (abs_roundErr_le_of_lt fine)
    refine le_trans ?_ rest
    norm_num at sum
    exact_mod_cast le_sub_iff_add_le.2 sum
  · exact (odd (by rw [prime.eq_one_of_pow, pow_one])).elim
  · have zero (x : ZMod q) : roundErr d x = 0 := by
      simpa using abs_roundErr_le_of_lt (R := 0) (by simpa using lossless) x
    simp only [zero]
    simpa using mul_nonneg nonneg q.cast_nonneg

variable {k η a : ℕ} (ha : 8 ≤ a) (prime : q.Prime) (ratio : 13 * 2 ^ a ≤ q)
include ha prime ratio

/-- At least the ratio `2^11 / 3329`: the second moment is at most `1 - 2^d / q`. -/
theorem member_eleven (fine : 2 ^ 11 * q ≤ 3329 * 2 ^ d) :
    (kemCipher k η 1 (1281 / 3329)).Member a fun y : ZMod q => -roundErr d y := by
  have := NeZero.mk prime.ne_zero
  have positive : 0 < 2 ^ a := by positivity
  have three : q < 3 * 2 ^ d := by omega
  refine member_kemCipher k η ha prime ratio (abs_roundErr_le_of_lt three)
    (sum_sq_le_of_one prime (by omega) three (by norm_num) ?_)
  qify at fine
  linarith [q.cast_nonneg (α := ℚ)]

/-- At least the ratio `2^10 / 3329`: the second moment is at most `4 - 10 · 2^d / q`, or `2 / 3`. -/
theorem member_ten (fine : 2 ^ 10 * q ≤ 3329 * 2 ^ d) :
    (kemCipher k η 2 (3076 / 3329)).Member a fun y : ZMod q => -roundErr d y := by
  have := NeZero.mk prime.ne_zero
  have positive : 0 < 2 ^ a := by positivity
  have bound := abs_roundErr_le_of_lt (q := q) (d := d) (R := 2) (by omega)
  refine member_kemCipher k η ha prime ratio bound ?_
  obtain coarse | rfl | three := lt_trichotomy (3 * 2 ^ d) q
  · have sum := sum_sq_le (r := 1) coarse bound
    have gain : ∑ z ∈ Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ), (((2 : ℕ) : ℤ) ^ 2 - z ^ 2) = 10 := by decide
    rw [gain] at sum
    qify at fine sum
    push_cast
    linarith [q.cast_nonneg (α := ℚ)]
  · obtain three | three := prime.eq_one_or_self_of_dvd 3 (dvd_mul_right ..) <;> omega
  · refine sum_sq_le_of_one prime (by omega) three (by norm_num) ?_
    qify at three
    linarith [q.cast_nonneg (α := ℚ)]

end QL.Minimal.MLKEMLike

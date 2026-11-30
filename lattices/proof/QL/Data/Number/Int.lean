/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Number.Binary
public import QL.Tree.Size.Int
import QL.Num.Nat.Size
import QL.Num.Int

/-! # Polynomial time: integers -/

public section

namespace QL

variable {Γ : Ctx} {a b c : Γ.ι → ℤ} {m n : Γ.ι → ℕ}

/-! ## Sizes -/

theorem Small.natAbs_le (h : Poly Γ n) : Small Γ (fun _ => ℤ) fun i z => z.natAbs ≤ n i :=
  .of_le (m := fun i => 2 * leafCount (n i) + 2) (by poly) fun _ z le =>
    (leafCount_int_le z).trans (Nat.add_le_add_right (leafCount_nat_mono le) 2)

theorem Small.int_abs_le (h : Poly Γ a) : Small Γ (fun _ => ℤ) fun i z => |z| ≤ a i :=
  .of_le (m := fun i => 2 * leafCount (a i)) (by poly) fun _ _ le => leafCount_int_mono (le.trans (le_abs_self _))

theorem Small.int_abs_le_two_pow (h : PBd Γ n) : Small Γ (fun _ => ℤ) fun i z => |z| ≤ 2 ^ n i :=
  .of_le (m := fun i => 2 * n i + 5) (by poly) fun _ _ => leafCount_int_le_of_le

namespace Poly

/-! ## Sharp sizes -/

/-- The result has at most one digit more than the longer argument. -/
private theorem resize_digits (ha : Poly Γ a) (hb : Poly Γ b)
    (e : ∀ i, (c i).natAbs.size ≤ max (a i).natAbs.size (b i).natAbs.size + 1) (h : Poly Γ c) : Poly Γ c := by
  refine resize₂ 1 ha hb (fun i => ?_) h
  have digits_le := e i
  have result_le := leafCount_int_le_size (c i)
  have le_left := size_natAbs_add_two_le (a i)
  have le_right := size_natAbs_add_two_le (b i)
  omega

/-- The result is not larger than the first argument. -/
private theorem resize_natAbs (ha : Poly Γ a) (hb : Poly Γ b) (e : ∀ i, (c i).natAbs ≤ (a i).natAbs) (h : Poly Γ c) :
    Poly Γ c :=
  resize_digits ha hb (fun i => (Nat.size_le_size (e i)).trans ((le_max_left ..).trans (Nat.le_succ _))) h

/-! ## Sign and absolute value -/

attribute [local poly high] nat_eq_zero

@[local poly high] theorem int_lt_zero (ha : Poly Γ a) : Poly Γ fun i => a i < 0 :=
  (fst (p := fun i => (Decidable.decide (a i < 0), (a i).natAbs)) ha).eq_true.congr_iff fun _ => decide_eq_true_iff

@[poly] theorem int_natAbs (ha : Poly Γ a) : Poly Γ fun i => (a i).natAbs :=
  snd (p := fun i => (Decidable.decide (a i < 0), (a i).natAbs)) ha

/-- The integer with this sign and this absolute value. -/
private theorem int_mk {R : Γ.ι → Prop} (hR : Poly Γ R) (hn : Poly Γ n)
    (h : ∀ i, (R i ↔ a i < 0) ∧ n i = (a i).natAbs) : Poly Γ a :=
  (hR.congr_iff fun i => (h i).1).decide.mk (hn.congr fun i => (h i).2)

@[poly] theorem int_natCast (hn : Poly Γ n) : Poly Γ fun i => (n i : ℤ) := int_mk (const False) hn fun _ => by simp

@[poly] theorem int_toNat (ha : Poly Γ a) : Poly Γ fun i => (a i).toNat :=
  (ite' ha.int_lt_zero (const 0) ha.int_natAbs).congr fun _ => by split <;> omega

@[poly] theorem int_neg (ha : Poly Γ a) : Poly Γ fun i => -a i :=
  resize_natAbs ha ha (by simp) <|
    int_mk (ha.int_lt_zero.not.and' ha.int_natAbs.nat_eq_zero.not) ha.int_natAbs fun _ => by omega

@[local poly high] private theorem zero_lt (ha : Poly Γ a) : Poly Γ fun i => 0 < a i :=
  ha.int_neg.int_lt_zero.congr_iff fun _ => neg_lt_zero

@[poly] theorem int_abs (ha : Poly Γ a) : Poly Γ fun i => |a i| :=
  ha.int_natAbs.int_natCast.congr fun _ => Int.natCast_natAbs _

@[poly] theorem int_sign (ha : Poly Γ a) : Poly Γ fun i => (a i).sign := by
  refine (by poly : Poly Γ fun i => if a i < 0 then -1 else if 0 < a i then 1 else (0 : ℤ)).congr fun i => ?_
  obtain h | h | h := lt_trichotomy (a i) 0 <;> simp [h, h.le, Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg]

/-! ## Arithmetic and order -/

private theorem natCast_sub (hm : Poly Γ m) (hn : Poly Γ n) : Poly Γ fun i => (m i - n i : ℤ) :=
  int_mk (hm.nat_lt hn) ((hm.nat_sub hn).nat_add (hn.nat_sub hm)) fun _ => by omega

@[poly] theorem int_add (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i + b i := by
  refine resize_digits ha hb (fun _ => (Nat.size_le_size (Int.natAbs_add_le ..)).trans (Nat.size_add_le ..)) ?_
  have positive_parts := ha.int_toNat.nat_add hb.int_toNat
  have negative_parts := ha.int_neg.int_toNat.nat_add hb.int_neg.int_toNat
  exact (natCast_sub positive_parts negative_parts).congr fun _ => by omega

@[poly] theorem int_sub (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i - b i :=
  resize_digits ha hb (fun _ => (Nat.size_le_size (Int.natAbs_sub_le ..)).trans (Nat.size_add_le ..))
    (ha.int_add hb.int_neg)

@[poly] theorem int_mul (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i * b i := by
  refine resize₂ 2 ha hb (fun _ => leafCount_int_mul_le.trans_lt (by omega)) ?_
  have opposite_signs := (ha.zero_lt.and' hb.int_lt_zero).or (ha.int_lt_zero.and' hb.zero_lt)
  exact int_mk opposite_signs (ha.int_natAbs.nat_mul hb.int_natAbs) fun _ =>
    ⟨mul_neg_iff.symm, (Int.natAbs_mul ..).symm⟩

private theorem pow_neg_iff (z : ℤ) (k : ℕ) : Odd k ∧ z < 0 ↔ z ^ k < 0 := by
  obtain h | h := k.even_or_odd
  · simp [h.pow_nonneg, Nat.not_odd_iff_even.2 h]
  · simp [h.pow_neg_iff, h]

@[poly] theorem int_pow (ha : Poly Γ a) (hn : PolyU Γ n) : Poly Γ fun i => a i ^ n i :=
  int_mk ((nat_odd (PolyU.toPoly hn)).and' ha.int_lt_zero) (ha.int_natAbs.nat_pow hn)
    fun _ => ⟨pow_neg_iff .., (Int.natAbs_pow ..).symm⟩

@[poly] theorem int_lt (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i < b i :=
  (ha.int_sub hb).int_lt_zero.prop_small.congr_iff fun _ => sub_neg

@[poly] theorem int_le (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i ≤ b i :=
  (hb.int_lt ha).not.congr_iff fun _ => not_lt

@[poly] theorem int_max (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => max (a i) (b i) :=
  (ha.int_le hb).max_of_le_test ha hb

@[poly] theorem int_sqrt (ha : Poly Γ a) : Poly Γ fun i => Int.sqrt (a i) := ha.int_toNat.nat_sqrt.int_natCast

@[poly] theorem un_natAbs (ha : Poly Γ a) (h : PBd Γ fun i => (a i).natAbs) : PolyU Γ fun i => (a i).natAbs :=
  .of_bd ha.int_natAbs h

@[poly] theorem un_toNat (ha : Poly Γ a) (h : PBd Γ fun i => (a i).toNat) : PolyU Γ fun i => (a i).toNat :=
  .of_bd ha.int_toNat h

/-! ## Division -/

@[poly] theorem int_dvd (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i ∣ b i :=
  (ha.int_natAbs.nat_dvd hb.int_natAbs).congr_iff fun _ => Int.natAbs_dvd_natAbs

@[poly] theorem int_isUnit (ha : Poly Γ a) : Poly Γ fun i => IsUnit (a i) :=
  (ha.int_natAbs.eq (const 1)).congr_iff fun _ => Int.isUnit_iff_natAbs_eq.symm

@[poly] theorem int_tdiv (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => (a i).tdiv (b i) := by
  refine resize_natAbs ha hb (fun _ => Int.natAbs_tdiv_le_natAbs ..) ?_
  have sign := ha.int_sign.int_mul hb.int_sign
  have abs := ha.int_natAbs.nat_div hb.int_natAbs
  exact (sign.int_mul abs.int_natCast).congr fun _ => (Int.tdiv_eq_sign_mul ..).symm

@[poly] theorem int_div (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i / b i := by
  refine resize_natAbs ha hb (fun _ => Int.natAbs_ediv_le_natAbs ..) ?_
  have no_correction := (ha.int_lt_zero.not.congr_iff fun _ => not_lt).or (hb.int_dvd ha)
  exact ((ha.int_tdiv hb).int_sub (ite' no_correction (const 0) hb.int_sign)).congr fun _ => Int.ediv_eq_tdiv.symm

@[poly] theorem int_mod (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i % b i := by
  refine resize_digits ha hb (fun i => ?_) <|
    (ha.int_sub (hb.int_mul (ha.int_div hb))).congr fun _ => (Int.emod_def ..).symm
  obtain le | le := le_max_iff.1 (Int.natAbs_emod_le_max (a i) (b i)) <;> have := Nat.size_le_size le <;> omega

@[poly] theorem int_bmod (ha : Poly Γ a) (hn : Poly Γ n) : Poly Γ fun i => (a i).bmod (n i) :=
  congr (by poly) fun _ => (Int.bmod_def ..).symm

end Poly

end QL

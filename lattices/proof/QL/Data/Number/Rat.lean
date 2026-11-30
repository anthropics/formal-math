/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Number.Gcd
public import QL.Tree.Size.Rat
public import Mathlib.Data.Int.Log
import QL.Num.Round.Floor

/-! # Polynomial time: rational numbers -/

public section

namespace QL

variable {Γ : Ctx} {a b : Γ.ι → ℚ} {z : Γ.ι → ℤ} {n : Γ.ι → ℕ}

theorem Small.rat {m : Γ.ι → ℕ} (hm : PBd Γ m) (hn : PBd Γ n) :
    Small Γ (fun _ => ℚ) fun i q => q.den ≤ 2 ^ m i ∧ |q| ≤ 2 ^ n i :=
  .of_le (m := fun i => 4 * m i + 2 * n i + 8) (by poly) fun _ _ h => leafCount_rat_le_of_le h.1 h.2

namespace Poly

/-! ## Numerator and denominator -/

@[poly] theorem rat_num (ha : Poly Γ a) : Poly Γ fun i => (a i).num := fst (p := fun i => ((a i).num, (a i).den)) ha

@[poly] theorem rat_den (ha : Poly Γ a) : Poly Γ fun i => (a i).den := snd (p := fun i => ((a i).num, (a i).den)) ha

private theorem rat_mk (hz : Poly Γ fun i => (a i).num) (hn : Poly Γ fun i => (a i).den) : Poly Γ a := hz.mk hn

@[poly] theorem rat_mkRat (hz : Poly Γ z) (hn : Poly Γ n) : Poly Γ fun i => mkRat (z i) (n i) := by
  refine resize₂ 2 hz hn (fun i => ?size) ?_
  case size =>
    have result_le := leafCount_mkRat_le (z i) (n i)
    have le_num := size_natAbs_add_two_le (z i)
    have le_den := size_lt_leafCount (n i)
    omega
  have gcd := hn.nat_gcd hz.int_natAbs
  have num := ite' hn.nat_eq_zero (const 0) (hz.int_div gcd.int_natCast)
  have den := ite' hn.nat_eq_zero (const 1) (hn.nat_div gcd)
  exact rat_mk (num.congr fun _ => (Rat.num_mkRat ..).symm) (den.congr fun _ => (Rat.den_mkRat ..).symm)

@[poly] theorem rat_intCast (hz : Poly Γ z) : Poly Γ fun i => (z i : ℚ) := rat_mk hz (const 1)

@[poly] theorem rat_natCast (hn : Poly Γ n) : Poly Γ fun i => (n i : ℚ) := hn.int_natCast.rat_intCast

@[poly] theorem rat_isInt (ha : Poly Γ a) : Poly Γ fun i => ∃ y : ℤ, a i = y :=
  (ha.rat_den.eq (const 1)).congr_iff fun _ => ⟨fun h => ⟨_, ((Rat.den_eq_one_iff _).1 h).symm⟩, fun ⟨_, h⟩ => h ▸ rfl⟩

private theorem num_mul_den (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => (a i).num * (b i).den :=
  ha.rat_num.int_mul hb.rat_den.int_natCast

/-! ## Field operations -/

@[poly] theorem rat_add (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i + b i :=
  resize₂ 3 ha hb (fun _ => leafCount_rat_add_lt ..) <| by
    have num := (num_mul_den ha hb).int_add (num_mul_den hb ha)
    exact (num.rat_mkRat (ha.rat_den.nat_mul hb.rat_den)).congr fun _ => (Rat.add_def' ..).symm

@[poly] theorem rat_neg (ha : Poly Γ a) : Poly Γ fun i => -a i :=
  resize₁ 1 ha (fun _ => (leafCount_rat_neg_le _).trans_lt (by omega)) (rat_mk ha.rat_num.int_neg ha.rat_den)

@[poly] theorem rat_sub (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i - b i :=
  (ha.rat_add hb.rat_neg).congr fun _ => (sub_eq_add_neg ..).symm

@[poly] theorem rat_mul (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i * b i :=
  resize₂ 2 ha hb (fun _ => leafCount_rat_mul_lt ..) <|
    ((ha.rat_num.int_mul hb.rat_num).rat_mkRat (ha.rat_den.nat_mul hb.rat_den)).congr fun _ => (Rat.mul_def' ..).symm

@[poly] theorem rat_inv (ha : Poly Γ a) : Poly Γ fun i => (a i)⁻¹ := by
  refine resize₁ 2 ha (fun _ => leafCount_rat_inv_lt _) ?_
  have num := ha.rat_num.int_sign.int_mul ha.rat_den.int_natCast
  have den := ite' ha.rat_num.int_natAbs.nat_eq_zero (const 1) ha.rat_num.int_natAbs
  exact rat_mk (num.congr fun _ => (Rat.num_inv _).symm) (den.congr fun _ => by simp [Rat.den_inv])

@[poly] theorem rat_div (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i / b i :=
  (ha.rat_mul hb.rat_inv).congr fun _ => (div_eq_mul_inv ..).symm

@[poly] theorem rat_pow (ha : Poly Γ a) (hn : PolyU Γ n) : Poly Γ fun i => a i ^ n i :=
  rat_mk (ha.rat_num.int_pow hn) (ha.rat_den.nat_pow hn)

@[poly] theorem rat_zpow (ha : Poly Γ a) (hz : Poly Γ z) (h : PBd Γ fun i => (z i).natAbs) :
    Poly Γ fun i => a i ^ z i :=
  have power := ha.rat_pow (hz.un_natAbs h)
  (ite' (hz.int_lt (const 0)) power.rat_inv power).congr fun i => by cases z i <;> simp

/-! ## Order and rounding -/

@[poly] theorem rat_lt (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i < b i :=
  prop_small <|
    ((num_mul_den ha hb).int_lt (num_mul_den hb ha)).congr_iff fun _ => (Rat.lt_iff ..).symm

@[poly] theorem rat_le (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i ≤ b i :=
  (hb.rat_lt ha).not.congr_iff fun _ => not_lt

@[poly] theorem rat_min (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => min (a i) (b i) :=
  (ha.rat_le hb).min_of_le_test ha hb

@[poly] theorem rat_max (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => max (a i) (b i) :=
  (ha.rat_le hb).max_of_le_test ha hb

/-- The largest member of a list, or zero. -/
theorem rat_foldr_max {l : Γ.ι → List ℚ} (hl : Poly Γ l) : Poly Γ fun i => (l i).foldr max 0 :=
  .foldr_grow hl (const 0) (var.fst.rat_max var.snd) fun _ x y => by
    rcases max_choice y x with e | e <;> rw [e] <;> omega

@[poly] theorem rat_abs (ha : Poly Γ a) : Poly Γ fun i => |a i| := ha.rat_max ha.rat_neg

@[poly] theorem rat_floor (ha : Poly Γ a) : Poly Γ fun i => ⌊a i⌋ :=
  (ha.rat_num.int_div ha.rat_den.int_natCast).congr fun _ => Rat.floor_def'.symm

@[poly] theorem rat_ceil (ha : Poly Γ a) : Poly Γ fun i => ⌈a i⌉ :=
  ha.rat_neg.rat_floor.int_neg.congr fun _ => by rw [Int.floor_neg, neg_neg]

@[poly] theorem rat_round (ha : Poly Γ a) : Poly Γ fun i => round (a i) :=
  resize₁ 2 ha (fun _ => leafCount_round_lt _) <|
    (ha.rat_add (const (1 / 2))).rat_floor.congr fun _ => (round_eq _).symm

@[poly] theorem rat_fract (ha : Poly Γ a) : Poly Γ fun i => Int.fract (a i) :=
  ha.rat_sub ha.rat_floor.rat_intCast

@[poly] theorem rat_natFloor (ha : Poly Γ a) : Poly Γ fun i => ⌊a i⌋₊ :=
  ha.rat_floor.int_toNat.congr fun _ => Int.floor_toNat _

@[poly] theorem rat_natCeil (ha : Poly Γ a) : Poly Γ fun i => ⌈a i⌉₊ :=
  ha.rat_ceil.int_toNat.congr fun _ => Int.ceil_toNat _

/-! ## Logarithms -/

@[poly] theorem rat_log (hn : Poly Γ n) (ha : Poly Γ a) : Poly Γ fun i => Int.log (n i) (a i) :=
  ite' ((const 1).rat_le ha) (hn.nat_log ha.rat_natFloor).int_natCast
    (hn.nat_clog ha.rat_inv.rat_natCeil).int_natCast.int_neg

@[poly] theorem rat_clog (hn : Poly Γ n) (ha : Poly Γ a) : Poly Γ fun i => Int.clog (n i) (a i) :=
  ite' ((const 1).rat_le ha) (hn.nat_clog ha.rat_natCeil).int_natCast
    (hn.nat_log ha.rat_inv.rat_natFloor).int_natCast.int_neg

end Poly

attribute [local poly] PBd.size

@[poly] theorem PBd.rat_log (ha : Poly Γ a) : PBd Γ fun i => (Int.log (n i) (a i)).natAbs := by
  refine (by poly : PBd Γ fun i => ⌊a i⌋₊.size + ⌈(a i)⁻¹⌉₊.size).of_le fun i => ?_
  have large := Nat.log_le_size (n i) ⌊a i⌋₊
  have small := Nat.clog_le_size (n i) ⌈(a i)⁻¹⌉₊
  unfold Int.log
  split <;> omega

@[poly] theorem PBd.rat_clog (ha : Poly Γ a) : PBd Γ fun i => (Int.clog (n i) (a i)).natAbs := by
  refine (by poly : PBd Γ fun i => ⌊(a i)⁻¹⌋₊.size + ⌈a i⌉₊.size).of_le fun i => ?_
  have small := Nat.log_le_size (n i) ⌊(a i)⁻¹⌋₊
  have large := Nat.clog_le_size (n i) ⌈a i⌉₊
  unfold Int.clog
  split <;> omega

end QL

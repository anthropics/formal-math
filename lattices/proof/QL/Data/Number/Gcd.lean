/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Number.Int
public import QL.Num.Nat.Gcd

/-! # Polynomial time: greatest common divisors

Euclid's algorithm gives the coefficients, the binary algorithm the divisor alone. -/

public section

namespace QL

namespace Poly

variable {Γ : Ctx} {a b : Γ.ι → ℤ} {m n : Γ.ι → ℕ}

attribute [local poly high] nat_eq_zero
attribute [local poly] PBd.size

@[poly] theorem nat_xgcd (hm : Poly Γ m) (hn : Poly Γ n) : Poly Γ fun i => (m i).xgcd (n i) := by
  have short := Small.nat_le (hm.nat_max hn)
  have coefficient := Small.natAbs_le ((hm.nat_max hn).nat_max (const 1))
  have digits : PBd Γ fun i => (m i).size + (n i).size + 1 := by poly
  refine recDown (x := fun i => (m i, n i)) (F := fun _ p => p.1.xgcd p.2) (T := fun _ p => p.1 = 0)
    (h := fun _ p => (p.2 % p.1, p.1))
    (base := fun _ _ => (0, 1)) (step := fun _ p z => (z.2 - (p.2 / p.1 : ℕ) * z.1, z.1))
    (I := fun i p => p.1 ≤ max (m i) (n i) ∧ p.2 ≤ max (m i) (n i))
    (μ := fun _ p => p.1.size + p.2.size + if p.2 < p.1 then 1 else 0) (hm.mk hn) (digits.of_le fun _ => ?depth)
    (fun _ => ⟨le_max_left .., le_max_right ..⟩) ?stop ?go (short.prod short)
    ((coefficient.prod coefficient).mono ?small) ?test ?next ?base ?round
  case test | next | base | round => poly
  case depth => split <;> simp
  case stop =>
    intro _ p _ zero
    simp [zero, Nat.xgcd]
  case go =>
    rintro i ⟨x, y⟩ le ne
    exact ⟨Nat.xgcd_eq ne y, ⟨(Nat.mod_le ..).trans le.2, le.1⟩, Nat.euclid_measure_lt ne y⟩
  case small =>
    rintro i _ ⟨⟨x, y⟩, le, rfl⟩
    have bounds := Nat.natAbs_gcdA_gcdB x y
    simp only [Nat.gcdA, Nat.gcdB] at *
    omega

@[poly] theorem nat_gcdA (hm : Poly Γ m) (hn : Poly Γ n) : Poly Γ fun i => (m i).gcdA (n i) := (hm.nat_xgcd hn).fst

@[poly] theorem nat_gcdB (hm : Poly Γ m) (hn : Poly Γ n) : Poly Γ fun i => (m i).gcdB (n i) := (hm.nat_xgcd hn).snd

/-- A step of the binary algorithm: even numbers are halved, else the difference is. -/
private def steinStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if Even p.1 then (p.1.div2, if Even p.2 then p.2.div2 else p.2)
  else if Even p.2 then (p.1, p.2.div2)
  else if p.1 ≤ p.2 then (p.1, (p.2 - p.1).div2)
  else ((p.1 - p.2).div2, p.2)

private theorem gcd_steinStep (x y : ℕ) : x.gcd y = if Even x ∧ Even y
    then Nat.bit false ((steinStep (x, y)).1.gcd (steinStep (x, y)).2)
    else (steinStep (x, y)).1.gcd (steinStep (x, y)).2 := by
  have half_odd {a b : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 1) : (a / 2).gcd b = a.gcd b := by
    rw [← (Nat.coprime_two_left.2 (Nat.odd_iff.2 hb)).gcd_mul_left_cancel (a / 2), Nat.mul_div_cancel' (by omega)]
  simp only [steinStep, Nat.even_iff, Nat.div2_val, Nat.bit_false_apply]
  split_ifs <;> dsimp only <;> try omega
  · rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' (by omega), Nat.mul_div_cancel' (by omega)]
  · exact (half_odd (by omega) (by omega)).symm
  · rw [x.gcd_comm, x.gcd_comm, half_odd (by omega) (by omega)]
  · rw [x.gcd_comm (_ / _), half_odd (by omega) (by omega), Nat.gcd_sub_self_left (by omega), Nat.gcd_comm]
  · rw [half_odd (by omega) (by omega), Nat.gcd_sub_self_left (by omega)]

private theorem steinStep_le (x y : ℕ) : (steinStep (x, y)).1 ≤ x ∧ (steinStep (x, y)).2 ≤ y := by
  simp only [steinStep, Nat.div2_val]
  split_ifs <;> dsimp only <;> omega

private theorem size_steinStep_lt {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (steinStep (x, y)).1.size + (steinStep (x, y)).2.size < x.size + y.size := by
  have half_lt {a b : ℕ} (h : a ≤ b) (hb : b ≠ 0) : (a / 2).size < b.size :=
    (Nat.size_le_size (Nat.div_le_div_right h)).trans_lt (Nat.size_div_two hb).le
  have left := half_lt le_rfl hx
  have right := half_lt le_rfl hy
  have left_sub := half_lt (x.sub_le y) hx
  have right_sub := half_lt (y.sub_le x) hy
  simp only [steinStep, Nat.div2_val]
  split_ifs <;> dsimp only <;> omega

private theorem leafCount_gcd_lt (x y : ℕ) :
    QL.leafCount (x.gcd y) < 2 ^ 1 * (max (QL.leafCount x) (QL.leafCount y) + 1) := by
  obtain le | le := le_max_iff.1 (x.gcd_le_max y) <;> have := leafCount_nat_mono le <;> omega

/-- The binary algorithm. -/
@[poly] theorem nat_gcd (hm : Poly Γ m) (hn : Poly Γ n) : Poly Γ fun i => (m i).gcd (n i) := by
  refine resize₂ 1 hm hn (fun _ => leafCount_gcd_lt ..) ?_
  refine recDown (F := fun _ (p : ℕ × ℕ) => p.1.gcd p.2) (T := fun _ p => p.1 = 0 ∨ p.2 = 0)
    (h := fun _ => steinStep) (base := fun _ p => p.1 + p.2)
    (step := fun _ p z => if Even p.1 ∧ Even p.2 then Nat.bit false z else z) (I := fun i p => p.1 ≤ m i ∧ p.2 ≤ n i)
    (μ := fun _ p => p.1.size + p.2.size) (hm.mk hn) ?depth (fun _ => ⟨le_rfl, le_rfl⟩) ?stop ?go
    ((Small.nat_le hm).prod (.nat_le hn)) ((Small.nat_le (hm.nat_max hn)).mono ?small) ?test ?next ?base ?round
  case depth | test | next | base | round => poly [steinStep]
  case stop => rintro _ ⟨_, _⟩ _ (rfl | rfl) <;> simp
  case go =>
    rintro i ⟨x, y⟩ ⟨hx, hy⟩ ne
    obtain ⟨x_ne, y_ne⟩ := not_or.1 ne
    obtain ⟨x_le, y_le⟩ := steinStep_le x y
    exact ⟨gcd_steinStep x y, ⟨x_le.trans hx, y_le.trans hy⟩, size_steinStep_lt x_ne y_ne⟩
  case small =>
    rintro _ _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact (x.gcd_le_max y).trans (max_le_max hx hy)

@[poly] theorem nat_lcm (hm : Poly Γ m) (hn : Poly Γ n) : Poly Γ fun i => (m i).lcm (n i) :=
  (hm.nat_mul hn).nat_div (hm.nat_gcd hn)

@[poly] theorem nat_coprime (hm : Poly Γ m) (hn : Poly Γ n) : Poly Γ fun i => (m i).Coprime (n i) :=
  (hm.nat_gcd hn).eq (const 1)

@[poly] theorem int_gcd (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => Int.gcd (a i) (b i) :=
  ha.int_natAbs.nat_gcd hb.int_natAbs

@[poly] theorem int_gcdA (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => Int.gcdA (a i) (b i) := by
  have unsigned := ha.int_natAbs.nat_gcdA hb.int_natAbs
  refine (ite' ha.int_lt_zero unsigned.int_neg unsigned).congr fun i => ?_
  cases a i <;> simp [Int.gcdA]

@[poly] theorem int_gcdB (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => Int.gcdB (a i) (b i) := by
  have unsigned := ha.int_natAbs.nat_gcdB hb.int_natAbs
  refine (ite' hb.int_lt_zero unsigned.int_neg unsigned).congr fun i => ?_
  cases b i <;> simp [Int.gcdB]

@[poly] theorem nat_list_gcd {l : Γ.ι → List ℕ} (hl : Poly Γ l) : Poly Γ fun i => (l i).foldr Nat.gcd 0 := by
  refine nat_foldr 0 hl (by poly) fun x y => ?_
  obtain le | le := le_max_iff.1 (x.gcd_le_max y) <;> have := Nat.size_le_size le <;> omega

@[poly] theorem nat_list_lcm {l : Γ.ι → List ℕ} (hl : Poly Γ l) : Poly Γ fun i => (l i).foldr Nat.lcm 1 :=
  nat_foldr 1 hl (by poly) fun x y =>
    (Nat.size_le_size (Nat.div_le_self ..)).trans ((Nat.size_mul_le x y).trans (Nat.le_succ _))

end Poly

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Reduce
import QL.Comb.Sequence
public import QL.LinAlg.Gram.Definite

/-! # The nearest plane algorithm [Bab86], on Gram matrices -/

public section

namespace QL

open Finset Matrix

variable {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
  {G : Matrix (Fin n) (Fin n) K} {t : Fin n → K} {z : Fin n → ℤ}

/-- The Gram-Schmidt coordinates of `t - v(t)` lie in `(-1/2, 1/2]`. -/
theorem nearestPlane_mem : ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) K) (t : Fin n → K) (i : Fin n),
    (fun j => t j - nearestPlane G t j) i - gsCenter G (fun j => t j - nearestPlane G t j) i ∈
      Set.Ioc (-(1 / 2) : K) (1 / 2)
  | 0, _, _, i => i.elim0
  | n + 1, G, t, i => by
    induction i using Fin.cases with
    | zero =>
      simp only [gsCenter_zero, nearestPlane, Fin.cons_zero, Fin.cons_succ, sub_neg_eq_add, gsMu_succ_zero]
      set x := ∑ j, G j.succ 0 / G 0 0 * (t j.succ - nearestPlane (schur G) (Fin.tail t) j)
      constructor <;> linarith [Int.le_ceil (t 0 + x - 1 / 2), Int.ceil_lt_add_one (t 0 + x - 1 / 2)]
    | succ i =>
      rw [gsCenter_succ]
      exact nearestPlane_mem (schur G) (Fin.tail t) i

/-- The reflected algorithm puts them into `[-1/2, 1/2)`. -/
theorem nearestPlane_neg_mem (G : Matrix (Fin n) (Fin n) K) (t : Fin n → K) (i) :
    t i - (-nearestPlane G (-t) i : ℤ) -
      gsCenter G (fun j => t j - (-nearestPlane G (-t) j : ℤ)) i ∈ Set.Ico (-(1 / 2) : K) (1 / 2) := by
  obtain ⟨lower, upper⟩ := nearestPlane_mem G (-t) i
  have reflect : gsCenter G (fun j => t j - (-nearestPlane G (-t) j : ℤ)) i =
      -gsCenter G (fun j => (-t) j - nearestPlane G (-t) j) i := by
    simp [gsCenter, ← sum_neg_distrib, ← mul_neg, add_comm]
  rw [reflect]
  simp only [Pi.neg_apply, Int.cast_neg] at *
  constructor <;> linarith

/-- Two integer points that differ last in the coordinate `k`. -/
private theorem exists_last_ne {w : Fin n → ℤ} (h : z ≠ w) : ∃ k, z k ≠ w k ∧ ∀ j, k < j → z j = w j :=
  have ⟨_, hi⟩ := Function.ne_iff.1 h
  have ⟨k, _, ne, last⟩ := Fin.exists_last (p := fun k => z k ≠ w k) hi
  ⟨k, ne, fun j lt => not_not.1 (last j lt)⟩

/-- The output is the only point whose Gram-Schmidt coordinates lie in `(-1/2, 1/2]`. -/
theorem nearestPlane_eq
    (h : ∀ i, (fun j => t j - z j) i - gsCenter G (fun j => t j - z j) i ∈ Set.Ioc (-(1 / 2) : K) (1 / 2)) :
    nearestPlane G t = z := by
  by_contra e
  obtain ⟨k, ne, eq⟩ := exists_last_ne e
  obtain ⟨output_gt, output_le⟩ := nearestPlane_mem G t k
  obtain ⟨z_gt, z_le⟩ := h k
  rw [gsCenter_congr (y := fun j => t j - z j) fun j l => by simp only [eq j l]] at output_gt output_le
  have above : nearestPlane G t k - z k < 1 := by exact_mod_cast (by linarith : (nearestPlane G t k - z k : K) < 1)
  have below : z k - nearestPlane G t k < 1 := by exact_mod_cast (by linarith : (z k - nearestPlane G t k : K) < 1)
  omega

variable [StarRing K] [TrivialStar K] (hG : G.PosDef)
include hG

/-- `‖t - v(t)‖² ≤ (1/4) ∑ᵢ ‖ẽᵢ‖²`. -/
theorem nearestPlane_spec (t : Fin n → K) :
    quad G (fun j => t j - nearestPlane G t j) ≤ 1 / 4 * ∑ i, gsSq G i := by
  rw [quad_eq_sum_gsSq hG, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨lower, upper⟩ := nearestPlane_mem G t i
  have small : ((fun j => t j - nearestPlane G t j) i - gsCenter G (fun j => t j - nearestPlane G t j) i) ^ 2 ≤ 1 / 4 :=
    (sq_le_sq' lower.le upper).trans_eq (by norm_num)
  exact (mul_le_mul_of_nonneg_left small (gsSq_pos hG i).le).trans_eq (mul_comm _ _)

/-- `‖t - v(t)‖² ≤ (n/4) R` if the basis vectors have squared norms at most `R` (P01, proof of Proposition 6.3, Step
1). -/
theorem nearestPlane_le {R : K} (hR : ∀ i, G i i ≤ R) (t : Fin n → K) :
    quad G (fun j => t j - nearestPlane G t j) ≤ n / 4 * R := by
  have h : ∑ i, gsSq G i ≤ n * R :=
    (Finset.sum_le_sum fun i _ => (gsSq_le_diag hG i).trans (hR i)).trans_eq (by simp)
  linarith [nearestPlane_spec hG t]

/-- Let `i` be the last place where the output differs from `z`. The parts `tail` of the two distances above `i` agree;
at `i` the part `near` of the output is at most `‖b̃_i‖² / 4`, and the part `far` of `z` is at least that. -/
private theorem nearestPlane_split (h : nearestPlane G t ≠ z) :
    ∃ i, ∃ near far tail : K, 0 ≤ tail ∧
      near ≤ 1 / 4 * gsSq G i ∧ 1 / 4 * gsSq G i ≤ far ∧
      quad G (fun j => t j - nearestPlane G t j) ≤ 1 / 4 * ∑ j ∈ Iio i, gsSq G j + near + tail ∧
      far + tail ≤ quad G fun j => t j - z j := by
  set v := nearestPlane G t
  have h0 := gsSq_pos hG
  obtain ⟨i, ne, eq⟩ := exists_last_ne h
  let x (w : Fin n → ℤ) (j) : K := (fun j => t j - w j) j - gsCenter G (fun j => t j - w j) j
  have cen {j} (hj : i ≤ j) : gsCenter G (fun j => t j - v j) j = gsCenter G (fun j => t j - z j) j :=
    gsCenter_congr fun l lt => by simp only [eq l (hj.trans_lt lt)]
  have small (j) : gsSq G j * x v j ^ 2 ≤ 1 / 4 * gsSq G j := by
    obtain ⟨lo, hi⟩ : x v j ∈ _ := nearestPlane_mem G t j
    nlinarith [sq_le_sq' lo.le hi, h0 j]
  have split (w : Fin n → ℤ) : quad G (fun j => t j - w j) = ∑ j ∈ Iio i, gsSq G j * x w j ^ 2 +
      gsSq G i * x w i ^ 2 + ∑ j ∈ Ioi i, gsSq G j * x w j ^ 2 := by
    rw [quad_eq_sum_gsSq hG, ← sum_add_sum_compl (Iic i), show (Iic i)ᶜ = Ioi i by ext; simp,
      ← Iio_insert, sum_insert notMem_Iio_self, add_comm (_ * _)]
  have above : ∑ j ∈ Ioi i, gsSq G j * x v j ^ 2 = ∑ j ∈ Ioi i, gsSq G j * x z j ^ 2 :=
    sum_congr rfl fun j hj => by simp only [x, cen (mem_Ioi.1 hj).le, eq j (mem_Ioi.1 hj)]
  have far : 1 / 4 ≤ x z i ^ 2 := by
    have shift : x z i = x v i + (v i - z i : ℤ) := by
      simp only [x, cen le_rfl]
      push_cast
      ring
    obtain ⟨lo, hi⟩ : x v i ∈ _ := nearestPlane_mem G t i
    rcases (sub_ne_zero.2 ne).lt_or_gt with c | c
    · have : ((v i - z i : ℤ) : K) ≤ -1 := mod_cast Int.le_sub_one_of_lt c
      nlinarith
    · have : (1 : K) ≤ (v i - z i : ℤ) := mod_cast c
      nlinarith
  have far' : 1 / 4 * gsSq G i ≤ gsSq G i * x z i ^ 2 := by nlinarith [h0 i]
  have nonneg (w j) : 0 ≤ gsSq G j * x w j ^ 2 := mul_nonneg (h0 j).le (sq_nonneg _)
  refine ⟨i, _, _, _, sum_nonneg (s := Ioi i) fun j _ => nonneg v j, small i, far', ?_, ?_⟩
  · rw [split, mul_sum]
    gcongr ?_ + _ + _
    exact sum_le_sum fun j _ => small j
  · rw [split, above, add_assoc]
    exact le_add_of_nonneg_left (sum_nonneg fun j _ => nonneg z j)

/-- The algorithm finds `z` if the distance from `z` is less than `min_i ‖b̃_i‖ / 2`. -/
theorem nearestPlane_eq_of_lt (lt : ∀ i, 4 * quad G (fun j => t j - z j) < gsSq G i) : nearestPlane G t = z := by
  by_contra ne
  obtain ⟨i, -, far, tail, tail_nonneg, -, le_far, -, le⟩ := nearestPlane_split hG ne
  linarith [lt i]

/-- The approximation factor of the nearest plane algorithm. -/
theorem nearestPlane_le_mul {f : K} (h1 : 1 ≤ f) (h : ∀ i, ∑ j ∈ Iic i, gsSq G j ≤ f * gsSq G i) (t : Fin n → K)
    (z : Fin n → ℤ) : quad G (fun j => t j - nearestPlane G t j) ≤ f * quad G fun j => t j - z j := by
  rcases eq_or_ne (nearestPlane G t) z with rfl | ne
  · exact le_mul_of_one_le_left (hG.quad_nonneg _) h1
  obtain ⟨i, near, far, tail, tail_nonneg, near_le, le_far, le, le'⟩ := nearestPlane_split hG ne
  have sum := h i
  rw [← Iio_insert, sum_insert notMem_Iio_self] at sum
  nlinarith

end QL

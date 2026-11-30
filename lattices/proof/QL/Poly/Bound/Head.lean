/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Bound.Sum
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring

/-! # The first size is summed over, or split off -/

public section

namespace QL.Tier

open Power Monomial

variable {P : Tier} {v : List ℕ} {y : ℕ}

/-! ## Sums over the values of the first size -/

/-- The monomials that bound the sum of a monomial over the values of the first size. -/
@[expose] def bump : Monomial → List Monomial
  | [] => [[1, 0]]
  | [t] => [[Max.max t 1, 0], [1, t]]
  | a :: r => [Max.max a 1 :: r]

/-- The degree of a monomial in the sum of all sizes. -/
@[expose] def whole : Monomial → ℕ
  | [t] => t.deg
  | _ => 0

/-- A bound for the sum over the values of the first size, in terms of their sum. -/
@[expose] def sumHead (P : Tier) : Tier :=
  ⟨P.factor * .above (P.monos.length + 1) (P.top whole + 1), prune (([] :: P.monos).flatMap bump)⟩

theorem sum_pow_le (l : List ℕ) (h : (l.map (· + 1)).sum ≤ y + 1) (a : Power) :
    (l.map a.val).sum ≤ (Max.max a 1).val y := by
  obtain ⟨d, split, le⟩ := a.exists_val_le
  have each (x) (hx : x ∈ l) : a.val x ≤ (x + 1) * d.val y := le <| Nat.le_of_succ_le_succ <|
    (List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := (· + 1)) hx)).trans h
  refine (List.sum_le_sum each).trans ?_
  rw [List.sum_map_mul_right, split, val_add, val_one]; gcongr

theorem sum_eval_le (l : List ℕ) (h : (l.map (· + 1)).sum ≤ y + 1) (a : Monomial) :
    (l.map fun x => eval a (x :: v)).sum ≤ 2 ^ (whole a + 1) * evalMax (bump a) (y :: v) := by
  have count : (l.map fun _ => 1).sum ≤ y + 1 := (List.sum_le_sum fun _ _ => Nat.le_add_left ..).trans h
  rcases a with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp [eval, evalMax, bump, whole] at count ⊢; omega
  · have (x) (_ : x ∈ l) : eval [a] (x :: v) ≤ 2 ^ a.deg * a.val x + 1 * (2 ^ a.deg * a.val v.sum) := by
      rw [eval, List.sum_cons, one_mul, ← mul_add]
      exact val_add_le_max.trans (Nat.mul_le_mul_left _ (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)))
    refine (List.sum_le_sum this).trans ?_
    rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_right, whole, pow_succ, mul_assoc, two_mul,
      mul_add, mul_left_comm]
    gcongr
    · exact (sum_pow_le l h a).trans (le_trans (by simp [eval]) (le_evalMax (a := [Max.max a 1, 0]) (by simp [bump])))
    · exact (Nat.mul_le_mul_right _ count).trans
        (le_trans (by simp [eval]) (le_evalMax (a := [1, a]) (by simp [bump])))
  · simp only [eval, List.headD_cons, List.tail_cons, List.sum_map_mul_right]
    refine (Nat.mul_le_mul_right _ (sum_pow_le l h a)).trans
      (le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))
    exact le_evalMax (a := Max.max a 1 :: b :: r) (v := y :: v) (A := [_]) (List.mem_singleton_self _)

theorem sum_val_le (l : List ℕ) (h : (l.map (· + 1)).sum ≤ y + 1) :
    (l.map fun x => P.val (x :: v)).sum ≤ P.sumHead.val (y :: v) := by
  have one (x) (_ : x ∈ l) : evalMax P.monos (x :: v) ≤ (([] :: P.monos).map (eval · (x :: v))).sum :=
    have ⟨a, ha, e⟩ := exists_evalMax P.monos (x :: v)
    e ▸ List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := (eval · (x :: v))) ha)
  have swap (A : List Monomial) : (l.map fun x => (A.map (eval · (x :: v))).sum).sum =
      (A.map fun a => (l.map fun x => eval a (x :: v)).sum).sum := by
    induction A <;> simp [List.sum_map_add, *]
  simp only [val, List.sum_map_mul_left, sumHead]
  refine le_trans ?_ (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ Factor.le_above).trans Factor.le_mul))
  rw [mul_assoc, mul_assoc]
  refine Nat.mul_le_mul_left _ ((List.sum_le_sum one).trans ((swap _).trans_le
    ((List.sum_le_length_nsmul _ _ fun _ hx => ?_).trans (Nat.mul_le_mul_right _ (by simp)))))
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  refine (sum_eval_le l h a).trans (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ ?_))
    (evalMax_le_prune_flatMap ha))
  obtain rfl | ha := List.mem_cons.1 ha
  exacts [Nat.zero_le _, le_top ha]

/-! ## The part that does not read the first size -/

/-- What a monomial gives that does not read the first size. -/
@[expose] def low : Monomial → List Monomial
  | [t] => [[t]]
  | a :: r => if a = 0 then [r] else []
  | [] => []

/-- What stands beside the power of the first size. -/
@[expose] def high : Monomial → List Monomial
  | a :: b :: r => if a = 0 then [] else [b :: r]
  | _ => []

theorem eval_le_split (a : Monomial) (x : ℕ) (v : List ℕ) :
    eval a (x :: v) ≤ 2 ^ whole a * (evalMax (low a) v + (x + 1) ^ (a.headD 0).deg * evalMax (high a) v) := by
  rcases a with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp [eval, whole, low, high, evalMax]
  · refine Power.val_add_le_max.trans (Nat.mul_le_mul_left _ (max_le ?_ ?_))
    exacts [le_add_left (Power.val_le_pow.trans_eq (mul_one _).symm), le_add_right (le_max_left _ 1)]
  · obtain rfl | reads := eq_or_ne a 0
    · exact (eval_zero_cons.trans_le (le_max_left _ 1)).trans ((Nat.le_add_right ..).trans (one_mul _).ge)
    · rw [high, ite_eq_right reads]
      exact (Nat.mul_le_mul Power.val_le_pow (le_max_left _ 1)).trans ((Nat.le_add_left ..).trans (one_mul _).ge)

/-- The bound that `f` makes of the monomials. -/
@[expose] def side (f : Monomial → List Monomial) (P : Tier) : Tier :=
  ⟨P.factor * ⟨0, P.top whole⟩, prune (P.monos.flatMap f)⟩

theorem val_le_split (P : Tier) (x : ℕ) (v : List ℕ) :
    P.val (x :: v) ≤ (P.side low).val v + (x + 1) ^ P.top (·.headD 0 |>.deg) * (P.side high).val v := by
  obtain ⟨a, ha, e⟩ := exists_evalMax P.monos (x :: v)
  simp only [val, side]
  rw [e, mul_left_comm, ← mul_add]
  refine le_trans ?_ (Nat.mul_le_mul_right _ Factor.le_mul)
  rw [Factor.val_mk_zero, mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  obtain rfl | ha := List.mem_cons.1 ha
  · exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.add_pos_left evalMax_pos _)
  exact (eval_le_split a x v).trans (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (le_top ha))
    (Nat.add_le_add (evalMax_le_prune_flatMap ha) (Nat.mul_le_mul
      (Nat.pow_le_pow_right x.succ_pos (le_top (f := (·.headD 0 |>.deg)) ha)) (evalMax_le_prune_flatMap ha))))

end QL.Tier

namespace QL.Pol

variable {P : Pol} {v : List ℕ} {y : ℕ}

/-- A bound for the sum over the values of the first size, in terms of their sum. -/
@[expose] def sumHead (P : Pol) : Pol := P.map Tier.sumHead

theorem sum_val_le (l : List ℕ) (h : (l.map (· + 1)).sum ≤ y + 1) :
    (l.map fun x => P.val (x :: v)).sum ≤ P.sumHead.val (y :: v) := by
  change (l.map fun x => total P.tiers (x :: v)).sum ≤ total (P.tiers.map Tier.sumHead) (y :: v)
  induction P.tiers with
  | nil => simp
  | cons t r ih =>
    simp only [total_cons, List.sum_map_add, List.map_cons]
    exact Nat.add_le_add (Tier.sum_val_le l h) ih

/-- The bound that `f` makes of the monomials. -/
@[expose] def side (f : Monomial → List Monomial) (P : Pol) : Pol := P.map (Tier.side f)

theorem val_le_split (P : Pol) (x : ℕ) (v : List ℕ) :
    P.val (x :: v) ≤ (P.side Tier.low).val v + (x + 1) ^ P.top (·.headD 0 |>.deg) * (P.side Tier.high).val v := by
  change _ ≤ total (P.tiers.map _) v + _ * total (P.tiers.map _) v
  rw [total, total, List.map_map, List.map_map, ← List.sum_map_mul_left, ← List.sum_map_add]
  exact List.sum_le_sum fun t ht => (t.val_le_split x v).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right x.succ_pos (le_top ht))) _)

end QL.Pol

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Bound.Power
import Mathlib.Tactic.Ring

/-! # The values of monomials in several sizes, and the largest of some monomials -/

public section

namespace QL.Monomial

/-- The value at the sizes `v`. -/
@[expose] def eval : Monomial → List ℕ → ℕ
  | [], _ => 1
  | [t], v => t.val v.sum
  | a :: b :: r, v => a.val (v.headD 0) * eval (b :: r) v.tail

variable {a b : Monomial} {v : List ℕ} {s : Power} {c x y : ℕ}

open Power

theorem eval_pos : 0 < eval a v := by fun_induction eval a v <;> simp [*, val_pos]

theorem eval_cons (h : b ≠ []) : eval (s :: b) v = s.val (v.headD 0) * eval b v.tail := by
  cases b; exacts [(h rfl).elim, rfl]

theorem eval_zero_tail : eval (0 :: a) v = eval a v.tail := by cases a <;> simp [eval]

theorem eval_zero_cons : eval (0 :: a) (x :: v) = eval a v := eval_zero_tail

theorem eval_replicate (j) : eval (.replicate j 0 ++ a) v = eval a (v.drop j) := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ, List.cons_append, eval_zero_tail, ih, List.drop_tail]

theorem eval_nil : eval a [] = 1 := by
  induction a with
  | nil => rfl
  | cons a r ih => cases r <;> simp_all [eval]

theorem val_sum_le (v : List ℕ) : s.val v.sum ≤ s.val (v.headD 0) * s.val v.tail.sum := by
  cases v; exacts [by simp, val_add_le]

theorem eval_le_val : eval a v ≤ a.sum.val v.sum := by
  fun_induction eval a v with
  | case1 => simp
  | case2 => simp [val_add]
  | case3 a b r v ih =>
    rw [List.sum_cons, val_add]
    exact Nat.mul_le_mul (by gcongr; cases v <;> simp) (ih.trans (by gcongr; cases v <;> simp))

theorem eval_le_one (h : a.all (·.deg = 0)) : eval a v ≤ 1 := by
  fun_induction eval a v with
  | case1 => exact le_rfl
  | case2 => exact val_le_one (by simpa using h)
  | case3 a b r v ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    exact mul_le_one' (val_le_one (of_decide_eq_true h.1)) (ih h.2)

theorem eval_mono_head (h : x ≤ y) : eval a (x :: v) ≤ eval a (y :: v) := by
  rcases a with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp only [eval, List.sum_cons, List.headD_cons, List.tail_cons] <;> gcongr

theorem eval_pow : eval a v ^ c = eval (a.map (·.times c)) v := by
  fun_induction eval a v <;> simp_all [eval, mul_pow, val_times]

theorem eval_one_mul_le (hb : b ≠ []) : eval [s] v * eval b v ≤ eval (b.map (s + ·)) v := by
  fun_induction eval b v with
  | case1 => exact (hb rfl).elim
  | case2 => exact val_add.ge
  | case3 a b r v ih =>
    refine (Nat.mul_le_mul_right _ (val_sum_le v)).trans ?_
    rw [mul_mul_mul_comm, ← val_add]; exact Nat.mul_le_mul_left _ (ih (by simp))

theorem join_ne_nil {f} (h : a ≠ []) : join f a b ≠ [] := by fun_induction join f a b <;> simp_all

theorem eval_mul_le : eval a v * eval b v ≤ eval (join (· + ·) a b) v := by
  fun_induction join (· + ·) a b generalizing v with
  | case1 => simp [eval]
  | case2 => simp [eval]
  | case3 s b h => exact eval_one_mul_le h
  | case4 a t h => simpa only [mul_comm, Power.add_comm] using eval_one_mul_le (s := t) (v := v) h
  | case5 a b r c d u ih =>
    rw [eval_cons (join_ne_nil (by simp)), eval, eval, mul_mul_mul_comm, ← val_add]
    exact Nat.mul_le_mul_left _ ih

theorem eval_le_of_ble (h : ble a b) : eval a v ≤ eval b v := by
  fun_induction ble a b generalizing v with
  | case1 a => exact eval_le_val.trans ((val_le_val (of_decide_eq_true h)).trans val_zero.le)
  | case2 a t => exact eval_le_val.trans (val_le_val (of_decide_eq_true h))
  | case3 => exact eval_pos
  | case4 s c d u ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact (val_sum_le v).trans (Nat.mul_le_mul (val_le_val h.1) (ih h.2))
  | case5 a b r c d u ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Nat.mul_le_mul (val_le_val h.1) (ih h.2)

/-- The join of two monomials bounds both. -/
theorem eval_le_join : eval a v ≤ eval (join max a b) v ∧ eval b v ≤ eval (join max a b) v := by
  have single {f : Power → Power} {s : Power} {b : Monomial} (h : b ≠ []) (left : ∀ e, s ≤ f e) (right : ∀ e, e ≤ f e)
      (v) : eval [s] v ≤ eval (b.map f) v ∧ eval b v ≤ eval (b.map f) v := by
    fun_induction eval b v with
    | case1 => exact (h rfl).elim
    | case2 => exact ⟨val_le_val (left _), val_le_val (right _)⟩
    | case3 a b r v ih =>
      exact ⟨(val_sum_le v).trans (Nat.mul_le_mul (val_le_val (left _)) (ih (by simp)).1),
        Nat.mul_le_mul (val_le_val (right _)) (ih (by simp)).2⟩
  fun_induction join max a b generalizing v with
  | case1 => exact ⟨eval_pos, le_rfl⟩
  | case2 => exact ⟨le_rfl, eval_pos⟩
  | case3 s b h => exact single h (fun _ => Power.le_max_left) (fun _ => Power.le_max_right) v
  | case4 a t h => exact (single h (fun _ => Power.le_max_right) (fun _ => Power.le_max_left) v).symm
  | case5 a b r c d u ih =>
    rw [eval_cons (join_ne_nil (by simp))]
    exact ⟨Nat.mul_le_mul (val_le_val Power.le_max_left) ih.1, Nat.mul_le_mul (val_le_val Power.le_max_right) ih.2⟩

/-! ## The largest of some monomials -/

/-- The largest of the monomials, or one. -/
@[expose] def evalMax (A : List Monomial) (v : List ℕ) : ℕ := A.foldr (fun a m => max (eval a v) m) 1

variable {A B : List Monomial} {m : ℕ}

theorem evalMax_le : evalMax A v ≤ m ↔ 1 ≤ m ∧ ∀ a ∈ A, eval a v ≤ m := by
  induction A <;> simp_all [evalMax, and_left_comm]

theorem evalMax_pos : 0 < evalMax A v := (evalMax_le.1 le_rfl).1

theorem le_evalMax (h : a ∈ A) : eval a v ≤ evalMax A v := (evalMax_le.1 le_rfl).2 a h

theorem evalMax_mono {w} (h : ∀ a ∈ A, eval a v ≤ evalMax B w) : evalMax A v ≤ evalMax B w :=
  evalMax_le.2 ⟨evalMax_pos, h⟩

theorem exists_evalMax (A v) : ∃ a ∈ [] :: A, evalMax A v = eval a v := by
  induction A with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons a A ih =>
    obtain ⟨b, hb, e⟩ := ih
    rcases le_total (eval a v) (evalMax A v) with h | h
    exacts [⟨b, by grind, (max_eq_right h).trans e⟩, ⟨a, by simp, max_eq_left h⟩]

private theorem le_evalMax_of_any (h : B.any (ble a)) : eval a v ≤ evalMax B v :=
  have ⟨_, hb, h⟩ := List.any_eq_true.1 h
  (eval_le_of_ble h).trans (le_evalMax hb)

private theorem evalMax_le_filter : evalMax B v ≤ evalMax (a :: B.filter (!ble · a)) v := evalMax_mono fun b hb => by
  by_cases e : ble b a
  exacts [(eval_le_of_ble e).trans (le_max_left ..), le_evalMax (by simp [hb, e])]

/-- The monomials are put in one after the other. -/
private theorem evalMax_le_foldr {put : Monomial → List Monomial → List Monomial}
    (h : ∀ a B, evalMax (a :: B) v ≤ evalMax (put a B) v) : evalMax (A ++ B) v ≤ evalMax (A.foldr put B) v := by
  induction A with
  | nil => exact le_rfl
  | cons a A ih => exact (max_le_max_left _ ih).trans (h ..)

private theorem evalMax_le_put (a B) : evalMax (a :: B) v ≤ evalMax (put a B) v := by
  unfold put
  split_ifs with h
  · exact max_le ((Bool.or_eq_true_iff.1 h).elim (eval_le_one · |>.trans evalMax_pos) le_evalMax_of_any) le_rfl
  · exact max_le (le_max_left ..) evalMax_le_filter

theorem evalMax_le_maximal : evalMax A v ≤ evalMax (maximal A) v :=
  (congrArg (evalMax · v) A.append_nil).ge.trans (evalMax_le_foldr evalMax_le_put)

private theorem evalMax_le_absorb (a B) : evalMax (a :: B) v ≤ evalMax (absorb a B) v := by
  unfold absorb
  split_ifs
  exacts [evalMax_le_put .., (max_le_max_right _ eval_le_join.1).trans (evalMax_le_put ..)]

private theorem evalMax_le_sorted : evalMax A v ≤ evalMax (sorted A) v :=
  evalMax_mono fun a ha => le_evalMax (by simpa [sorted] using ha)

theorem evalMax_le_prune : evalMax A v ≤ evalMax (prune A) v :=
  evalMax_le_sorted.trans ((congrArg (evalMax · v) (List.append_nil _)).ge.trans (evalMax_le_foldr evalMax_le_absorb))

theorem evalMax_le_union : evalMax (A ++ B) v ≤ evalMax (union A B) v := by
  have put : evalMax (A ++ B) v ≤ evalMax (if A.length ≤ B.length then A.foldr put B else B.foldr put A) v := by
    split_ifs
    exacts [evalMax_le_foldr evalMax_le_put,
      (evalMax_mono fun a ha => le_evalMax (by simpa [or_comm] using ha)).trans (evalMax_le_foldr evalMax_le_put)]
  refine put.trans ?_
  rw [union]
  generalize (if A.length ≤ B.length then _ else _ : List Monomial) = C
  split_ifs
  · exact le_rfl
  · rw [List.splitAt_eq]
    exact evalMax_le_sorted.trans
      ((congrArg (evalMax · v) (List.take_append_drop ..)).ge.trans (evalMax_le_foldr evalMax_le_absorb))

theorem evalMax_le_prune_flatMap {f : Monomial → List Monomial} (h : a ∈ A) :
    evalMax (f a) v ≤ evalMax (prune (A.flatMap f)) v :=
  (evalMax_mono fun _ hb => le_evalMax (List.mem_flatMap.2 ⟨a, h, hb⟩)).trans evalMax_le_prune

theorem exists_evalMax_le (h : A ≠ []) (v) : ∃ a ∈ A, evalMax A v ≤ eval a v := by
  obtain ⟨a, ha, e⟩ := exists_evalMax A v
  obtain rfl | ha := List.mem_cons.1 ha
  exacts [have ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ h; ⟨a, ha, e.trans_le eval_pos⟩, ⟨a, ha, e.le⟩]

theorem evalMax_mul_le : evalMax A v * evalMax B v ≤ evalMax (products A B) v := by
  unfold products
  obtain rfl | h := eq_or_ne A []
  · simp [evalMax]
  obtain rfl | h' := eq_or_ne B []
  · simp [evalMax, h]
  obtain ⟨a, ha, e⟩ := exists_evalMax_le h v
  obtain ⟨b, hb, e'⟩ := exists_evalMax_le h' v
  rw [ite_eq_right h, ite_eq_right h']
  exact (Nat.mul_le_mul e e').trans (eval_mul_le.trans
    (le_trans (le_evalMax (List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hb⟩)) evalMax_le_prune))

end QL.Monomial

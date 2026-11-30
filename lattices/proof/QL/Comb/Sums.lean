/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Linarith
public import QL.Tactic.Small

/-! # Finite sums and products -/

public section

namespace Finset

variable {ι : Type*} {s : Finset ι}

/-! ## Relations -/

/-- A relation that holds of the units and is kept by products holds of finite products. -/
@[to_additive /-- A relation that holds of the zeros and is kept by sums holds of finite sums. -/]
theorem prod_rel {M N : Type*} {f : ι → M} {g : ι → N} [CommMonoid M] [CommMonoid N]
    (r : M → N → Prop) (one : r 1 1)
    (mul : ∀ {a b c d}, r a b → r c d → r (a * c) (b * d)) (h : ∀ i ∈ s, r (f i) (g i)) :
    r (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  simpa only [Prod.fst_prod, Prod.snd_prod] using
    s.prod_induction (fun i => (f i, g i)) (fun p => r p.1 p.2) (fun _ _ => mul) one h

/-! ## Rearrangements -/

@[to_additive] theorem _root_.List.prod_map_range {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i ∈ range n, f i := rfl

@[to_additive]
theorem prod_apply_update {M : Type*} [CommMonoid M] [Fintype ι] [DecidableEq ι] {X : ι → Type*} (F : ∀ i, X i → M)
    (x : ∀ i, X i) (j : ι) (v : X j) :
    ∏ i, F i (Function.update x j v i) = F j v * ∏ i ∈ univ.erase j, F i (x i) := by
  rw [← mul_prod_erase _ _ (mem_univ j), Function.update_self]
  exact congrArg _ (prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)])

@[to_additive sum_Icc_one_eq_sum_range]
theorem prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ i ∈ Icc 1 n, f i = ∏ i ∈ range n, f (i + 1) := by
  simp [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, add_comm]

/-! ## Symmetric intervals -/

theorem sum_Icc_neg_intCast {K : Type*} [Ring K] (n : ℕ) : ∑ x ∈ Icc (-n : ℤ) n, (x : K) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [sum_Icc_succ_eq_add_endpoints, ih, -neg_add_rev]

theorem sum_Icc_neg_intCast_sq {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ x ∈ Icc (-n : ℤ) n, (x : K) ^ 2 = n * (n + 1) * (2 * n + 1) / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [sum_Icc_succ_eq_add_endpoints, ih]
    push_cast
    ring

/-! ## Inequalities -/

/-- A sum against a telescoping sum. -/
theorem sum_range_le_sub {G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G] {a : ℕ → G} (F : ℕ → G)
    {n : ℕ} (h : ∀ i < n, a i ≤ F i - F (i + 1)) : ∑ i ∈ range n, a i ≤ F 0 - F n :=
  (sum_le_sum fun i hi => h i (mem_range.1 hi)).trans_eq (sum_range_sub' F n)

/-- The `i`-th smallest of distinct positive integers is at least `i`. -/
theorem sum_le_sum_range_card {K : Type*} [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K] {f : ℕ → K}
    (hf : ∀ a b, 1 ≤ a → a ≤ b → f b ≤ f a) {t : Finset ℕ} (h : 0 ∉ t) :
    ∑ n ∈ t, f n ≤ ∑ i ∈ range #t, f (i + 1) := by
  induction t using induction_on_max with
  | empty => simp
  | insert a t ha ih =>
    have notMem : a ∉ t := fun h => (ha a h).false
    have large : #t + 1 ≤ a := by
      have : #t ≤ #(Ico 1 a) := card_le_card fun x hx => by grind
      grind [Nat.card_Ico]
    rw [sum_insert notMem, card_insert_of_notMem notMem, sum_range_succ, add_comm]
    exact add_le_add (ih fun h' => h (mem_insert_of_mem h')) (hf _ _ (by omega) large)

/-- If `F` maps `t` onto a set that contains `s`. -/
theorem sum_le_sum_of_cover {κ K : Type*} [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K] {g : ι → K}
    {t : Finset κ} (F : κ → ι) (h0 : ∀ a, 0 ≤ g a) (h : ∀ a ∈ s, ∃ b ∈ t, F b = a) :
    ∑ a ∈ s, g a ≤ ∑ b ∈ t, g (F b) := by
  classical
  exact (sum_le_sum_of_subset_of_nonneg (fun a ha => mem_image.2 (h a ha)) fun _ _ _ => h0 _).trans
    (sum_image_le_of_nonneg fun _ _ => h0 _)

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {f : ι → R}

/-- Weierstrass's product inequality, for numbers of one sign. -/
private theorem one_add_sum_le_prod (h : ∀ i ∈ s, -1 ≤ f i) (sign : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ f i * f j) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  induction s using cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp only [forall_mem_cons] at h sign
    rw [sum_cons, prod_cons]
    calc 1 + (f a + ∑ i ∈ s, f i) ≤ (1 + f a) * (1 + ∑ i ∈ s, f i) := by
          linarith [(sum_nonneg sign.1.2).trans_eq (mul_sum ..).symm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih h.2 fun i hi => (sign.2 i hi).2) (by linarith [h.1])

theorem one_add_sum_le_prod_one_add (h : ∀ i ∈ s, 0 ≤ f i) : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) :=
  one_add_sum_le_prod (fun i hi => by linarith [h i hi]) fun i hi j hj => mul_nonneg (h i hi) (h j hj)

theorem one_sub_sum_le_prod_one_sub (h₀ : ∀ i ∈ s, 0 ≤ f i) (h₁ : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  simpa [sub_eq_add_neg] using one_add_sum_le_prod (f := fun i => -f i) (fun i hi => neg_le_neg (h₁ i hi))
    fun i hi j hj => (mul_nonneg (h₀ i hi) (h₀ j hj)).trans_eq (neg_mul_neg ..).symm

theorem one_sub_card_mul_le_prod {x : R} (h : ∀ i ∈ s, f i ∈ Set.Icc 0 1) (le : ∀ i ∈ s, 1 - x ≤ f i) :
    1 - #s * x ≤ ∏ i ∈ s, f i := by
  have := one_sub_sum_le_prod_one_sub (f := fun i => 1 - f i) (fun i hi => sub_nonneg.2 (h i hi).2)
    fun i hi => sub_le_self _ (h i hi).1
  simp only [sub_sub_cancel] at this
  linarith [(sum_le_card_nsmul s _ x fun i hi => sub_le_comm.1 (le i hi)).trans_eq (nsmul_eq_mul ..)]

/-- Markov's inequality for a finite sum. -/
theorem mul_card_filter_le_sum (h : ∀ i ∈ s, 0 ≤ f i) (c : R) : c * #{i ∈ s | c < f i} ≤ ∑ i ∈ s, f i :=
  calc c * #{i ∈ s | c < f i} = #{i ∈ s | c < f i} • c := by rw [nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ s with c < f i, f i := card_nsmul_le_sum _ _ _ fun _ hi => (mem_filter.1 hi).2.le
    _ ≤ ∑ i ∈ s, f i := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun i hi _ => h i hi

theorem sum_sq_le_card_mul {c : R} (h : ∀ i ∈ s, |f i| ≤ c) : ∑ i ∈ s, f i ^ 2 ≤ #s * c ^ 2 :=
  (sum_le_card_nsmul _ _ _ fun i hi => sq_le_sq' (abs_le.1 (h i hi)).1 (abs_le.1 (h i hi)).2).trans_eq (nsmul_eq_mul ..)

theorem _root_.Fin.sum_sq_le_mul {n : ℕ} {f : Fin n → R} {c : R} (h : ∀ i, |f i| ≤ c) : ∑ i, f i ^ 2 ≤ n * c ^ 2 := by
  simpa using sum_sq_le_card_mul (s := univ) fun i _ => h i

end Finset

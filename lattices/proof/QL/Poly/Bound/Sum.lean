/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Bound.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.List.MinMax
import Mathlib.Tactic.Ring

/-! # Bounds in the sizes of several objects

A bound (`Pol`) is a sum of few tiers. Constants of different magnitude are kept apart, since a large one would be
raised to a power when sizes are replaced by bounds. -/

public section

namespace QL

open Power Monomial

/-- A sum of tiers. -/
structure Pol where
  first : Tier
  rest : List Tier

namespace Pol

variable (P Q : Pol)

/-- The tiers. -/
@[expose] def tiers : List Tier := P.first :: P.rest

/-- The sum of the values of some tiers. -/
@[expose] def total (l : List Tier) (v : List ℕ) : ℕ := (l.map (·.val v)).sum

/-- The value at the sizes `v`. -/
@[expose] def val (v : List ℕ) : ℕ := total P.tiers v

/-- One tier. -/
@[expose] def one (c : Factor) (A : List Monomial) : Pol := ⟨⟨c, A⟩, []⟩

/-- The same function at every tier. -/
@[expose] def map (f : Tier → Tier) : Pol := ⟨f P.first, P.rest.map f⟩

/-- Two tiers are joined at little loss: the exponent of each constant is at most `θ` times the other one, up to 6, or
one tier bounds the other. -/
@[expose] def near (θ : ℕ) (s t : Tier) : Bool :=
  let below (s t : Tier) :=
    s.bits ≤ θ * t.bits + 6 && (t.bits ≤ θ * s.bits + 6 || s.monos.all fun a => t.monos.any (ble a))
  below s t || below t s

/-- A tier is added to the first one that is near; on the way the smaller constant cedes what the other tier bounds. -/
@[expose] def put (θ : ℕ) (t : Tier) : List Tier → List Tier
  | [] => [t]
  | s :: r => if near θ s t then s.add t :: r else
    let p := if s.bits ≤ t.bits then s.cede t else (t.cede s).swap
    p.1 :: put θ p.2 r

/-- Tiers are joined, at growing loss, until at most three are left. -/
@[expose] def join (l : List Tier) : List ℕ → List Tier
  | [] => [l.foldr Tier.add ⟨1, []⟩]
  | θ :: r => let l' := l.foldr (put θ) []; if l'.length ≤ 3 then l' else join l' r

/-- A bound for the sum of some tiers. -/
@[expose] def sum : List Tier → Pol
  | [t] => ⟨t, []⟩
  | l => match join l [1, 2, 4, 16, 256] with
    | [] => one 1 []
    | t :: r => ⟨t, r⟩

/-- Near tiers of two lists are paired. -/
@[expose] def pair (l : List Tier) : List Tier → List Tier
  | [] => l
  | t :: r => match l.find? (near 1 t) with
    | some s => s.max t :: pair (l.erase s) r
    | none => t :: pair l r

/-- The larger of two bounds. -/
@[expose] def max : Pol := sum (pair P.tiers Q.tiers)

/-- The sum of two bounds. -/
@[expose] def add : Pol := sum (P.tiers ++ Q.tiers)

/-- The product of two bounds. -/
@[expose] def mul : Pol := sum (P.tiers.flatMap fun s => Q.tiers.map s.mul)

/-- The tiers, each times their number; one of them bounds the sum. -/
@[expose] def alone : List Tier := P.tiers.map (·.mul ⟨.above P.tiers.length 0, []⟩)

/-- A power of a bound. -/
@[expose] def pow (c : ℕ) : Pol := if c = 1 then P else sum (P.alone.map (·.pow c))

/-- The same bound when a further size stands in front. -/
@[expose] def shift : Pol := P.map Tier.shift

/-- The bound in one size `K` that has `(K + 1) ^ f a` for each monomial `a`. -/
@[expose] def collapse (f : Monomial → ℕ) : Pol := P.map (·.collapse f)

/-- All tiers in one. -/
@[expose] def flat : Tier := P.rest.foldr Tier.add P.first

/-- The greatest value of `f` at a monomial. -/
@[expose] def top (f : Monomial → ℕ) : ℕ := (P.tiers.map (·.top f)).foldr Max.max 0

/-- Whether the bound is the number one. -/
@[expose] def isOne : Bool := P.rest.isEmpty && P.first.bits == 0 && P.first.deg == 0

/-- A newer size may be replaced by a bound of high degree: a size counts 16 times as much as the one before it. -/
@[expose] def weight : ℕ := P.top fun a => (a.mapIdx fun j e => e.weight * 16 ^ (40 - j)).sum

/-- The bound that looks smaller. -/
@[expose] def min : Pol := if P.weight ≤ Q.weight then P else Q

variable {P Q} {l l' : List Tier} {t : Tier} {v w : List ℕ} {c x y : ℕ}

@[simp] theorem total_nil : total [] v = 0 := rfl
@[simp] theorem total_cons : total (t :: l) v = t.val v + total l v := rfl
@[simp] theorem total_append : total (l ++ l') v = total l v + total l' v := by simp [total]
@[simp] theorem val_one {c A} : (one c A).val v = c.val * evalMax A v := rfl

theorem val_pos : 0 < P.val v := Nat.add_pos_left Tier.val_pos _

theorem eq_zero_of_lt (one : P.isOne) (h : x < P.val v) : x = 0 := by
  simp only [isOne, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at one
  have := Tier.le_deg (P := P.first) (v := v)
  simp only [val, tiers, one, total_cons, total_nil, pow_zero] at h this
  omega

theorem le_total (h : t ∈ l) : t.val v ≤ total l v :=
  List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := (·.val v)) h)

theorem le_top {f : Monomial → ℕ} (h : t ∈ P.tiers) : t.top f ≤ P.top f :=
  List.le_max_of_le (List.mem_map_of_mem (f := (·.top f)) h) le_rfl

theorem le_map {f : Tier → Tier} (h : ∀ t, t.val v ≤ (f t).val w) : P.val v ≤ (P.map f).val w :=
  Nat.add_le_add (h _) (show total P.rest v ≤ total (P.rest.map f) w by
    rw [total, total, List.map_map]; exact List.sum_le_sum fun t _ => h t)

private theorem le_put (θ) : t.val v + total l v ≤ total (put θ t l) v := by
  fun_induction put θ t l with
  | case1 => exact le_rfl
  | case2 t s r =>
    have := Tier.le_add (P := s) (Q := t) (v := v)
    simp only [total_cons]
    omega
  | case3 t s r _ p ih =>
    have : s.val v + t.val v ≤ p.1.val v + p.2.val v := by
      simp only [p]
      split
      exacts [Tier.le_cede, (add_comm ..).trans_le (Tier.le_cede.trans_eq (add_comm ..))]
    simp only [total_cons]
    omega

private theorem le_foldr_add : total l v + t.val v ≤ (l.foldr Tier.add t).val v := by
  induction l with
  | nil => simp
  | cons s l ih => exact le_trans (by simp only [total_cons]; omega) Tier.le_add

private theorem le_join (θs) : total l v ≤ total (join l θs) v := by
  have step (θ) (l : List Tier) : total l v ≤ total (l.foldr (put θ) []) v := by
    induction l with
    | nil => exact le_rfl
    | cons t l ih => exact (Nat.add_le_add_left ih _).trans (le_put θ)
  fun_induction join l θs with
  | case1 => exact (Nat.le_add_right ..).trans le_foldr_add
  | case2 => exact step ..
  | case3 l θ r _ _ ih => exact (step θ l).trans ih

theorem le_sum : total l v ≤ (sum l).val v := by
  unfold sum
  split
  · exact le_rfl
  · have := le_join (l := l) (v := v) [1, 2, 4, 16, 256]
    split <;> rename_i e <;> rw [e] at this
    exacts [this.trans (Nat.zero_le _), this]

private theorem le_pair : total l v ≤ total (pair l l') v ∧ total l' v ≤ total (pair l l') v := by
  fun_induction pair l l' with
  | case1 => exact ⟨le_rfl, Nat.zero_le _⟩
  | case2 l t r s e ih =>
    have split : total l v = s.val v + total (l.erase s) v :=
      ((List.perm_cons_erase (List.mem_of_find?_eq_some e)).map _).sum_eq
    exact ⟨split ▸ Nat.add_le_add Tier.le_max.1 ih.1, Nat.add_le_add Tier.le_max.2 ih.2⟩
  | case3 l t r _ ih => exact ⟨ih.1.trans (Nat.le_add_left ..), Nat.add_le_add_left ih.2 _⟩

theorem le_max : P.val v ≤ (P.max Q).val v ∧ Q.val v ≤ (P.max Q).val v :=
  ⟨le_pair.1.trans le_sum, le_pair.2.trans le_sum⟩

theorem le_add : P.val v + Q.val v ≤ (P.add Q).val v := total_append.ge.trans le_sum

theorem le_mul : P.val v * Q.val v ≤ (P.mul Q).val v := by
  refine le_trans ?_ le_sum
  unfold val
  induction P.tiers with
  | nil => simp
  | cons s l ih =>
    rw [List.flatMap_cons, total_append, total_cons, add_mul]
    refine Nat.add_le_add ?_ ih
    rw [total, total, ← List.sum_map_mul_left, List.map_map]
    exact List.sum_le_sum fun _ _ => Tier.le_mul

theorem exists_alone (P : Pol) (v) : ∃ t ∈ P.alone, P.val v ≤ t.val v := by
  have largest (s : Tier) (l : List Tier) : ∃ t ∈ s :: l, total (s :: l) v ≤ t.val v * (l.length + 1) := by
    induction l generalizing s with
    | nil => exact ⟨s, .head _, by simp⟩
    | cons r l ih =>
      obtain ⟨t, ht, le⟩ := ih r
      rw [total_cons, List.length_cons]
      obtain h | h := Nat.le_total (s.val v) (t.val v)
      · exact ⟨t, .tail _ ht, (Nat.add_le_add h le).trans_eq (by ring)⟩
      · exact ⟨s, .head _, (Nat.add_le_add_left (le.trans (Nat.mul_le_mul_right _ h)) _).trans_eq (by ring)⟩
  obtain ⟨t, ht, sum⟩ : ∃ t ∈ P.tiers, P.val v ≤ t.val v * P.tiers.length := largest ..
  have many : P.tiers.length ≤ Tier.val ⟨.above P.tiers.length 0, []⟩ v := by
    simpa [Tier.val, evalMax] using Factor.le_above (e := 0)
  exact ⟨_, List.mem_map_of_mem ht, sum.trans ((Nat.mul_le_mul_left _ many).trans Tier.le_mul)⟩

theorem le_pow : P.val v ^ c ≤ (P.pow c).val v := by
  unfold pow
  split
  · simp [*]
  obtain ⟨t, ht, le⟩ := exists_alone P v
  exact (Nat.pow_le_pow_left le c).trans (Tier.le_pow.trans
    ((le_total (List.mem_map_of_mem (f := (·.pow c)) ht)).trans le_sum))

theorem le_shift : P.val v ≤ P.shift.val (x :: v) := le_map fun _ => Tier.le_shift

theorem val_mono_head (h : x ≤ y) : P.val (x :: v) ≤ P.val (y :: v) :=
  List.sum_le_sum fun _ _ => Tier.val_mono_head h

theorem le_collapse {f : Monomial → ℕ} (h : ∀ a, eval a v ≤ (x + 1) ^ f a) : P.val v ≤ (P.collapse f).val [x] :=
  le_map fun _ => Tier.le_collapse h

theorem le_flat : P.val v ≤ P.flat.val v := (add_comm ..).trans_le le_foldr_add

end Pol

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Set.Finite.Lemmas
public import QL.Tactic.Small
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Nat.SuccPred

/-! # Sequences: first and last indices, extreme values, steps -/

public section

variable {n : ℕ}

/-! ## First and last indices -/

/-- A property that fails at `0` and holds at `n` begins to hold somewhere. -/
theorem Nat.exists_lt_not_and_succ {p : ℕ → Prop} (zero : ¬p 0) (last : p n) : ∃ i < n, ¬p i ∧ p (i + 1) := by
  classical
  have found : ∃ i, p i := ⟨n, last⟩
  obtain ⟨i, first⟩ := Nat.exists_eq_add_one_of_ne_zero fun e : Nat.find found = 0 => zero (e ▸ Nat.find_spec found)
  exact ⟨i, first.ge.trans (Nat.find_min' found last), Nat.find_min found first.ge, first ▸ Nat.find_spec found⟩

/-- At the first index where `p` holds, `q` holds too: at `0`, or after an index where `p` fails. -/
theorem Nat.exists_le_and_of_step {p q : ℕ → Prop} (last : p n) (zero : q 0) (step : ∀ i < n, ¬p i → q (i + 1)) :
    ∃ i ≤ n, p i ∧ q i := by
  by_cases first : p 0
  · exact ⟨0, n.zero_le, first, zero⟩
  · obtain ⟨i, lt, fails, holds⟩ := exists_lt_not_and_succ first last
    exact ⟨i + 1, lt, holds, step i lt fails⟩

theorem Nat.findGreatest_eq_sup (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    k.findGreatest P = ((Finset.range (k + 1)).filter P).sup fun e => e := by
  refine le_antisymm ?_ (Finset.sup_le fun e he => ?_)
  · rcases Nat.eq_zero_or_pos (k.findGreatest P) with zero | pos
    · exact zero.trans_le (Nat.zero_le _)
    · refine Finset.le_sup (f := fun e => e) (Finset.mem_filter.2 ⟨?_, findGreatest_of_ne_zero rfl pos.ne'⟩)
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (findGreatest_le _))
  · obtain ⟨lt, holds⟩ := Finset.mem_filter.1 he
    exact le_findGreatest (Nat.le_of_lt_succ (Finset.mem_range.1 lt)) holds

/-- The last place at which a property holds. -/
theorem Fin.exists_last {p : Fin n → Prop} {i : Fin n} (h : p i) : ∃ k, i ≤ k ∧ p k ∧ ∀ j, k < j → ¬p j :=
  (Finite.exists_le_maximal h).imp fun _ ⟨le, last⟩ => ⟨le, last.prop, fun _ => last.not_prop_of_gt⟩

theorem Fin.exists_last_ne_zero {α : Type*} [Zero α] {z : Fin n → α} {i : Fin n} (h : z i ≠ 0) :
    ∃ k, i ≤ k ∧ z k ≠ 0 ∧ ∀ j, k < j → z j = 0 := by
  simpa using exists_last (p := (z · ≠ 0)) h

/-! ## Extreme values -/

/-- A function has a least value on `s` if only finitely many values lie below a given one. -/
theorem Set.exists_min_of_finite_le {α β : Type*} [LinearOrder β] {s : Set α} (f : α → β) {a : α} (ha : a ∈ s)
    (finite : {x ∈ s | f x ≤ f a}.Finite) : ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y :=
  have ⟨x, ⟨hx, le⟩, least⟩ := exists_min_image _ f finite ⟨a, ha, le_rfl⟩
  ⟨x, hx, fun y hy => (le_total _ _).elim (least y ⟨hy, ·⟩) le.trans⟩

theorem Set.exists_max_of_finite_ge {α β : Type*} [LinearOrder β] {s : Set α} (f : α → β) {a : α} (ha : a ∈ s)
    (finite : {x ∈ s | f a ≤ f x}.Finite) : ∃ x ∈ s, ∀ y ∈ s, f y ≤ f x :=
  exists_min_of_finite_le (β := βᵒᵈ) f ha finite

/-! ## Steps -/

/-- A sequence that rises at each step from `i` to `j`. -/
theorem le_of_steps {α : Type*} [Preorder α] {Y : ℕ → α} {i j : ℕ} (hY : ∀ l, i ≤ l → l < j → Y l ≤ Y (l + 1))
    (hij : i ≤ j) : Y i ≤ Y j :=
  monotoneOn_of_le_succ Set.ordConnected_Icc (fun l _ h h' => hY l h.1 h'.2) ⟨le_rfl, hij⟩ ⟨hij, le_rfl⟩ hij

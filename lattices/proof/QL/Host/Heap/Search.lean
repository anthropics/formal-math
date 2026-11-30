/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Heap.Cells

/-! # A search tree for cells

The collector finds a cell with given parts in a tree whose nodes are old cells. A node at depth `d` has the cells whose
key has the bit `d` to its right, the others to its left. The last `2 s` words of a cell point to these two. -/

public section

namespace QL.Pointer

open Crypto Tape

/-- Old cells with the parts of their copies. -/
inductive Trie : Type
  | leaf
  | node (p : ℕ) (k : ℕ × ℕ) (l r : Trie)

/-- The two addresses, written one after the other, as a number. -/
@[expose] def key (s : ℕ) (x : ℕ × ℕ) : ℕ := x.1 * size s + 2 ^ (64 * s) * (x.2 * size s)

/-- The bit `d` of the key. -/
@[expose] def bit (s : ℕ) (x : ℕ × ℕ) (d : ℕ) : Bool := key s x / 2 ^ d % 2 = 1

/-- Where the cell `o.1` points to its left or right subtree. -/
@[expose] def place (s : ℕ) (o : ℕ × Bool) : ℕ := o.1 * size s + 4 * s + 1 + bif o.2 then s else 0

variable {mem mem' : ℕ → Word} {s s' d p : ℕ} {x y : ℕ × ℕ} {o o' : ℕ × Bool}

/-- Two cells do not overlap. -/
theorem apart {q : ℕ} (ne : p ≠ q) : p * size s + size s ≤ q * size s ∨ q * size s + size s ≤ p * size s :=
  (Nat.lt_or_gt_of_ne ne).imp cell_end_le cell_end_le

theorem place_inside : o.1 * size s + 4 * s + 1 ≤ place s o ∧ place s o + s ≤ o.1 * size s + size s := by
  have := size_eq s
  rcases o with ⟨p, _ | _⟩ <;> simp [place] <;> omega

private theorem places (ne : o ≠ o') : place s o + s ≤ place s o' ∨ place s o' + s ≤ place s o := by
  by_cases same : o.1 = o'.1
  · rcases o with ⟨p, _ | _⟩ <;> rcases o' with ⟨q, _ | _⟩ <;> simp_all [place]
  · have := apart (s := s) same
    have := place_inside (s := s) (o := o)
    have := place_inside (s := s) (o := o')
    omega

namespace Trie

/-- The nodes. -/
@[expose] def items : Trie → List (ℕ × ℕ × ℕ)
  | leaf => []
  | node p k l r => (p, k) :: (l.items ++ r.items)

/-- The words at the place `o` point to the tree. -/
@[expose] def Hangs (mem : ℕ → Word) (s : ℕ) : ℕ × Bool → Trie → Prop
  | o, leaf => Lies mem (place s o) (numWords s 0)
  | o, node p _ l r =>
    Lies mem (place s o) (numWords s (p * size s)) ∧ Hangs mem s (p, false) l ∧ Hangs mem s (p, true) r

/-- The root has the depth `d`. -/
@[expose] def Sorted (s : ℕ) : ℕ → Trie → Prop
  | _, leaf => True
  | d, node _ _ l r => (∀ a ∈ l.items, bit s a.2 d = false) ∧ (∀ a ∈ r.items, bit s a.2 d = true) ∧
    Sorted s (d + 1) l ∧ Sorted s (d + 1) r

/-- The place at which the search for `y` ends. -/
@[expose] def slot (s : ℕ) (y : ℕ × ℕ) : ℕ × Bool → ℕ → Trie → ℕ × Bool
  | o, _, leaf => o
  | _, d, node p _ l r => slot s y (p, bit s y d) (d + 1) (bif bit s y d then r else l)
termination_by _ _ t => sizeOf t
decreasing_by cases bit s y d <;> grind

/-- A node is added there. -/
@[expose] def insert (s p : ℕ) (y : ℕ × ℕ) : ℕ → Trie → Trie
  | _, leaf => node p y leaf leaf
  | d, node q k l r => bif bit s y d then node q k l (insert s p y (d + 1) r) else node q k (insert s p y (d + 1) l) r

variable {t : Trie}

theorem items_insert : (t.insert s p y d).items.Perm ((p, y) :: t.items) := by
  induction t generalizing d with
  | leaf => rfl
  | node q k l r left right =>
    rw [insert]
    cases bit s y d
    · exact ((left.append_right _).cons _).trans (.swap ..)
    · exact (((right.append_left _).trans List.perm_middle).cons _).trans (.swap ..)

theorem Sorted.insert (h : t.Sorted s d) : (t.insert s p y d).Sorted s d := by
  induction t generalizing d with
  | leaf => simp [Trie.insert, Sorted, items]
  | node q k l r left right =>
    rw [Trie.insert]
    cases e : bit s y d
    · exact ⟨fun a ha => (List.mem_cons.1 (items_insert.subset ha)).elim (· ▸ e) (h.1 a), h.2.1, left h.2.2.1, h.2.2.2⟩
    · exact ⟨h.1, fun a ha => (List.mem_cons.1 (items_insert.subset ha)).elim (· ▸ e) (h.2.1 a), h.2.2.1, right h.2.2.2⟩

theorem slot_mem : t.slot s y o d = o ∨ (t.slot s y o d).1 ∈ t.items.map (·.1) := by
  induction t generalizing o d with
  | leaf => exact .inl (by rw [slot])
  | node q k l r left right =>
    rw [slot]
    cases bit s y d
    · exact .inr ((left (o := (q, false)) (d := d + 1)).elim (fun e => by simp [e, items]) fun h =>
          by simp [items, -List.mem_map, h])
    · exact .inr ((right (o := (q, true)) (d := d + 1)).elim (fun e => by simp [e, items]) fun h =>
          by simp [items, -List.mem_map, h])

theorem Hangs.frame (h : t.Hangs mem s o)
    (same : ∀ o', o' = o ∨ o'.1 ∈ t.items.map (·.1) → ∀ k < s, mem' (place s o' + k) = mem (place s o' + k)) :
    t.Hangs mem' s o := by
  induction t generalizing o with
  | leaf => exact Lies.frame h fun k hk => same o (.inl rfl) k (by simpa using hk)
  | node q k l r left right =>
    refine ⟨h.1.frame fun k hk => same o (.inl rfl) k (by simpa using hk), left h.2.1 fun o' mem => same o' (.inr ?_),
      right h.2.2 fun o' mem => same o' (.inr ?_)⟩
    all_goals exact mem.elim (fun e => by simp [e, items]) fun h => by simp [items, -List.mem_map, h]

/-- The address of the new node is written at the place where the search has ended. -/
theorem Hangs.insert (h : t.Hangs mem s o) (once : (p :: o.1 :: t.items.map (·.1)).Nodup)
    (new : ∀ b, Lies mem (place s (p, b)) (numWords s 0)) :
    (t.insert s' p y d).Hangs (writeAt mem (place s (t.slot s' y o d)) (numWords s (p * size s))) s o := by
  have off {a a' k} (ne : a ≠ a') (lt : k < s) :
      writeAt mem (place s a') (numWords s (p * size s)) (place s a + k) = mem (place s a + k) :=
    writeAt_outside _ _ _ (by have := places (s := s) ne; simp; omega)
  induction t generalizing o d with
  | leaf =>
    have ne b : (p, b) ≠ o := fun e => by simp [← e] at once
    rw [slot]
    exact ⟨lies_writeAt .., (new _).frame fun k hk => off (ne _) (by simpa using hk),
      (new _).frame fun k hk => off (ne _) (by simpa using hk)⟩
  | node q k l r left right =>
    simp only [items, List.map_cons, List.map_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or,
      List.nodup_append] at once
    rw [Trie.insert, slot]
    cases bit s' y d
    · have at' := slot_mem (t := l) (s := s') (y := y) (o := (q, false)) (d := d + 1)
      exact ⟨h.1.frame fun k hk => off (by grind) (by simpa using hk), left h.2.1 (by simp [-List.mem_map]; grind),
        h.2.2.frame fun o' mem k => off (by grind)⟩
    · have at' := slot_mem (t := r) (s := s') (y := y) (o := (q, true)) (d := d + 1)
      exact ⟨h.1.frame fun k hk => off (by grind) (by simpa using hk), h.2.1.frame fun o' mem k => off (by grind),
        right h.2.2 (by simp [-List.mem_map]; grind)⟩

end Trie

/-- Keys that agree below `d` and at `d`. -/
theorem key_succ (low : key s x % 2 ^ d = key s y % 2 ^ d) (same : bit s x d = bit s y d) :
    key s x % 2 ^ (d + 1) = key s y % 2 ^ (d + 1) := by
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ, low]
  simp only [bit, decide_eq_decide] at same
  congr 2
  omega

theorem eq_of_key (first : x.1 * size s < 2 ^ (64 * s) ∧ x.2 * size s < 2 ^ (64 * s))
    (second : y.1 * size s < 2 ^ (64 * s) ∧ y.2 * size s < 2 ^ (64 * s))
    (same : key s x % 2 ^ (128 * s) = key s y % 2 ^ (128 * s)) : x = y := by
  have small {x : ℕ × ℕ} (h : x.1 * size s < 2 ^ (64 * s) ∧ x.2 * size s < 2 ^ (64 * s)) : key s x < 2 ^ (128 * s) := by
    rw [show 128 * s = 64 * s + 64 * s by omega, pow_add, key]
    have := Nat.mul_le_mul_left (2 ^ (64 * s)) (Nat.succ_le_of_lt h.2)
    rw [Nat.mul_succ] at this
    omega
  rw [Nat.mod_eq_of_lt (small first), Nat.mod_eq_of_lt (small second)] at same
  have low := congrArg (· % 2 ^ (64 * s)) same
  simp only [key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt first.1, Nat.mod_eq_of_lt second.1] at low
  rw [key, key, low, Nat.add_right_inj, Nat.mul_right_inj (by positivity)] at same
  have pos : 0 < size s := Nat.succ_pos _
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right pos low) (Nat.eq_of_mul_eq_mul_right pos same)

end QL.Pointer

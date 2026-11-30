/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Nat.Notation
import Crypto.Util.ByRecursor
import Mathlib.Tactic.Ring.RingNF

/-! # Finite sets of naturals as tries of bit masks

Union is structural, so it is commutative on the nose (it folds over a `Finset`) and the kernel evaluates it with a
few operations on numerals. -/

namespace Crypto

/-- Blocks of `2^16` naturals: block 0 as a bit mask, the blocks `2k + 1`, the blocks `2k + 2`. -/
public inductive NatSet : Type where
  | empty
  | node (mask : ℕ) (odd even : NatSet)

namespace NatSet

by_recursor
/-- The union. -/
@[expose] public def union : NatSet → NatSet → NatSet
  | empty => id
  | node a l r => fun t => t.casesOn (node a l r) fun b l' r' => node (a.lor b) (l.union l') (r.union r')

theorem empty_union (t : NatSet) : empty.union t = t := rfl
theorem union_empty (a : ℕ) (l r : NatSet) : (node a l r).union empty = node a l r := rfl
theorem node_union (a b : ℕ) (l r l' r' : NatSet) :
    (node a l r).union (node b l' r') = node (a ||| b) (l.union l') (r.union r') := rfl

attribute [local simp] empty_union union_empty node_union

by_recursor
/-- The mask `m` in block `k < 2 ^ fuel`. -/
@[expose] public def block (m : ℕ) : (fuel k : ℕ) → NatSet
  | 0 => fun _ => node m empty empty
  | fuel + 1 => fun k => k.casesOn (node m empty empty) fun k =>
    ((k.mod 2).beq 0).casesOn (node 0 empty (block m fuel (k.div 2))) (node 0 (block m fuel (k.div 2)) empty)

/-- The set of `n` alone. -/
@[expose] public def single (n : ℕ) : NatSet := block (Nat.shiftLeft 1 (n.mod 65536)) n.log2.succ (n.div 65536)

by_recursor
/-- `b + i` for each bit `i < 2^k` of `m`, before `acc`. -/
@[expose] public def bits : (k m b : ℕ) → (acc : List ℕ) → List ℕ
  | 0, m, b, acc => bif m % 2 == 0 then acc else b :: acc
  | k + 1, m, b, acc => m.casesOn acc fun m =>
    bits k ((m + 1) % 2 ^ 2 ^ k) b (bits k ((m + 1) >>> 2 ^ k) (b + 2 ^ k) acc)

by_recursor
/-- The members, block `k` listed as block `a * k + b`, before `acc`. -/
@[expose] public def listAt : NatSet → (a b : ℕ) → (acc : List ℕ) → List ℕ
  | empty, _, _, acc => acc
  | node m l r, a, b, acc => bits 16 m (65536 * b) (l.listAt (2 * a) (a + b) (r.listAt (2 * a) (2 * a + b) acc))

/-- The members. -/
@[expose] public def toList (s : NatSet) : List ℕ := s.listAt 1 0 []

public instance : Union NatSet := ⟨union⟩
public instance : EmptyCollection NatSet := ⟨empty⟩
public instance : Singleton ℕ NatSet := ⟨single⟩
public instance : Membership ℕ NatSet := ⟨fun s n => n ∈ s.toList⟩

public instance : Std.Commutative (α := NatSet) (· ∪ ·) where
  comm s t := by
    change s.union t = t.union s
    induction s generalizing t <;> cases t <;> simp [Nat.or_comm, *]

public instance : Std.Associative (α := NatSet) (· ∪ ·) where
  assoc s t u := by
    change (s.union t).union u = s.union (t.union u)
    induction s generalizing t u <;> cases t <;> cases u <;> simp [Nat.or_assoc, *]

theorem mem_bits {k m b n : ℕ} {acc : List ℕ} :
    n ∈ bits k m b acc ↔ (∃ i < 2 ^ k, m.testBit i ∧ n = b + i) ∨ n ∈ acc := by
  induction k generalizing m b acc with
  | zero =>
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [bits, h]
  | succ k ih =>
    obtain _ | m := m
    · simp [bits]
    simp only [bits, ih, ← or_assoc, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true,
      decide_eq_true_eq, Nat.pow_succ]
    refine or_congr_left ⟨?_, fun ⟨i, hi, h, e⟩ => ?_⟩
    · rintro (⟨i, hi, h, rfl⟩ | ⟨i, hi, h, rfl⟩); exacts [⟨i, by omega, h.2, rfl⟩, ⟨_, by omega, h, by omega⟩]
    · rcases Nat.lt_or_ge i (2 ^ k) with h' | h'
      exacts [.inl ⟨i, h', ⟨h', h⟩, e⟩, .inr ⟨i - 2 ^ k, by omega, by rwa [Nat.add_sub_cancel' h'], by omega⟩]

theorem mem_listAt {s : NatSet} {a b n : ℕ} {acc : List ℕ} :
    n ∈ listAt s a b acc ↔ n ∈ listAt s a b [] ∨ n ∈ acc := by
  induction s generalizing a b acc with
  | empty => simp [listAt]
  | node m l r ihl ihr =>
    simp only [listAt, mem_bits]
    rw [ihl, ihr, ihl (acc := listAt r _ _ [])]; simp only [or_assoc]

theorem mem_listAt_union (s t : NatSet) (a b n : ℕ) :
    n ∈ listAt (s.union t) a b [] ↔ n ∈ listAt s a b [] ∨ n ∈ listAt t a b [] := by
  induction s generalizing t a b with
  | empty => simp [listAt]
  | node m l r ihl ihr =>
    cases t with
    | empty => simp [listAt]
    | node m' l' r' =>
      simp only [node_union, listAt, mem_bits, Nat.testBit_or, Bool.or_eq_true, or_and_right, and_or_left, exists_or]
      rw [mem_listAt, mem_listAt (s := l), mem_listAt (s := l'), ihl, ihr]; ac_nf

theorem bits_zero (b : ℕ) (acc : List ℕ) : bits 16 0 b acc = acc := rfl

theorem listAt_block (m fuel k a b : ℕ) (h : k < 2 ^ fuel) :
    listAt (block m fuel k) a b [] = bits 16 m (65536 * (a * k + b)) [] := by
  induction fuel generalizing k a b with
  | zero => simp [Nat.lt_one_iff.1 h, block, listAt]
  | succ fuel ih =>
    obtain _ | k := k
    · simp [block, listAt]
    rw [show block m (fuel + 1) (k + 1) = bif k % 2 == 0 then node 0 (block m fuel (k / 2)) empty else
      node 0 empty (block m fuel (k / 2)) by
        rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [block, show k.mod 2 = k % 2 from rfl, h] <;> rfl]
    obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
    · simp [listAt, bits_zero, ih j _ _ (by omega)]; ring_nf
    · simp [listAt, bits_zero, show (2 * j + 1) / 2 = j by omega, ih j _ _ (by omega)]; ring_nf

theorem nodup_bits {k m b : ℕ} {acc : List ℕ} (h : acc.Nodup) (out : ∀ n ∈ acc, n < b ∨ b + 2 ^ k ≤ n) :
    (bits k m b acc).Nodup := by
  induction k generalizing m b acc with
  | zero =>
    rw [bits]; cases m % 2 == 0
    exacts [List.nodup_cons.2 ⟨fun hb => by have := out b hb; omega, h⟩, h]
  | succ k ih =>
    obtain _ | m := m
    · exact h
    refine ih (ih h fun n hn => ?_) fun n hn => ?_
    · have := out n hn; omega
    · rcases mem_bits.1 hn with ⟨i, _, _, rfl⟩ | hn
      · omega
      · have := out n hn; omega

theorem exists_of_mem_listAt {s : NatSet} {a b n : ℕ} (h : n ∈ listAt s a b []) : ∃ k, n / 65536 = a * k + b := by
  induction s generalizing a b with
  | empty => nomatch h
  | node m l r ihl ihr =>
    rcases mem_bits.1 h with ⟨i, _, _, rfl⟩ | h
    · exact ⟨0, by omega⟩
    · exact (mem_listAt.1 h).elim (fun h => (ihl h).elim fun k e => ⟨2 * k + 1, e ▸ by ring⟩)
        fun h => (ihr h).elim fun k e => ⟨2 * k + 2, e ▸ by ring⟩

theorem nodup_listAt {s : NatSet} {a b : ℕ} {acc : List ℕ} (ha : 0 < a) (h : acc.Nodup)
    (out : ∀ n ∈ acc, ∀ k, n / 65536 ≠ a * k + b) : (listAt s a b acc).Nodup := by
  induction s generalizing a b acc with
  | empty => exact h
  | node m l r ihl ihr =>
    refine nodup_bits (ihl (by omega) (ihr (by omega) h fun n hn k e => out n hn (2 * k + 2) (e ▸ by ring))
      fun n hn k e => ?_) fun n hn => ?_
    · rcases mem_listAt.1 hn with hn | hn
      · obtain ⟨k', e'⟩ := exists_of_mem_listAt hn
        have := Nat.eq_of_mul_eq_mul_left ha (show a * (2 * k + 1) = a * (2 * k' + 2) by grind)
        omega
      · exact out n hn (2 * k + 1) (e ▸ by ring)
    · rcases mem_listAt.1 hn with hn | hn
      · obtain ⟨k, e⟩ := exists_of_mem_listAt hn; omega
      · rcases mem_listAt.1 hn with hn | hn
        · obtain ⟨k, e⟩ := exists_of_mem_listAt hn; omega
        · have := out n hn 0; omega

public theorem nodup_toList (s : NatSet) : s.toList.Nodup := nodup_listAt Nat.one_pos .nil nofun

@[simp] public theorem mem_toList {s : NatSet} {n : ℕ} : n ∈ s.toList ↔ n ∈ s := Iff.rfl

@[simp] public theorem notMem_empty (n : ℕ) : n ∉ (∅ : NatSet) := List.not_mem_nil

@[simp] public theorem mem_single {m n : ℕ} : m ∈ ({n} : NatSet) ↔ m = n := by
  change m ∈ listAt (block (1 <<< (n % 65536)) n.log2.succ (n / 65536)) 1 0 [] ↔ _
  simp [listAt_block _ _ _ _ _ ((n.div_le_self _).trans_lt Nat.lt_log2_self), mem_bits, Nat.one_shiftLeft,
    Nat.testBit_two_pow, Nat.div_add_mod, Nat.mod_lt]

@[simp] public theorem mem_union {s t : NatSet} {n : ℕ} : n ∈ s ∪ t ↔ n ∈ s ∨ n ∈ t := mem_listAt_union s t 1 0 n

/-- The members of a list. -/
@[expose] public def ofList (l : List ℕ) : NatSet := l.foldr (fun v s => {v} ∪ s) ∅

@[simp] public theorem mem_ofList {l : List ℕ} {n : ℕ} : n ∈ ofList l ↔ n ∈ l := by
  unfold ofList; induction l <;> simp [*]

public theorem length_toList_le {s : NatSet} {l : List ℕ} (h : ∀ n ∈ s, n ∈ l) : s.toList.length ≤ l.length :=
  s.nodup_toList.length_le_of_subset h

end NatSet

end Crypto

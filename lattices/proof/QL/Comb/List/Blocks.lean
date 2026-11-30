/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Chunks
public import Mathlib.Data.List.SplitLengths
public import QL.Comb.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! # Blocks: a list is put together from them, or cut into them -/

public section

namespace List

variable {α β : Type*} {m n k j : ℕ}

/-! ## Concatenation -/

section
variable {l : List α}

theorem length_flatMap_of_forall {f : α → List β} (h : ∀ a ∈ l, (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  rw [length_flatMap, map_congr_left h, map_const', sum_replicate_nat]

theorem length_flatMap_le_mul {f : α → List β} (h : ∀ a ∈ l, (f a).length ≤ k) :
    (l.flatMap f).length ≤ l.length * k := by
  simpa using sum_le_length_nsmul (l.map fun a => (f a).length) k (forall_mem_map.2 h)

theorem length_flatMap_ofFn {f : α → List β} (h : ∀ a, (f a).length = k) (t : Fin n → α) :
    ((ofFn t).flatMap f).length = n * k :=
  (length_flatMap_of_forall fun a _ => h a).trans (by rw [length_ofFn])

theorem drop_flatMap_append {f : α → List β} (h : ∀ a ∈ l, (f a).length = k) (hm : m ≤ l.length) (r : List β) :
    (l.flatMap f ++ r).drop (m * k) = (l.drop m).flatMap f ++ r := by
  have e : ((l.take m).flatMap f).length = m * k := by
    rw [length_flatMap_of_forall fun a ha => h a (mem_of_mem_take ha), length_take_of_le hm]
  conv_lhs => rw [← take_append_drop m l, flatMap_append, append_assoc, drop_left' e]

/-- From the place `j k` on, the block number `j` is read first. -/
theorem drop_flatMap_append_of_lt {f : α → List β} (h : ∀ a ∈ l, (f a).length = k) (hj : j < l.length) (r : List β) :
    (l.flatMap f ++ r).drop (j * k) = f l[j] ++ ((l.drop (j + 1)).flatMap f ++ r) := by
  rw [drop_flatMap_append h hj.le, drop_eq_getElem_cons hj, flatMap_cons, append_assoc]

theorem exists_drop_flatMap_ofFn {f : α → List β} (t : Fin n → α) (h : ∀ i, (f (t i)).length = k) (r : List β)
    (i : Fin n) : ∃ s, ((ofFn t).flatMap f ++ r).drop (i * k) = f (t i) ++ s :=
  ⟨_, (drop_flatMap_append_of_lt (by simpa [mem_ofFn] using h) (by simp) r).trans (by rw [List.getElem_ofFn])⟩

theorem getElem?_flatMap_of_forall {f : α → List β} (h : ∀ a ∈ l, (f a).length = k) (hj : j < k) (i : ℕ) :
    (l.flatMap f)[i * k + j]? = l[i]?.bind fun a => (f a)[j]? := by
  rcases lt_or_ge i l.length with hi | hi
  · rw [← append_nil (l.flatMap f), ← getElem?_drop, drop_flatMap_append_of_lt h hi,
      getElem?_append_left (h _ (getElem_mem hi) ▸ hj), getElem?_eq_getElem hi, Option.bind_some]
  · rw [getElem?_eq_none hi, getElem?_eq_none, Option.bind_none]
    exact (length_flatMap_of_forall h).trans_le ((Nat.mul_le_mul_right k hi).trans (Nat.le_add_right ..))

/-- An entry of a list of blocks of one length `k`. -/
theorem getElem?_flatMap_div {f : α → List β} (h : ∀ a ∈ l, (f a).length = k) (pos : 0 < k) (i : ℕ) :
    (l.flatMap f)[i]? = l[i / k]?.bind fun a => (f a)[i % k]? := by
  rw [← getElem?_flatMap_of_forall h (Nat.mod_lt i pos), Nat.div_add_mod']

end

variable {s u : List α} {l : List (List α)}

/-! ## Pieces of given lengths -/

theorem splitLengths_flatten (l : List (List α)) (v : List α) : (l.map length).splitLengths (l.flatten ++ v) = l := by
  induction l <;> simp [*]

/-! ## Pieces of equal length -/

@[simp] theorem chunk_zero : chunk k 0 s = s.take k := by simp [chunk]

theorem chunk_succ : chunk k (j + 1) s = chunk k j (s.drop k) := by simp [chunk, Nat.add_mul, Nat.add_comm]

theorem length_chunk (h : (j + 1) * k ≤ s.length) : (chunk k j s).length = k := by
  simp only [chunk, length_take, length_drop, Nat.succ_mul] at *
  omega

theorem length_chunk_of_lt (hj : j < m) (h : m * k ≤ s.length) : (chunk k j s).length = k :=
  length_chunk ((Nat.mul_le_mul_right k hj).trans h)

theorem chunk_sublist : chunk k j s <+ s := (take_sublist ..).trans (drop_sublist ..)

@[simp] theorem length_chunks : (chunks m k s).length = m := by simp [chunks]

@[simp] theorem chunks_zero : chunks 0 k s = [] := rfl

theorem mem_chunks : u ∈ chunks m k s ↔ ∃ j < m, chunk k j s = u := by simp [chunks]

theorem chunks_succ : chunks (m + 1) k s = s.take k :: chunks m k (s.drop k) := by
  simp [chunks, range_succ_eq_map, chunk_succ]

theorem chunks_eq_splitLengths (m k : ℕ) : chunks (α := α) m k = (replicate m k).splitLengths := by
  funext s
  induction m generalizing s <;> simp [chunks_succ, replicate_succ, *]

theorem length_of_mem_chunks (h : m * k ≤ s.length) (hu : u ∈ chunks m k s) : u.length = k := by
  obtain ⟨j, hj, rfl⟩ := mem_chunks.1 hu
  exact length_chunk_of_lt hj h

theorem subset_of_mem_chunks (hu : u ∈ chunks m k s) : u ⊆ s := by
  obtain ⟨j, -, rfl⟩ := mem_chunks.1 hu
  exact chunk_sublist.subset

theorem chunks_flatten_append (h : ∀ u ∈ l, u.length = k) (v : List α) : chunks l.length k (l.flatten ++ v) = l := by
  rw [chunks_eq_splitLengths, ← map_const', ← map_congr_left h, splitLengths_flatten]

theorem chunks_flatten (h : ∀ u ∈ l, u.length = k) : chunks l.length k l.flatten = l := by
  simpa using chunks_flatten_append h []

end List

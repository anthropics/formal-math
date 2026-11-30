/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Median
public import Mathlib.Order.Interval.Set.OrdConnected
import QL.Comb.List.Count

/-! # The median of a list -/

public section

/-- If more than half of the members lie in an interval, the median lies in it. -/
theorem QL.median_mem {l : List ℚ} {I : Set ℚ} (hI : I.OrdConnected) {q : ℚ → Bool} (hq : ∀ x, q x → x ∈ I)
    (h : l.length < 2 * l.countP q) : median l ∈ I := by
  set s := l.insertionSort (· ≤ ·)
  have p : s.Perm l := List.perm_insertionSort ..
  have sorted : s.Pairwise (· ≤ ·) := List.pairwise_insertionSort ..
  rw [← p.countP_eq, ← p.length_eq] at h
  have lt : s.length / 2 < s.length := by have := s.countP_le_length (p := q); omega
  rw [show median l = s[s.length / 2] by
    rw [median, ← p.length_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]; rfl]
  obtain ⟨x, hx, qx⟩ := (List.take_sublist (s.length / 2 + 1) s).exists_of_lt_countP (p := q) (by simp; omega)
  obtain ⟨y, hy, qy⟩ := (List.drop_sublist (s.length / 2) s).exists_of_lt_countP (p := q) (by simp; omega)
  obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hx
  obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 hy
  exact hI.out (hq _ qx) (hq _ qy) ⟨sorted.rel_get_of_le (b := ⟨_, lt⟩) (a := ⟨i, by omega⟩) (by grind),
    sorted.rel_get_of_le (a := ⟨_, lt⟩) (b := ⟨_ + j, by omega⟩) (by grind)⟩

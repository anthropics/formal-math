/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Matrix.Mul
public import QL.Tactic.Small
import QL.LinAlg.Span.Rows

/-! # Combinations of the rows of an echelon form; the row space determines the pivots and the reduced forms -/

public section

variable {m n : Type*} [LinearOrder m] [LinearOrder n]

namespace QL

variable {R : Type*} [Zero R] {v : n → R} {c d : n}

/-- The first entry of `v` that is not zero stands at `c`; for a row this is `Matrix.IsLeadingEntry`. -/
@[expose] def LeadsAt (v : n → R) (c : n) : Prop := (∀ j < c, v j = 0) ∧ v c ≠ 0

theorem LeadsAt.unique (h : LeadsAt v c) (h' : LeadsAt v d) : c = d :=
  Matrix.IsLeadingEntry.unique (A := .replicateRow Unit v) (i := ()) h h'

theorem exists_leadsAt [WellFoundedLT n] (ne : v ≠ 0) : ∃ c, LeadsAt v c :=
  (Matrix.row_ne_zero_iff_exists_isLeadingEntry (A := .replicateRow Unit v) (i := ())).1 ne

end QL

namespace Matrix

open QL Submodule

section
variable {R : Type*} [Zero R] {A : Matrix m n R} {i k : m} {c d : n}

theorem IsRowEchelon.lt_of_isLeadingEntry (hA : A.IsRowEchelon) (lt : i < k) (hc : A.IsLeadingEntry i c)
    (hd : A.IsLeadingEntry k d) : c < d :=
  not_le.1 fun le => hd.2 (hA lt fun j hj => hc.1 j (hj.trans_le le))

theorem IsRowEchelon.lt_of_lt_pivot (hA : A.IsRowEchelon) (lt : c < d) (hc : A.IsLeadingEntry i c)
    (hd : A.IsLeadingEntry k d) : i < k :=
  not_le.1 fun le => le.eq_or_lt.elim (fun e => lt.ne (hc.unique (e ▸ hd)))
    fun ki => lt.not_gt (hA.lt_of_isLeadingEntry ki hd hc)

theorem IsRowEchelon.row_unique (hA : A.IsRowEchelon) (hi : A.IsLeadingEntry i c) (hk : A.IsLeadingEntry k c) : i = k :=
  le_antisymm (not_lt.1 fun lt => (hA.lt_of_isLeadingEntry lt hk hi).false)
    (not_lt.1 fun lt => (hA.lt_of_isLeadingEntry lt hi hk).false)

end

variable [Fintype m] [WellFoundedLT n]

namespace IsRowEchelon

/-- Up to the leading entry of the first row that occurs, a combination of the rows is a multiple of this row. -/
theorem exists_first {R : Type*} [Semiring R] {A : Matrix m n R} (hA : A.IsRowEchelon) {z : m → R}
    (occurs : ∃ i, z i ≠ 0 ∧ A i ≠ 0) : ∃ l c, A.IsLeadingEntry l c ∧ z l ≠ 0 ∧
      (∀ i, z i ≠ 0 → A i ≠ 0 → l ≤ i) ∧ ∀ k ≤ c, (z ᵥ* A) k = z l * A l k := by
  obtain ⟨l, hl, first⟩ := wellFounded_lt.has_min {i | z i ≠ 0 ∧ A i ≠ 0} occurs
  obtain ⟨c, hc⟩ := exists_leadsAt hl.2
  refine ⟨l, c, hc, hl.1, fun i hz hi => not_lt.1 (first i ⟨hz, hi⟩), fun k hk =>
    Fintype.sum_eq_single (f := fun i => z i * A i k) l fun i ne => ?_⟩
  rcases ne.lt_or_gt with lt | lt
  · rcases not_and_or.1 (first i · lt) with zero | zero <;> simp [not_not.1 zero]
  · simp [hA lt fun j hj => hc.1 j (hj.trans_le hk)]

variable {R : Type*} [CommRing R] [NoZeroDivisors R] {A B : Matrix m n R} (hA : A.IsRowEchelon)
include hA

theorem linearIndependent (ne : ∀ i, A i ≠ 0) : LinearIndependent R A.row := by
  by_contra dep
  obtain ⟨z, hz, zero⟩ := not_linearIndependent_row_iff.1 dep
  obtain ⟨l, c, hc, hl, -, entry⟩ := hA.exists_first ((Function.ne_iff.1 hz).imp fun i hi => ⟨hi, ne i⟩)
  exact mul_ne_zero hl hc.2 ((entry c le_rfl).symm.trans (congrFun zero c))

/-- A vector of the row space begins in a pivot column, with a multiple of the pivot. -/
theorem exists_pivot {v : n → R} (hv : v ∈ span R (Set.range A)) {c : n} (hc : LeadsAt v c) :
    ∃ l, A.IsLeadingEntry l c ∧ A l c ∣ v c := by
  obtain ⟨z, rfl⟩ := (range_vecMulLinear A).ge hv
  obtain ⟨l, d, hd, ne, -, entry⟩ := hA.exists_first (z := z) <| by
    by_contra! zero
    exact hc.2 (Fintype.sum_eq_zero (fun i => z i * A i c) fun i => by by_cases h : z i = 0 <;> simp [h, zero i])
  obtain rfl := hc.unique ⟨fun k lt => (entry k lt.le).trans (by rw [hd.1 k lt, mul_zero]),
    (entry d le_rfl).trans_ne (mul_ne_zero ne hd.2)⟩
  exact ⟨l, hd, Dvd.intro_left _ (entry c le_rfl).symm⟩

variable (hB : B.IsRowEchelon) (h : span R (Set.range A) = span R (Set.range B))
include hB h

/-- The row space determines the places of the pivots. -/
theorem isLeadingEntry_of_span_eq {l c} (hc : A.IsLeadingEntry l c) : B.IsLeadingEntry l c := by
  induction l using WellFoundedLT.induction generalizing A B c with | ind l ih => ?_
  obtain ⟨k, hk, -⟩ := hB.exists_pivot (h ▸ subset_span ⟨l, rfl⟩) hc
  rcases lt_trichotomy k l with lt | rfl | lt
  · exact (lt.ne (hA.row_unique (ih k lt hB hA h.symm hk) hc)).elim
  · exact hk
  · obtain ⟨d, hd⟩ := exists_leadsAt (mt (hB.row_eq_zero_of_lt lt) hk.row_ne_zero)
    obtain ⟨i, hi, -⟩ := hA.exists_pivot (h ▸ subset_span ⟨l, rfl⟩) hd
    have earlier := hA.lt_of_lt_pivot (hB.lt_of_isLeadingEntry lt hd hk) hi hc
    exact (earlier.ne (hB.row_unique (ih i earlier hA hB h hi) hd)).elim

/-- Two echelon forms of one row space are equal if entries in a pivot column that differ by a multiple of both pivots
are equal. -/
theorem eq_of_span_eq (reduced : ∀ i l c, A.IsLeadingEntry l c → B.IsLeadingEntry l c → A l c ∣ A i c - B i c →
    B l c ∣ A i c - B i c → A i c = B i c) : A = B := by
  refine funext fun i => sub_eq_zero.1 (by_contra fun ne => ?_)
  obtain ⟨c, hc⟩ := exists_leadsAt ne
  have mem : A i - B i ∈ span R (Set.range A) := sub_mem (subset_span ⟨i, rfl⟩) (h ▸ subset_span ⟨i, rfl⟩)
  obtain ⟨l, hl, dvd⟩ := hA.exists_pivot mem hc
  obtain ⟨k, hk, dvd'⟩ := hB.exists_pivot (h ▸ mem) hc
  obtain rfl := hB.row_unique hk (hA.isLeadingEntry_of_span_eq hB h hl)
  exact hc.2 (sub_eq_zero.2 (reduced i k c hl hk dvd dvd'))

end IsRowEchelon

theorem IsReducedRowEchelon.eq_of_span_eq {K : Type*} [Field K] {A B : Matrix m n K} (hA : A.IsReducedRowEchelon)
    (hB : B.IsReducedRowEchelon) (h : span K (Set.range A) = span K (Set.range B)) : A = B := by
  refine hA.isRowEchelon.eq_of_span_eq hB.isRowEchelon h fun i l c hl hl' _ _ => ?_
  rcases eq_or_ne i l with rfl | ne
  · rw [hA.eq_one hl, hB.eq_one hl']
  · rw [hA.eq_zero_of_ne_of_isLeadingEntry ne hl, hB.eq_zero_of_ne_of_isLeadingEntry ne hl']

end Matrix

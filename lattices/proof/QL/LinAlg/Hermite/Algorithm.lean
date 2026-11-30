/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Linear
public import QL.LinAlg.Integer.Basis
import QL.Comb.List.Family
import QL.LinAlg.Span.Triangular

/-! # An algorithm for Hermite normal forms

The state is a square matrix whose row `k` is zero or has its pivot in column `k`. A new generator is inserted column by
column with the extended Euclidean algorithm; then the entries above the pivots are reduced. After each generator the
nonzero rows are the Hermite normal form of the subgroup spanned so far. -/

public section

namespace QL

open Matrix Submodule

namespace Hnf

variable {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℤ) (v : Fin ν → ℤ)

/-- The entry `k` of `v` is cleared by the row `k`. -/
@[expose] def elim (k : Fin ν) : Fin ν → ℤ :=
  if v k = 0 then v else (H k k / (H k k).gcd (v k)) • v - (v k / (H k k).gcd (v k)) • H k

/-- What is left of `v` after the first `m` columns. -/
@[expose] def rest (m : ℕ) : Fin ν → ℤ := ((List.finRange ν).take m).foldl (elim H) v

/-- The row `k` after the entry `k` of `v` is cleared. -/
@[expose] def join (k : Fin ν) : Fin ν → ℤ :=
  if v k = 0 then H k else (H k k).gcdA (v k) • H k + (H k k).gcdB (v k) • v

/-- An echelon form for the rows of `H` and `v`. -/
@[expose] def insertRow : Matrix (Fin ν) (Fin ν) ℤ := of fun k => join H (rest H v k) k

/-- The entry `k` of a row `l < k` is reduced modulo the pivot. -/
@[expose] def reduceEntry (l : Fin ν) (c : Fin ν → ℤ) (k : Fin ν) : Fin ν → ℤ :=
  if l < k then c - (c k / H k k) • H k else c

/-- The entries above the pivots are reduced. -/
@[expose] def reduceAbove : Matrix (Fin ν) (Fin ν) ℤ := of fun l => (List.finRange ν).foldl (reduceEntry H l) (H l)

/-- The state after the generators `l`. -/
@[expose] def padded (l : List (Fin ν → ℤ)) : Matrix (Fin ν) (Fin ν) ℤ :=
  l.foldl (fun H v => reduceAbove (insertRow H v)) 0

/-- The columns with a pivot. -/
@[expose] def pivots : List (Fin ν) := (List.finRange ν).filter fun k => H k k ≠ 0

/-- The invariant of the state: row `k` is zero or has a positive pivot in column `k`. -/
structure IsEchelon : Prop where
  upper : H.IsUpperTriangular
  nonneg : ∀ k, 0 ≤ H k k
  row : ∀ k, H k k = 0 → H k = 0

/-- The entries above the pivots are reduced. -/
@[expose] def IsReduced : Prop := ∀ k l, l < k → H k k ≠ 0 → 0 ≤ H l k ∧ H l k < H k k

variable {H v}

private theorem rest_succ (k : Fin ν) : rest H v (k + 1) = elim H (rest H v k) k := by
  rw [rest, List.take_succ_eq_append_getElem (by simp), List.foldl_append]
  simp [rest]

private theorem rest_zero (h : IsEchelon H) {m : ℕ} (hm : m ≤ ν) (c : Fin ν) (hc : c < m) : rest H v m c = 0 := by
  induction m with | zero => simp at hc | succ m ih => ?_
  rw [rest_succ ⟨m, hm⟩, elim]
  generalize rest H v m = x at ih ⊢
  rcases (show c < ⟨m, hm⟩ ∨ ⟨m, hm⟩ = c by simp only [Fin.lt_def, Fin.ext_iff]; omega) with a | e
  · split_ifs <;> simp [ih (by omega) a, h.upper a]
  rw [e]
  split_ifs with e
  · exact e
  · have left := Int.ediv_mul_cancel (Int.gcd_dvd_left (H c c) (x c))
    have right := Int.ediv_mul_cancel (Int.gcd_dvd_right (H c c) (x c))
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    grind

private theorem IsEchelon.insertRow (h : IsEchelon H) : IsEchelon (insertRow H v) := by
  have pivot_pos (k : Fin ν) (e : rest H v k k ≠ 0) : 0 < Hnf.insertRow H v k k := by
    have gcd_eq := Int.gcd_eq_gcd_ab (H k k) (rest H v k k)
    have gcd_pos := Int.gcd_pos_of_ne_zero_right (H k k) e
    simp only [Hnf.insertRow, join, of_apply, ite_eq_right e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    grind
  have unchanged (k : Fin ν) (e : rest H v k k = 0) : Hnf.insertRow H v k = H k := ite_eq_left e
  refine ⟨fun k c hc => ?_, fun k => ?_, fun k => ?_⟩
  · simp only [Hnf.insertRow, join, of_apply]
    split_ifs <;> simp [h.upper hc, rest_zero h k.2.le c hc]
  · exact (em _).elim (fun e => unchanged k e ▸ h.nonneg k) fun e => (pivot_pos k e).le
  · exact (em _).elim (fun e => unchanged k e ▸ h.row k) fun e e' => absurd e' (pivot_pos k e).ne'

/-- The pair (row `k`, `v`) changes by an invertible matrix. -/
private theorem mem_iff (k : Fin ν) (L : Submodule ℤ (Fin ν → ℤ)) :
    join H v k ∈ L ∧ elim H v k ∈ L ↔ H k ∈ L ∧ v ∈ L := by
  rw [join, elim]
  split_ifs with e
  · rfl
  have bezout :
      (H k k).gcdA (v k) * (H k k / (H k k).gcd (v k)) + (H k k).gcdB (v k) * (v k / (H k k).gcd (v k)) = 1 := by
    refine mul_left_cancel₀ (Int.natCast_ne_zero.2 (Int.gcd_pos_of_ne_zero_right (H k k) e).ne') ?_
    have gcd_eq := Int.gcd_eq_gcd_ab (H k k) (v k)
    have left := Int.ediv_mul_cancel (Int.gcd_dvd_left (H k k) (v k))
    have right := Int.ediv_mul_cancel (Int.gcd_dvd_right (H k k) (v k))
    grind
  generalize H k k / _ = a, v k / _ = b, (H k k).gcdA _ = x, (H k k).gcdB _ = y at bezout ⊢
  have same := span_comb_of_isUnit (U := !![x, y; -b, a]) (by simp [bezout]) ![H k, v]
  simpa [span_le, Set.range_subset_iff, -Matrix.range_cons, comb_apply, neg_add_eq_sub] using congr($same ≤ L)

private theorem IsEchelon.rowSpan_insertRow (h : IsEchelon H) :
    rowSpan (Hnf.insertRow H v) = rowSpan H ⊔ span ℤ {v} := by
  have columns (L : Submodule ℤ (Fin ν → ℤ)) (m) (hm : m ≤ ν) :
      (∀ k : Fin ν, k < m → Hnf.insertRow H v k ∈ L) ∧ rest H v m ∈ L ↔ (∀ k : Fin ν, k < m → H k ∈ L) ∧ v ∈ L := by
    induction m with
    | zero => simp [rest]
    | succ m ih =>
      have split (p : Fin ν → Prop) : (∀ k : Fin ν, k < m + 1 → p k) ↔ (∀ k : Fin ν, k < m → p k) ∧ p ⟨m, hm⟩ :=
        ⟨fun h => ⟨fun k hk => h k (by omega), h _ (by simp)⟩, fun h k hk =>
          (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (h.1 k) fun e => (Fin.ext e : k = ⟨m, hm⟩) ▸ h.2⟩
      have column := mem_iff (H := H) (v := rest H v m) ⟨m, hm⟩ L
      have earlier := ih (by omega)
      rw [split, split, rest_succ ⟨m, hm⟩, show Hnf.insertRow H v ⟨m, hm⟩ = join H (rest H v m) ⟨m, hm⟩ from rfl]
      grind
  refine eq_of_forall_ge_iff fun L => ?_
  simpa [spannedLattice_le, show rest H v ν = 0 from funext fun c => rest_zero h le_rfl c c.2]
    using! columns L ν le_rfl

/-- Division with remainder by the rows in the list `L`, in their pivot columns. -/
theorem IsEchelon.foldl_reduce (h : IsEchelon H) {L : List (Fin ν)} (hL : L.Pairwise (· < ·)) (y c : Fin ν → ℤ)
    (hc : c = L.foldl (fun y k => y - (y k / H k k) • H k) y) :
    y - c ∈ span ℤ (H.row '' {k | k ∈ L}) ∧ (∀ i, (∀ k ∈ L, i < k) → c i = y i) ∧ (y = 0 → c = 0) ∧
      ∀ k ∈ L, H k k ≠ 0 → 0 ≤ c k ∧ c k < H k k := by
  induction L generalizing y with
  | nil => simp [hc]
  | cons a L ih =>
    obtain ⟨mem, same, zero, reduced⟩ := ih hL.tail _ hc
    refine ⟨?_, fun i hi => ?_, fun e => zero (by simp [e]), List.forall_mem_cons.2 ⟨fun ne => ?_, reduced⟩⟩
    · have row : H a ∈ span ℤ (H.row '' {k | k ∈ a :: L}) := subset_span ⟨a, List.mem_cons_self, rfl⟩
      rw [← sub_add_cancel (y - c) ((y a / H a a) • H a), sub_right_comm]
      exact add_mem (span_mono (Set.image_mono fun _ => List.mem_cons_of_mem a) mem) (smul_mem _ _ row)
    · simpa [h.upper (hi a (by simp))] using same i fun k hk => hi k (by simp [hk])
    · have rem : c a = y a % H a a := by simp [same a (List.pairwise_cons.1 hL).1, Int.emod_def, mul_comm]
      exact rem ▸ ⟨Int.emod_nonneg _ ne, Int.emod_lt_of_pos _ ((h.nonneg a).lt_of_ne' ne)⟩

private theorem IsEchelon.reduceAbove (h : IsEchelon H) :
    IsEchelon (reduceAbove H) ∧ IsReduced (reduceAbove H) ∧ rowSpan (reduceAbove H) = rowSpan H := by
  have row (l) := h.foldl_reduce ((List.pairwise_lt_finRange ν).filter (l < ·)) (H l) (Hnf.reduceAbove H l)
    (by simp only [List.foldl_filter, decide_eq_true_eq]; rfl)
  have same (l c) (hc : c ≤ l) : Hnf.reduceAbove H l c = H l c :=
    (row l).2.1 c fun k hk => hc.trans_lt (by simpa using hk)
  have diff (l) : H l - Hnf.reduceAbove H l ∈ span ℤ (H.row '' Set.Ioi l) :=
    span_mono (Set.image_mono fun k hk => by simpa using hk) (row l).1
  refine ⟨⟨fun k c hc => (same k c hc.le).trans (h.upper hc), fun k => same k k le_rfl ▸ h.nonneg k,
    fun k e => (row k).2.2.1 (h.row k (same k k le_rfl ▸ e))⟩,
    fun k l hl => same k k le_rfl ▸ (row l).2.2.2 k (by simpa), ?_⟩
  exact span_range_eq_of_sub_mem (ι := (Fin ν)ᵒᵈ) diff

theorem padded_spec (l : List (Fin ν → ℤ)) :
    IsEchelon (padded l) ∧ IsReduced (padded l) ∧ rowSpan (padded l) = span ℤ {x | x ∈ l} := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨⟨fun _ _ _ => rfl, fun _ => le_rfl, fun _ _ => rfl⟩, fun _ _ _ e => absurd rfl e,
      (le_bot_iff.1 (spannedLattice_le.2 fun _ => rfl)).trans (by simp)⟩
  | append_singleton l v ih =>
    obtain ⟨echelon, -, span_eq⟩ := ih
    have inserted := (echelon.insertRow (v := v)).reduceAbove
    rw [echelon.rowSpan_insertRow, span_eq, sup_comm, ← span_insert, ← List.setOfPred_mem_concat] at inserted
    rwa [padded, List.foldl_concat]

private theorem IsEchelon.isHNF (h : IsEchelon H) (h' : IsReduced H) :
    IsHNF (H.submatrix (pivots H).get id) ∧ rowSpan (H.submatrix (pivots H).get id) = rowSpan H := by
  have mono : StrictMono (pivots H).get := ((List.pairwise_lt_finRange ν).filter _).sortedLT.strictMono_get
  have ne (i) : H ((pivots H).get i) ((pivots H).get i) ≠ 0 := by simpa using (List.mem_filter.1 (List.get_mem _ i)).2
  refine ⟨⟨_, mono, fun i => ⟨fun _ lt => h.upper lt, (h.nonneg _).lt_of_ne' (ne i),
    fun l e => h' _ _ (mono e) (ne i)⟩⟩,
    le_antisymm (spannedLattice_le.2 fun i => mem_spannedLattice_self H.row _) (spannedLattice_le.2 fun k => ?_)⟩
  by_cases e : H k k = 0
  · exact Set.mem_of_eq_of_mem (h.row k e) (zero_mem _)
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (show k ∈ pivots H by simp [pivots, e])
    exact mem_spannedLattice_self (H.submatrix (pivots H).get id).row i

/-- The rows with a pivot are in Hermite normal form and span what the generators span. -/
theorem isHNF_padded (l : List (Fin ν → ℤ)) : IsHNF ((padded l).submatrix (pivots (padded l)).get id) ∧
    rowSpan ((padded l).submatrix (pivots (padded l)).get id) = span ℤ {x | x ∈ l} :=
  have ⟨h, h', e⟩ := padded_spec l
  e ▸ h.isHNF h'

end Hnf

end QL

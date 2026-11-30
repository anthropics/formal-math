/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tasks.Hermite
public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
public import PaperDefs.Common.Lattices

/-! # The Hermite normal form over an ordered ring in the row convention, over `ℤ` in the column convention -/

public section

namespace QL

open Matrix

/-- `T` is in Hermite normal form with pivot columns `j₁ < ⋯ < j_r`. -/
structure IsHNFWith {r ν : ℕ} {R : Type} [Zero R] [Preorder R] (T : Matrix (Fin r) (Fin ν) R) (j : Fin r → Fin ν) :
    Prop where
  mono : StrictMono j
  zero : ∀ i k, k < j i → T i k = 0
  pos : ∀ i, 0 < T i (j i)
  above : ∀ i l, l < i → 0 ≤ T l (j i) ∧ T l (j i) < T i (j i)

theorem IsHNF.exists_with {r ν : ℕ} {T : Matrix (Fin r) (Fin ν) ℤ} (h : IsHNF T) : ∃ j, IsHNFWith T j :=
  h.imp fun _ ⟨mono, rows⟩ => ⟨mono, fun i => (rows i).1, fun i => (rows i).2.1, fun i => (rows i).2.2⟩

theorem IsHNFWith.isHNF {r ν : ℕ} {T : Matrix (Fin r) (Fin ν) ℤ} {j} (h : IsHNFWith T j) : IsHNF T :=
  ⟨j, h.mono, fun i => ⟨h.zero i, h.pos i, h.above i⟩⟩

variable {R : Type} [CommRing R] [LinearOrder R] {r ν n : ℕ} {T : Matrix (Fin r) (Fin ν) R} {j : Fin r → Fin ν}

namespace IsHNFWith

variable (h : IsHNFWith T j)
include h

theorem isLeadingEntry (i) : T.IsLeadingEntry i (j i) := ⟨h.zero i, (h.pos i).ne'⟩

/-- An entry that is not zero stands at or after the pivot of its row. -/
theorem pivot_le {i c} (ne : T i c ≠ 0) : j i ≤ c := not_lt.1 (mt (h.zero i c) ne)

theorem isRowEchelon : T.IsRowEchelon := fun i k lt c hc =>
  h.zero k c ((not_lt.1 fun a => (h.pos i).ne' (hc _ a)).trans_lt (h.mono lt))

/-- The first rows, if their pivots lie in the first columns. -/
theorem head {r' ν' : ℕ} (hr : r' ≤ r) (hν : ν' ≤ ν) (lt : ∀ i, j (.castLE hr i) < ν') :
    IsHNFWith (T.submatrix (Fin.castLE hr) (Fin.castLE hν)) fun i => ⟨_, lt i⟩ :=
  ⟨fun _ _ e => h.mono e, fun _ _ e => h.zero _ _ e, fun _ => h.pos _, fun _ _ e => h.above _ _ e⟩

/-- The entries in a pivot column lie between `0` and the pivot. -/
theorem le_pivot (i l : Fin r) : 0 ≤ T i (j l) ∧ T i (j l) ≤ T l (j l) := by
  rcases lt_trichotomy i l with e | rfl | e
  · exact (h.above l i e).imp_right le_of_lt
  · exact ⟨(h.pos i).le, le_rfl⟩
  · simpa [h.zero i (j l) (h.mono e)] using (h.pos l).le

/-- P01, proof of Lemma C.1 (a), second sentence: in a pivot column every entry is at most the pivot. -/
theorem abs_le_pivot [IsOrderedAddMonoid R] (i l : Fin r) : |T i (j l)| ≤ T l (j l) :=
  (abs_of_nonneg (h.le_pivot i l).1).trans_le (h.le_pivot i l).2

/-- P01, proof of Lemma C.1 (a), second sentence: the product of the pivots is a minor `Δ₀`. -/
theorem prod_pivot : ∏ l, T l (j l) = (T.submatrix id j).det :=
  (det_of_isUpperTriangular fun i _ hk => h.zero i _ (h.mono hk)).symm

/-- P01, proof of Lemma C.1 (a), second sentence: `Δ₀ > 0`. -/
theorem minor_pos [IsStrictOrderedRing R] : 0 < (T.submatrix id j).det :=
  h.prod_pivot ▸ Finset.prod_pos fun l _ => h.pos l

omit h in
/-- A strictly increasing map that fixes zero, as a cast or the product with a positive number. -/
theorem map_iff {S : Type} [Zero S] [LinearOrder S] {f : R → S} (mono : StrictMono f) (zero : f 0 = 0) :
    IsHNFWith (T.map f) j ↔ IsHNFWith T j := by
  have eq {x} : f x = 0 ↔ x = 0 := zero ▸ mono.injective.eq_iff
  have lt {x} : 0 < f x ↔ 0 < x := zero ▸ mono.lt_iff_lt
  have le {x} : 0 ≤ f x ↔ 0 ≤ x := zero ▸ mono.le_iff_le
  exact ⟨fun h => ⟨h.mono, fun i k hk => eq.1 (h.zero i k hk), fun i => lt.1 (h.pos i),
      fun i l hl => (h.above i l hl).imp le.1 mono.lt_iff_lt.1⟩,
    fun h => ⟨h.mono, fun i k hk => eq.2 (h.zero i k hk), fun i => lt.2 (h.pos i),
      fun i l hl => (h.above i l hl).imp le.2 mono.lt_iff_lt.2⟩⟩

omit h in
theorem smul_iff [IsStrictOrderedRing R] {c : R} (hc : 0 < c) : IsHNFWith (c • T) j ↔ IsHNFWith T j :=
  map_iff (strictMono_mul_left_of_pos hc) (mul_zero c)

end IsHNFWith

/-! ## The column convention -/

theorem rowForm_rowForm {α : Type} (H : Matrix (Fin n) (Fin n) α) : rowForm (rowForm H) = H := by
  ext i j
  simp [rowForm]

omit [LinearOrder R] in
theorem rowForm_mul (H H' : Matrix (Fin n) (Fin n) R) : rowForm (H * H') = rowForm H' * rowForm H := by
  rw [rowForm, rowForm, rowForm, ← transpose_mul, submatrix_mul _ _ _ Fin.rev _ Fin.rev_bijective]

theorem isHNFWith_rowForm {H : Matrix (Fin n) (Fin n) ℤ} : IsHNFWith (rowForm H) id ↔ IsHermiteForm H := by
  refine ⟨fun h => ⟨fun i j hj => ?_, fun i => ?_, fun i j hj => ?_⟩, fun h => ⟨strictMono_id,
    fun i k hk => h.upper _ _ (Fin.rev_lt_rev.2 hk), fun i => h.pos _,
    fun i l hl => h.reduced _ _ (Fin.rev_lt_rev.2 hl)⟩⟩
  · simpa [rowForm] using h.zero j.rev i.rev (Fin.rev_lt_rev.2 hj)
  · simpa [rowForm] using h.pos i.rev
  · simpa [rowForm] using h.above i.rev j.rev (Fin.rev_lt_rev.2 hj)

omit [LinearOrder R] in
theorem det_rowForm (H : Matrix (Fin n) (Fin n) R) : (rowForm H).det = H.det :=
  (det_transpose _).trans (det_submatrix_equiv_self Fin.revPerm H)

namespace IsHermiteForm

variable {H : Matrix (Fin n) (Fin n) ℤ} (h : IsHermiteForm H)
include h

theorem det_eq : H.det = ∏ i, H i i :=
  (det_rowForm H).symm.trans ((isHNFWith_rowForm.2 h).prod_pivot.symm.trans
    (Equiv.prod_comp Fin.revPerm fun i => H i i))

theorem nonneg (i j) : 0 ≤ H i j := by simpa [rowForm] using ((isHNFWith_rowForm.2 h).le_pivot j.rev i.rev).1

theorem det_pos : 0 < H.det := det_rowForm H ▸ (isHNFWith_rowForm.2 h).minor_pos

theorem det_ne_zero : H.det ≠ 0 := h.det_pos.ne'

end IsHermiteForm

end QL

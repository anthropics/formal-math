/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Hermite.Basic
import Mathlib.Data.Nat.Size
import Mathlib.LinearAlgebra.Matrix.IsDiag
import QL.LinAlg.Gram.Minors

/-! # Smith normal forms of nonsingular matrices

A matrix `H` in Hermite normal form is replaced by the Hermite normal form of `(E H)ᵀ`, where `E` adds to each row all
later rows. The leading minors of the new matrix divide those of `H`; if none drops in two rounds, a Smith normal form
is reached. -/

public section

namespace QL

open Matrix Module

variable {n : ℕ}

namespace Smith

/-- The matrix that adds to each row all later rows. -/
@[expose] def ones (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := of fun i j => if i ≤ j then 1 else 0

/-- One round on the middle matrix. -/
@[expose] noncomputable def next (H : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ := hnf (ones n * H)ᵀ

/-- One round; the product `U H V` is transposed. -/
@[expose] noncomputable def step (s : Triple n n) : Triple n n :=
  (s.2.2ᵀ * hnfTransform (ones n * s.2.1)ᵀ, next s.2.1, (s.1 * (ones n).adjugate)ᵀ)

/-- The number of rounds. -/
@[expose] def rounds (A : Matrix (Fin n) (Fin n) ℤ) : ℕ := 2 * (n * A.det.natAbs.size + 1)

/-- The state before the first round. -/
@[expose] noncomputable def start (A : Matrix (Fin n) (Fin n) ℤ) : Triple n n := (hnfTransform A, hnf A, 1)

/-- `A = U S V` for a nonsingular matrix `A`. -/
@[expose] noncomputable def square (A : Matrix (Fin n) (Fin n) ℤ) : Triple n n := step^[rounds A] (start A)

variable {H A : Matrix (Fin n) (Fin n) ℤ}

theorem det_ones : (ones n).det = 1 := by
  rw [det_of_isUpperTriangular fun i j h => by simpa [ones] using h]
  simp [ones]

/-- The inverse of `ones` subtracts from each row the next one. -/
theorem adjugate_ones : (ones n).adjugate = 1 - of fun i j => if i.1 + 1 = j.1 then 1 else 0 := by
  let S : Matrix (Fin n) (Fin n) ℤ := of fun i j => if i.1 + 1 = j.1 then 1 else 0
  have shift (i j) : (ones n * S) i j = if i < j then 1 else 0 := by
    rcases j with ⟨_ | j, hj⟩
    · simp [mul_apply, S, Fin.lt_def, -Fin.val_fin_lt]
    · rw [mul_apply, Finset.sum_eq_single_of_mem ⟨j, by omega⟩ (Finset.mem_univ _) fun l _ hl => ?_]
      · simp only [ones, S, of_apply, Fin.le_def, Fin.lt_def, Nat.lt_succ_iff, ite_true, mul_one]
      · simp [S, Fin.val_ne_of_ne hl]
  have inverse : ones n * (1 - S) = 1 := by
    ext i j
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, shift]
    rcases lt_trichotomy i j with h | rfl | h <;> simp [ones, *, le_of_lt, ne_of_lt, ne_of_gt, not_le_of_gt, lt_asymm]
  simpa [← Matrix.mul_assoc, adjugate_mul, det_ones] using (congrArg ((ones n).adjugate * ·) inverse).symm

theorem linearIndependent_ones_mul (h : IsHNF H) : LinearIndependent ℤ (ones n * H)ᵀ.row :=
  linearIndependent_rows_of_det_ne_zero (A := (ones n * H)ᵀ) (by simpa [det_ones] using h.det_pos.ne')

theorem isHNF_next (h : IsHNF H) : IsHNF (next H) := isHNF_hnf (linearIndependent_ones_mul h)

private theorem ones_mul_apply (h : IsHNF H) {i j : Fin n} (e : j ≤ i) : (ones n * H) i j = H i j := by
  rw [mul_apply, Finset.sum_eq_single i (fun l _ hl => ?_) (by simp)]
  · simp [ones]
  · by_cases a : i ≤ l
    · rw [(isHNF_iff_id.1 h).zero l j (e.trans_lt (lt_of_le_of_ne a hl.symm)), mul_zero]
    · simp [ones, a]

/-- The leading minor of a triangular matrix. -/
private def minorAt (H : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) : ℤ := ∏ i ∈ Finset.Iic k, H i i

private theorem minorAt_pos (h : IsHNF H) (k) : 0 < minorAt H k :=
  Finset.prod_pos fun i _ => (isHNF_iff_id.1 h).pos i

private theorem det_lead_eq {X : Matrix (Fin n) (Fin n) ℤ} (h : X.IsUpperTriangular) (k : Fin n) :
    (lead X k.2).det = minorAt X k := by
  rw [det_of_isUpperTriangular (M := lead X k.2) fun _ _ lt => h lt]
  exact Finset.prod_bij (fun i _ => i.castLE k.2) (fun i _ => Finset.mem_Iic.2 (Nat.le_of_lt_succ i.2)) (by simp)
    (fun a ha => ⟨⟨a, Nat.lt_succ_of_le ((Finset.mem_Iic (a := k)).1 ha)⟩, Finset.mem_univ _, rfl⟩) fun _ _ => rfl

/-- The leading minors of the new matrix divide those of `H`. -/
private theorem minorAt_next_dvd (h : IsHNF H) (k) : minorAt (next H) k ∣ minorAt H k := by
  have upper : (next H).IsUpperTriangular := fun _ _ => (isHNF_iff_id.1 (isHNF_next h)).zero _ _
  have old : (lead (ones n * H)ᵀ k.2).det = minorAt H k :=
    (det_transpose (lead (ones n * H) k.2)).trans <| (det_lead_eq
      (fun i j lt => (ones_mul_apply h lt.le).trans ((isHNF_iff_id.1 h).zero i j lt)) k).trans
      (Finset.prod_congr rfl fun i _ => ones_mul_apply h le_rfl)
  rw [← old, ← hnfTransform_mul (linearIndependent_ones_mul h), ← next, lead_mul _ upper, det_mul, det_lead_eq upper]
  exact dvd_mul_left ..

section
variable (h : IsHNF H) (e : ∀ i, next H i i = H i i)
include h

/-- Up to a row above which the new matrix is diagonal, a combination of its rows is read off the diagonal. -/
private theorem vecMul_next_apply {i c : Fin n} (above : ∀ l < i, ∀ j, l ≠ j → next H l j = 0) (hc : c ≤ i)
    (z : Fin n → ℤ) : (z ᵥ* next H) c = z c * next H c c :=
  Fintype.sum_eq_single c fun l ne => mul_eq_zero_of_right _
    (ne.lt_or_gt.elim (fun lt => above l (lt.trans_le hc) c ne) ((isHNF_iff_id.1 (isHNF_next h)).zero l c))

private theorem exists_vecMul_next (i) : ∃ z, z ᵥ* next H = (ones n * H)ᵀ i :=
  mem_span_row.1 ((rowSpan_hnf (linearIndependent_ones_mul h)).ge (mem_spannedLattice_self _ i))

/-- From the row `i` of `(E H)ᵀ` the diagonal rows above remove all entries but the last. -/
private theorem single_mem {i : Fin n} (above : ∀ l < i, ∀ j, l ≠ j → next H l j = 0) :
    Pi.single i (H i i) ∈ rowSpan (next H) := by
  obtain ⟨z, hz⟩ := exists_vecMul_next h i
  convert sub_mem (mem_span_row.2 ⟨z, hz⟩)
    (sum_mem fun l (_ : l ∈ Finset.Iio i) => Submodule.smul_mem _ (z l) (mem_spannedLattice_self (next H) l))
  ext c
  have removed : (∑ l ∈ Finset.Iio i, z l • next H l) c = if c < i then z c * next H c c else 0 := by
    simpa using Finset.sum_eq_ite (s := .Iio i) (f := fun l => z l * next H l c) c fun l hl ne =>
      mul_eq_zero_of_right _ (above l (Finset.mem_Iio.1 hl) c ne)
  rw [Pi.sub_apply, removed]
  rcases lt_trichotomy c i with lt | rfl | lt
  · rw [← hz, vecMul_next_apply h above lt.le]
    simp [lt, lt.ne]
  · simp [ones_mul_apply h]
  · simp [lt.not_gt, lt.ne', ones_mul_apply h lt.le, (isHNF_iff_id.1 h).zero c i lt]

include e

/-- If the diagonal stays, the new matrix is diagonal: the rest of a row is a reduced vector of the row span. -/
private theorem isDiag_next : (next H).IsDiag := by
  have h' := isHNF_iff_id.1 (isHNF_next h)
  intro i
  induction i using WellFoundedLT.induction with | ind i ih => ?_
  let rest : Fin n → ℤ := next H i - Pi.single i (H i i)
  have reduced (c) : 0 ≤ rest c ∧ rest c < next H c c := by
    have pos : 0 < next H c c := h'.pos c
    rcases lt_trichotomy c i with lt | rfl | lt
    · simpa [rest, lt.ne, h'.zero i c lt] using pos
    · simpa [rest, ← e] using pos
    · simpa [rest, lt.ne'] using h'.above c i lt
  have zero := ((isHNF_next h).existsUnique_rep 0).unique (y₂ := 0)
    ⟨reduced, by simpa [rest] using! sub_mem (single_mem h ih) (mem_spannedLattice_self _ i)⟩
    ⟨fun c => ⟨le_rfl, h'.pos c⟩, by simp⟩
  exact fun j ne => by simpa [rest, ne.symm] using congrFun zero j

private theorem diag_dvd (i j) : H i i ∣ (ones n * H) i j := by
  obtain ⟨z, hz⟩ := exists_vecMul_next h j
  exact ⟨z i, by rw [mul_comm, ← e, ← vecMul_next_apply h (fun _ _ _ ne => isDiag_next h e ne) le_rfl, hz]; rfl⟩

end

/-- The product of the leading minors. -/
private def minorProd (H : Matrix (Fin n) (Fin n) ℤ) : ℤ := ∏ k, minorAt H k

/-- The product does not grow; it is halved unless the diagonal stays. -/
private theorem minorProd_next (h : IsHNF H) :
    minorProd (next H) ≤ minorProd H ∧ (2 * minorProd (next H) ≤ minorProd H ∨ ∀ i, next H i i = H i i) := by
  have pos := minorAt_pos (isHNF_next h)
  have le (k) : minorAt (next H) k ≤ minorAt H k := Int.le_of_dvd (minorAt_pos h k) (minorAt_next_dvd h k)
  refine ⟨Finset.prod_le_prod₀ (fun k _ => (pos k).le) fun k _ => le k, ?_⟩
  by_cases e : ∀ k, minorAt (next H) k = minorAt H k
  · refine .inr fun i => ?_
    induction i using WellFoundedLT.induction with | ind i ih =>
    have same := e i
    rw [minorAt, minorAt, ← Finset.Iio_insert, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
      Finset.prod_congr rfl fun l hl => ih l (Finset.mem_Iio.1 hl)] at same
    exact mul_right_cancel₀ (Finset.prod_pos fun i _ => (isHNF_iff_id.1 h).pos i).ne' same
  · obtain ⟨k, hk⟩ := not_forall.1 e
    obtain ⟨c, hc⟩ := minorAt_next_dvd h k
    have halved : 2 * minorAt (next H) k ≤ minorAt H k := by
      have c_pos : 0 < c := (mul_pos_iff_of_pos_left (pos k)).1 (hc ▸ minorAt_pos h k)
      have c_ne : c ≠ 1 := fun e => hk (by simp [hc, e])
      rw [hc, mul_comm]
      exact mul_le_mul_of_nonneg_left (by omega) (pos k).le
    left
    rw [minorProd, minorProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ← mul_assoc]
    exact mul_le_mul halved (Finset.prod_le_prod₀ (fun k _ => (pos k).le) fun k _ => le k)
      (Finset.prod_nonneg fun k _ => (pos k).le) (minorAt_pos h k).le

private theorem ones_mul_diag (diag : H.IsDiag) (i j) : (ones n * H) i j = if i ≤ j then H j j else 0 := by
  rw [mul_apply, Fintype.sum_eq_single j fun l ne => by rw [diag ne, mul_zero]]
  simp [ones]

/-- A Smith normal form is left as it is. -/
private theorem next_eq (h : IsHNF H) (s : IsSmith H) : next H = H := by
  have off_diag : H.IsDiag := fun i j ne => s.zero i j (Fin.val_ne_of_ne ne)
  let U : Matrix (Fin n) (Fin n) ℤ := of fun i j => (ones n * H) j i / H j j
  have factor : (ones n * H)ᵀ = U * H := by
    ext i j
    rw [mul_apply, Fintype.sum_eq_single j fun l ne => by rw [off_diag ne, mul_zero]]
    refine (Int.ediv_mul_cancel ?_).symm
    rw [transpose_apply, ones_mul_diag off_diag]
    split
    exacts [s.dvd _ _ _ _ rfl rfl ‹_›, dvd_zero _]
  have dets := congrArg det factor
  rw [det_transpose, det_mul, det_mul] at dets
  have unit : IsUnit U.det := by
    rw [← mul_right_cancel₀ h.det_pos.ne' dets, det_ones]
    exact isUnit_one
  rw [next, factor, (hnf_mul unit h).1]

/-- If the product is below `2 ^ k`, then `2 k` rounds reach a Smith normal form: two rounds halve the product or
reach it. -/
private theorem isSmith_iterate (k : ℕ) (h : IsHNF H) (hk : minorProd H < 2 ^ k) : IsSmith (next^[2 * k] H) := by
  induction k generalizing H with
  | zero =>
    have pos : 0 < minorProd H := Finset.prod_pos fun k _ => minorAt_pos h k
    omega
  | succ k ih =>
    have h' := isHNF_next h
    obtain ⟨first_le, first⟩ := minorProd_next h
    obtain ⟨second_le, second⟩ := minorProd_next h'
    rw [mul_add, Function.iterate_add_apply]
    change IsSmith (next^[2 * k] (next (next H)))
    by_cases halved : 2 * minorProd (next (next H)) ≤ minorProd H
    · exact ih (isHNF_next h') (by rw [pow_succ] at hk; omega)
    have off_diag := isDiag_next h (first.resolve_left (by omega))
    have dvd := diag_dvd h' (second.resolve_left (by omega))
    have smith : IsSmith (next H) := by
      refine ⟨fun i j e => off_diag (Fin.ne_of_val_ne e), fun i j => ?_, fun i j i' j' e e' le => ?_⟩
      · obtain rfl | e := eq_or_ne i j
        exacts [((isHNF_iff_id.1 h').pos i).le, (off_diag e).ge]
      · obtain rfl := Fin.ext e
        obtain rfl := Fin.ext e'
        simpa [ones_mul_diag off_diag, le] using dvd i i'
    rwa [next_eq h' smith, Function.iterate_fixed (next_eq h' smith)]

/-- What holds of the state in every round; `D` is the absolute value of the determinant. -/
structure Inv (D : ℤ) (s : Triple n n) : Prop where
  left : IsUnit s.1.det
  right : IsUnit s.2.2.det
  isHNF : IsHNF s.2.1
  det : s.2.1.det = D

theorem Inv.start (h : A.det ≠ 0) : Inv |A.det| (start A) :=
  have indep := linearIndependent_rows_of_det_ne_zero h
  ⟨isUnit_det_hnfTransform indep, by simp [Smith.start], isHNF_hnf indep, det_hnf h⟩

theorem Inv.step {D} {s : Triple n n} (h : Inv D s) : Inv D (step s) := by
  have pos := IsHNF.det_pos h.isHNF
  refine ⟨?_, ?_, isHNF_next h.isHNF, (det_hnf (by simpa [det_ones] using pos.ne')).trans ?_⟩
  · simpa [Smith.step, h.right] using isUnit_det_hnfTransform (linearIndependent_ones_mul h.isHNF)
  · simp [Smith.step, h.left, det_adjugate, det_ones]
  · simpa [det_ones, ← h.det] using pos.le

theorem Inv.iterate {D} {s : Triple n n} (h : Inv D s) (m : ℕ) : Inv D (Smith.step^[m] s) := by
  induction m with
  | zero => exact h
  | succ m ih => exact Function.iterate_succ_apply' .. ▸ ih.step

private theorem Inv.prod {D} {s : Triple n n} (h : Inv D s) (m : ℕ) :
    (Smith.step^[m] s).1 * (Smith.step^[m] s).2.1 * (Smith.step^[m] s).2.2 = transpose^[m] (s.1 * s.2.1 * s.2.2) ∧
      (Smith.step^[m] s).2.1 = next^[m] s.2.1 := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ← ih.1, ← ih.2]
    refine ⟨?_, rfl⟩
    generalize Smith.step^[m] s = t, h.iterate m = ht
    simp only [Smith.step, next, Matrix.mul_assoc _ _ (hnf _), hnfTransform_mul (linearIndependent_ones_mul ht.isHNF),
      ← transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ones n).adjugate, adjugate_mul, det_ones, one_smul,
      Matrix.one_mul]

theorem square_spec (h : A.det ≠ 0) : (smithTask n n).IsSolution A (square A) := by
  have inv := Inv.start h
  have prod := inv.prod (rounds A)
  refine ⟨(inv.iterate _).left, ?_, (inv.iterate _).right, prod.1.trans ?_⟩
  · refine prod.2 ▸ isSmith_iterate _ inv.isHNF ?_
    have lt : |A.det| < 2 ^ A.det.natAbs.size := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast Nat.lt_size_self _
    refine (Finset.prod_le_prod₀ (g := fun _ => 2 ^ A.det.natAbs.size) (fun k _ => (minorAt_pos inv.isHNF k).le)
      fun k _ => le_trans ?_ lt.le).trans_lt ?_
    · rw [← inv.det]
      exact Int.le_of_dvd inv.isHNF.det_pos
        (inv.isHNF.det_eq_prod ▸ Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _))
    · rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
      exact pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self _)
  · rw [rounds, Function.Involutive.iterate_two_mul transpose_transpose]
    simpa [Smith.start] using hnfTransform_mul (linearIndependent_rows_of_det_ne_zero h)

end Smith

end QL

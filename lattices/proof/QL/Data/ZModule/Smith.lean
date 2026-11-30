/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Smith.Rectangular
public import QL.Data.Matrix.Low
public import QL.Data.Matrix.Entries
import QL.LinAlg.Hermite.Sizes
import QL.Data.ZModule.Subgroup
import QL.LinAlg.Hermite.Entries

/-! # Smith normal forms in polynomial time -/

public section

namespace QL

open Matrix Module Smith

namespace Smith

variable {n r ν x y : ℕ} {D : ℤ}

private theorem ht_of_le_one {A : Matrix (Fin r) (Fin ν) ℤ} (h : ∀ i j, |A i j| ≤ 1) : Ht 0 A := ht_int.2 h

private theorem ht_ones : Ht 0 (ones n) := ht_of_le_one fun i j => by
  simp only [ones, of_apply]
  split <;> simp

private theorem ht_rectOne : Ht 0 (rectOne r ν) := ht_of_le_one fun i j => by
  simp only [rectOne, submatrix_apply, one_apply]
  split <;> simp

private theorem ht_adjugate_ones : Ht 0 (ones n).adjugate := ht_of_le_one fun i j => by
  simp only [adjugate_ones, Matrix.sub_apply, one_apply, of_apply]
  split <;> split <;> simp

private theorem ht_hnfTransform {M : Matrix (Fin r) (Fin ν) ℤ} (hM : LinearIndependent ℤ M.row) (h : Ht x M) :
    Ht (r + x) (hnfTransform M) := ht_int.2 (abs_hnfTransform_le hM (ht_int.1 h))

private theorem ht_of_isHNF {T : Matrix (Fin r) (Fin ν) ℤ} (h : IsHNF T) (e : (T * Tᵀ).det ≤ 2 ^ x) : Ht (r + x) T := by
  have rows : (r : ℤ) ≤ 2 ^ r := mod_cast Nat.lt_two_pow_self.le
  refine ht_int.2 fun i j => (h.abs_apply_le i j).trans ?_
  grw [e, rows, pow_add]

private theorem ht_withOne {A : Matrix (Fin r) (Fin ν) ℤ} (h : Ht x A) : Ht x (withOne A) :=
  ht_int.2 fun i => abs_withOne_le (one_le_pow₀ one_le_two) (ht_int.1 h i)

private theorem ht_outer {A : Matrix (Fin r) (Fin ν) ℤ} (h : Ht x A) : Ht (r + x) (outer A) :=
  ht_hnfTransform (linearIndependent_withOne A) (ht_withOne h)

private theorem ht_corner {U : Matrix (Fin n) (Fin n) ℤ} (h : Ht y U) : Ht (y + 2 * n + 2) (corner r U) := by
  have minus_one : Ht 0 (-1 : Matrix (Fin n) (Fin n) ℤ) := ht_int.2 fun i j => by simpa using ht_int.1 Ht.one i j
  exact (((ht_rectOne.mul' (sub_eq_add_neg U 1 ▸ h.add minus_one)).mul' ht_rectOne).add .one).mono (by omega)

/-! ### The rounds; `2 ^ x` bounds the square of the determinant -/

private theorem Inv.ht {s : Triple n n} (h : Inv D s) (hD : D ^ 2 ≤ 2 ^ x) : Ht (n + x) s.2.1 :=
  ht_of_isHNF h.isHNF (by rwa [det_mul, det_transpose, h.det, ← sq])

private theorem Inv.ht_next {s : Triple n n} (h : Inv D s) (hD : D ^ 2 ≤ 2 ^ x) : Ht (2 * n + x) (ones n * s.2.1)ᵀ :=
  (ht_ones.mul' (h.ht hD)).transpose.mono (by omega)

/-- The entries of the outer matrices have at most `y` bits. -/
private def Short (y : ℕ) (s : Triple n n) : Prop := Ht y s.1 ∧ Ht y s.2.2

private theorem Short.mono {s : Triple n n} (h : Short x s) (e : x ≤ y) : Short y s := ⟨h.1.mono e, h.2.mono e⟩

private theorem Short.step {s : Triple n n} (h : Short y s) (h' : Inv D s) (hD : D ^ 2 ≤ 2 ^ x) :
    Short (y + (4 * n + x)) (step s) :=
  ⟨(h.2.transpose.mul' (ht_hnfTransform (linearIndependent_ones_mul h'.isHNF) (h'.ht_next hD))).mono (by omega),
    (h.1.mul' ht_adjugate_ones).transpose.mono (by omega)⟩

/-- A bound for the bits of the entries of the three matrices. -/
@[expose] def bits (n x : ℕ) : ℕ := (n + 1) * (x + 1) * (n + x + 1)

private theorem le_bits : n + x + 1 ≤ bits n x := Nat.le_mul_of_pos_left _ (by positivity)

private theorem bits_mono (h : n ≤ r) : bits n x ≤ bits r x := by unfold bits; gcongr

private theorem rounds_le {A : Matrix (Fin n) (Fin n) ℤ} (hD : A.det ^ 2 ≤ 2 ^ x) :
    rounds A ≤ 2 * ((n + 1) * (x + 1)) := by
  have det_le : |A.det| ≤ 2 ^ x := (Int.le_self_sq _).trans ((sq_abs _).trans_le hD)
  have size_le : A.det.natAbs.size ≤ x + 1 := Nat.size_le_succ (by exact_mod_cast Int.natCast_natAbs _ ▸ det_le)
  unfold rounds
  nlinarith [Nat.mul_le_mul_left n size_le]

private theorem short_iterate {A : Matrix (Fin n) (Fin n) ℤ} (h : A.det ≠ 0) (hA : Ht (n + x) A)
    (hD : A.det ^ 2 ≤ 2 ^ x) {j : ℕ} (hj : j ≤ rounds A) : Short (10 * bits n x) (step^[j] (start A)) := by
  have growth (j) : Short (2 * n + x + j * (4 * n + x)) (step^[j] (start A)) := by
    induction j with
    | zero => exact ⟨(ht_hnfTransform (linearIndependent_rows_of_det_ne_zero h) hA).mono (by omega),
      Ht.one.mono (by omega)⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply', add_one_mul, ← add_assoc]
      exact ih.step ((Inv.start h).iterate j) (by rwa [sq_abs])
  have total : j * (4 * n + x) ≤ 2 * ((n + 1) * (x + 1)) * (4 * (n + x + 1)) :=
    Nat.mul_le_mul (hj.trans (rounds_le hD)) (by omega)
  have := le_bits (n := n) (x := x)
  exact (growth j).mono (by unfold bits at *; nlinarith)

/-! ### Any shape and rank; `2 ^ x` bounds the Gram determinant -/

variable {A : Matrix (Fin r) (Fin ν) ℤ} (h : gramDet A ≤ 2 ^ x)

include h

private theorem ht_top : Ht (finrank ℤ (rowSpan A) + x) (top (finrank ℤ (rowSpan A)) A) :=
  ht_of_isHNF (isHNF_top A (linearIndependent_top A)) h

private theorem ht_block : Ht (finrank ℤ (rowSpan A) + x) (block (finrank ℤ (rowSpan A)) A) := by
  have det_ne := det_block_ne_zero A
  have det_le := (sq_det_block_le A).trans h
  rw [block, det_transpose] at det_ne det_le
  refine (ht_of_isHNF (isHNF_top _ (linearIndependent_rows_of_det_ne_zero det_ne)) ?_).transpose
  rwa [det_mul, det_transpose, ← sq]

private theorem short_square : Short (10 * bits (finrank ℤ (rowSpan A)) x) (square (block (finrank ℤ (rowSpan A)) A)) :=
  short_iterate (det_block_ne_zero A) (ht_block h) ((sq_det_block_le A).trans h) le_rfl

private theorem ht_left (hA : Ht y A) : Ht (y + 14 * bits r x) (smith A).1 := by
  have rank : finrank ℤ (rowSpan A) ≤ r := (finrank_range_le_card A.row).trans_eq (Fintype.card_fin r)
  have := bits_mono (x := x) rank
  have := le_bits (n := r) (x := x)
  exact ((ht_outer hA).mul' (ht_corner (short_square h).1)).mono (by omega)

private theorem ht_middle : Ht (3 * ν + x) (smith A).2.1 := by
  have rank : finrank ℤ (rowSpan A) ≤ ν := by simpa using (rowSpan A).finrank_le
  have middle := ((Inv.start (det_block_ne_zero A)).iterate (rounds (block (finrank ℤ (rowSpan A)) A))).ht
    ((sq_abs _).trans_le ((sq_det_block_le A).trans h))
  exact ((ht_rectOne.mul' middle).mul' ht_rectOne).mono (by omega)

theorem ht_right : Ht (15 * bits ν x) (smith A).2.2 := by
  have rank : finrank ℤ (rowSpan A) ≤ ν := by simpa using (rowSpan A).finrank_le
  have := bits_mono (x := x) rank
  have := le_bits (n := ν) (x := x)
  exact ((ht_corner (short_square h).2).mul' (ht_outer (ht_top h).transpose).transpose).mono (by omega)

omit h in
private theorem gramDet_le : gramDet A ≤ 2 ^ (3 * leafCount A) := by
  have rows : ∑ i, leafCount (A i) ≤ leafCount A := (Enumeration.sum_map_list _).ge.trans (sum_leafCount_le A.row)
  have cols (i) : (ν : ℤ) ≤ 2 ^ leafCount (A i) :=
    mod_cast (Fintype.card_fin ν).ge.trans (card_le_two_pow_leafCount (A i))
  refine (det_mul_transpose_le_sum cols (fun i c => abs_le_of_leafCount (leafCount_apply_le (A i) c))
    (isHNF_top A (linearIndependent_top A)).linearIndependent (rowSpan_top A)).trans
      (pow_le_pow_right₀ one_le_two (by omega))

omit h in
private theorem gramDet_le_of_ht (hA : Ht y A) : gramDet A ≤ 2 ^ (3 * (r * (y + ν))) := by
  have cols : (ν : ℤ) ≤ 2 ^ (y + ν) := mod_cast ν.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos le_add_self)
  simpa [gramDet] using det_mul_transpose_le_sum (w := fun _ => y + ν) (fun _ => cols)
    (fun i c => (ht_int.1 hA i c).trans (pow_le_pow_right₀ one_le_two le_self_add))
    (isHNF_top A (linearIndependent_top A)).linearIndependent (rowSpan_top A)

end Smith

variable {Γ : Ctx} {n r ν x y : Γ.ι → ℕ}

theorem Low.gramDet {A : ∀ i, Matrix (Fin (r i)) (Fin (ν i)) ℤ} (h : Low Γ A) (hr : PBd Γ r) (hν : PBd Γ ν) :
    Γ.Bdd fun i x => gramDet (A i) ≤ 2 ^ x :=
  h.map (fun _ _ => gramDet_le_of_ht) fun hy => (PBd.const 3).mul (hr.mul (hy.add hν))

namespace Poly

theorem bdd_gramDet {A : ∀ i, Matrix (Fin (r i)) (Fin (ν i)) ℤ} (hA : Poly Γ A) :
    Γ.Bdd fun i x => gramDet (A i) ≤ 2 ^ x := ⟨_, (PBd.const 3).mul hA.leafCount, fun _ => gramDet_le⟩

private theorem ones (hn : PolyEnum Γ fun i => Fin (n i)) : Poly Γ fun i => ones (n i) := by poly [Smith.ones]

private theorem rectOne (hr : PolyEnum Γ fun i => Fin (r i)) (hν : PolyEnum Γ fun i => Fin (ν i)) :
    Poly Γ fun i => rectOne (r i) (ν i) :=
  matrix_ext hr hν (ite' (var₁.fin_val.eq var₂.fin_val) (const 1) (const 0))

private theorem step {s : ∀ i, Triple (n i) (n i)} {D : Γ.ι → ℤ} (hn : PolyEnum Γ fun i => Fin (n i)) (hx : PBd Γ x)
    (inverse : Poly Γ fun i => (Smith.ones (n i)).adjugate) (hs : Poly Γ s) (h : ∀ i, Inv (D i) (s i))
    (hD : ∀ i, D i ^ 2 ≤ 2 ^ x i) : Poly Γ fun i => step (s i) := by
  have dim := hn.un.bd
  have middle := hs.snd.fst.resize_small (.ht (const 1) hn hn (dim.add hx)) fun i => (h i).ht (hD i)
  have next := ((const 1).matrix_mul hn (ones hn) middle hn).transpose_sq.resize_small
    (.ht (const 1) hn hn (((PBd.const 2).mul dim).add hx)) fun i => (h i).ht_next (hD i)
  refine mk ?_ (mk (hnf hn next hn) ?_)
  · exact (const 1).matrix_mul hn hs.snd.snd.transpose_sq
      (hnfTransform hn next (fun i => linearIndependent_ones_mul (h i).isHNF) hn) hn
  · exact ((const 1).matrix_mul hn hs.fst inverse hn).transpose_sq

private theorem square {A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ} (hn : PolyEnum Γ fun i => Fin (n i)) (hx : PBd Γ x)
    (hA : Poly Γ A) (h : ∀ i, (A i).det ≠ 0) (ht : ∀ i, Ht (n i + x i) (A i)) (hD : ∀ i, (A i).det ^ 2 ≤ 2 ^ x i) :
    Poly Γ fun i => square (A i) := by
  have inverse := ((ones hn).adjugate (const 1) hn).resize_small (.ht (const 1) hn hn (.const 0))
    fun _ => ht_adjugate_ones
  have dim : PBd Γ n := hn.un.bd
  replace hA := hA.resize_small (.ht (const 1) hn hn (dim.add hx)) ht
  have transform := hnfTransform hn hA (fun i => linearIndependent_rows_of_det_ne_zero (h i)) hn
  have count : PolyU Γ fun i => rounds (A i) := resize ((const (UnaryNumber.mk 2)).un_mul
    ((hn.un.un_mul ((const 1).det hA hn).int_natAbs.un_size).un_add (const (UnaryNumber.mk 1))))
    (PBd.of_le (by poly) fun i => rounds_le (hD i)).leafCount_un
  have outer := Small.ht (const (1 : ℤ)) hn hn (m := fun i => 10 * bits (n i) (x i)) (by poly [bits])
  have middle := Small.ht (const (1 : ℤ)) hn hn (dim.add hx)
  have inv i j : Inv |(A i).det| (Smith.step^[j] (start (A i))) := (Inv.start (h i)).iterate j
  have det_le i : |(A i).det| ^ 2 ≤ 2 ^ x i := (sq_abs _).trans_le (hD i)
  refine iterate_inv (fun i j s => s = Smith.step^[j] (start (A i))) count
    (transform.mk ((hnf hn hA hn).mk ((const 1).matrix_one hn))) (fun _ => rfl) ?_
    ((outer.prod (middle.prod outer)).mono ?_) (step hn.weaken hx.weaken inverse.weaken var ?_ fun _ => det_le _)
  · rintro i j - _ rfl
    exact (Function.iterate_succ_apply' ..).symm
  · rintro i _ ⟨j, hj, rfl⟩
    obtain ⟨left, right⟩ := short_iterate (h i) (ht i) (hD i) hj
    exact ⟨left, (inv i j).ht (det_le i), right⟩
  · rintro ⟨i, _, j, _, rfl⟩
    exact inv i j

variable {A : ∀ i, Matrix (Fin (r i)) (Fin (ν i)) ℤ} (hr : PolyEnum Γ fun i => Fin (r i))
  (hν : PolyEnum Γ fun i => Fin (ν i)) (hA : Poly Γ A)

private theorem corner {U : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ} (hn : PolyEnum Γ fun i => Fin (n i))
    (hr : PolyEnum Γ fun i => Fin (r i)) (hU : Poly Γ U) : Poly Γ fun i => corner (r i) (U i) := by
  have left : Poly Γ fun i => Smith.rectOne (r i) (n i) * (U i - 1) :=
    (const 1).matrix_mul hn (rectOne hr hn) (hU.matrix_sub ((const 1).matrix_one hn)) hr
  exact ((const 1).matrix_mul hr left (rectOne hn hr) hr).matrix_add ((const 1).matrix_one hr)

include hr hν hA

private theorem outer : Poly Γ fun i => outer (A i) :=
  hnfTransform (enum_add hν hr) (withOne hA) (fun _ => linearIndependent_withOne _) hr

private theorem top (hn : PolyEnum Γ fun i => Fin (n i)) : Poly Γ fun i => top (n i) (A i) :=
  (const 1).matrix_mul hν (rectOne hn hr) (submatrix_cols hν (hnf (enum_add hν hr) (withOne hA) hr) var.fin_castAdd) hn

omit hr in
/-- The Smith normal form and the two invertible matrices; `volume` bounds the bits of the Gram determinant. -/
@[poly] theorem smith (hr : Known hA.enum_of_matrix := by poly)
    (volume : Known (bdd_gramDet hA) := by poly) (low : Known (Low.of_poly hA) := by poly) :
    Poly Γ fun i => smith (A i) := by
  obtain ⟨x, hx, le⟩ := volume
  obtain ⟨y, hy, ht⟩ := low
  have rows : PBd Γ r := (PolyEnum.un hr).bd
  have hn := (rowSpan hν hA).enum_zrank (pi_zero hν (const 0))
  have cols := hν.un.bd
  have columns := transpose hν ((top hr hν hA hn).resize_small (.ht (const 1) hn hν (hn.un.bd.add hx))
    fun i => ht_top (le i)) hn
  have block := (top hν hn columns hn).transpose_sq.resize_small (.ht (const 1) hn hn (hn.un.bd.add hx))
    fun i => ht_block (le i)
  have form := square hn hx block (fun i => det_block_ne_zero (A i)) (fun i => ht_block (le i))
    fun i => (sq_det_block_le (A i)).trans (le i)
  refine mk ?_ (mk ?_ ?_)
  · exact resize_ht (const 1) hr hr (by poly [bits]) (fun i => ht_left (le i) (ht i))
      ((const 1).matrix_mul hr (outer hr hν hA) (corner hn hr form.fst) hr)
  · exact resize_ht (const 1) hr hν (by poly) (fun i => ht_middle (le i))
      ((const 1).matrix_mul hν ((const 1).matrix_mul hn (rectOne hr hn) form.snd.fst hr) (rectOne hn hν) hr)
  · exact resize_ht (const 1) hν hν (by poly [bits]) (fun i => ht_right (le i))
      ((const 1).matrix_mul hν (corner hn hν form.snd.snd) (outer hν hn columns).transpose_sq hν)

end Poly

end QL

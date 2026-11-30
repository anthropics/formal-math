/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Cited.LS19.Lattice.IdealsPoly
import Mathlib.Algebra.Module.LinearMap.Rat
import QL.Algo.Lattice.Rat.Reduce
public import QL.Cited.LS19.Lattice.Cyclic
public import QL.Cited.LS19.Main.Coords
import QL.Algebra.Ring.Index
public import QL.P01.Eight.Solver.Realize
import QL.NumberField.Order.Embeddings

/-! # The input is read in polynomial time -/

public section

namespace QL.LS

open Module Matrix QL.Eight

attribute [local instance] Input.action

theorem pinv_eq_of_mul_eq_one {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {Y : Matrix κ ι ℚ}
    {Z Z' : Matrix ι κ ℚ} (left : Z * Y = 1) (right : Y * Z' = 1) : pinv Y = Z := by
  have surjective : Function.Surjective Y.mulVec := fun v => ⟨Z' *ᵥ v, by rw [mulVec_mulVec, right, one_mulVec]⟩
  rw [← Matrix.one_mul (pinv Y), ← left, Matrix.mul_assoc, mul_pinv_eq_one surjective, Matrix.mul_one]

section One

variable {x : CMData} {X : Input x} (hX : X.Is)

private theorem pinv_toMatrix {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Basis ι ℚ X.carrier) (c : Basis κ ℚ X.carrier) : pinv (b.toMatrix c) = c.toMatrix b :=
  pinv_eq_of_mul_eq_one (c.toMatrix_mul_toMatrix_flip b) (b.toMatrix_mul_toMatrix_flip c)

include hX

private theorem smul_eq (a : X.carrier) (v : Fin x.m → ℚ) :
    a • v = ∑ k, (pinv (of fun j k => coordQ (X.basis k) j) *ᵥ coordQ a) k • ratM (x.mul k) *ᵥ v := by
  have coords : pinv (of fun j k => coordQ (X.basis k) j) *ᵥ coordQ a = hX.basisK.repr a := by
    rw [← hX.coe_basisK]
    exact (congrArg (· *ᵥ _) (pinv_toMatrix (basisQ _) hX.basisK)).trans (Basis.toMatrix_mulVec_repr ..)
  conv_lhs => rw [← hX.basisK.sum_repr a]
  simp only [coords, Finset.sum_smul, smul_assoc, hX.coe_basisK, hX.smul]

theorem rank_input : rank X.carrier = x.n := by
  simpa using (finrank_eq_card_basis (basisQ X.carrier)).symm.trans (finrank_eq_card_basis hX.basisK)

private theorem ht_pinv_basis :
    Ht (x.n * (2 * leafCount X.basis + x.n)) (pinv (of fun j k => coordQ (X.basis k) j)) := by
  let e := finCongr (rank_input hX)
  have entries : Ht (leafCount X.basis) ((of fun j k => coordQ (X.basis k) j).submatrix e.symm id) :=
    ((Ht.of_leafCount (of fun k => coordQ (X.basis k))).sub fun j k => ⟨k, e.symm j, rfl⟩).mono
      ((leafCount_fun_le_mul (k := 0) fun k => (TableAlg.leafCount_coord_le _).trans_eq (mul_one _).symm).trans_eq
        (mul_one _))
  have inverse : pinv (of fun j k => coordQ (X.basis k) j) =
      ((of fun j k => coordQ (X.basis k) j).submatrix e.symm id)⁻¹.submatrix id e := by
    rw [← hX.coe_basisK]
    change pinv ((basisQ _).toMatrix hX.basisK) = (((basisQ _).toMatrix hX.basisK).submatrix e.symm id)⁻¹.submatrix id e
    rw [pinv_toMatrix, inv_eq_left_inv (B := (hX.basisK.toMatrix (basisQ _)).submatrix id e.symm)
      (by rw [submatrix_mul_equiv, Basis.toMatrix_mul_toMatrix_flip, submatrix_id_id])]
    simp
  exact inverse ▸ (entries.inv.sub fun j k => ⟨j, e k, rfl⟩).mono (by rw [Fintype.card_fin])

/-- The height of `a v`: that of the coordinates of `a` in the given basis, then that of the images of `v`. -/
private noncomputable abbrev smulHt (X : Input x) (a : X.carrier) (v : Fin x.m → ℚ) : ℕ :=
  x.n * (2 * leafCount X.basis + x.n) + leafCount (coordQ a) + leafCount (coordQ a) +
    (leafCount x.mul + leafCount v + leafCount v) + x.n

private theorem htOn_smul (a : X.carrier) (v : Fin x.m → ℚ) : HtOn (smulHt X a v) fun q => ∃ j, q = (a • v) j := by
  have coords := (ht_pinv_basis hX).dot (.values (coordQ a)) (card_le_two_pow_leafCount (coordQ a))
  have images := (htOn_tab_rat x.mul).dot (.values v) (card_le_two_pow_leafCount v)
  refine (coords.dot images ((Fintype.card_fin x.n).trans_le Nat.lt_two_pow_self.le)).mono ?_
  rintro _ ⟨j, rfl⟩
  refine ⟨pinv (of fun j k => coordQ (X.basis k) j) *ᵥ coordQ a, fun k => (ratM (x.mul k) *ᵥ v) j, fun k => ?_,
    fun k => ?_, by simp [smul_eq hX, dotProduct]⟩
  · exact ⟨_, _, fun l => ⟨k, l, rfl⟩, fun l => ⟨l, rfl⟩, rfl⟩
  · exact ⟨_, v, fun l => ⟨k, j, l, rfl⟩, fun l => ⟨l, rfl⟩, rfl⟩

/-- A left inverse of the matrix of `a ↦ a e` bounds the denominators of the ideal. -/
private theorem near_preimage {e : Fin x.m → ℚ} (regular : Function.Injective fun a : X.carrier => a • e) :
    let b := leafCount fun k => basisQ X.carrier k • e
    ZNear (rank X.carrier * (4 * b + 2 * x.m + rank X.carrier + 1) + 2 * b) (grp (X.preimage e))
      (TableAlg.orderGrp X.carrier) := by
  intro b
  let M : Matrix (Fin x.m) (Fin (rank X.carrier)) ℚ := (of fun k => basisQ X.carrier k • e)ᵀ
  have value (a : X.carrier) : M *ᵥ coordQ a = a • e := by
    conv_rhs => rw [← (basisQ X.carrier).sum_equivFun a]
    ext j
    simp [M, mulVec, dotProduct, Finset.sum_smul, mul_comm, -Basis.sum_repr, -basisQ_apply]
  have injective : M.mulVec.Injective := fun y z same => (basisQ _).equivFun.symm.injective (regular (by
    simpa only [← value, coordQ, LinearEquiv.apply_symm_apply] using same))
  have hM : Ht b M := (Ht.of_leafCount _).transpose
  have unit : IsUnit (Mᵀ * M).det := (PosDef.conjTranspose_mul_self M injective).isUnit_det
  obtain ⟨d, pos, le, forth⟩ := ht_rat.1 hM
  obtain ⟨δ, pos', le', back⟩ := ht_rat.1 ((hM.transpose.mul hM).inv.mul hM.transpose)
  rw [Fintype.card_fin, Fintype.card_fin] at le'
  have integral {ι κ : Type} [Fintype κ] {A : Matrix ι κ ℚ} {c : ℕ} (hA : ∀ j k, ∃ z : ℤ, c * A j k = z) {y : κ → ℚ}
      (hy : ∀ k, ∃ z : ℤ, y k = z) (j) : ∃ z : ℤ, c * (A *ᵥ y) j = z := by
    choose Z hZ using hA
    choose z hz using hy
    exact ⟨Z j ⬝ᵥ z, by simp [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc, hZ, hz]⟩
  refine ⟨δ * d, mul_pos pos' pos, ?_, fun a ha => mul_nsmul a δ d ▸ nsmul_mem ?_ d,
    fun a ha => mul_nsmul' a δ d ▸ nsmul_mem (S := grp (X.preimage e)) ((hX.lattice _).2 fun j => ?_) δ⟩
  · grw [le, le', ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  · have left : ((Mᵀ * M)⁻¹ * Mᵀ) *ᵥ a • e = coordQ a := by
      rw [← value, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ unit, one_mulVec]
    refine nsmul_eq_mul δ a ▸ TableAlg.natCast_mul_mem_order.2 fun j => ?_
    rw [← coordQ, ← left]
    exact integral (fun j k => (back j k).1) ((hX.lattice _).1 ha) j
  · change ∃ z : ℤ, ((d • a) • e) j = z
    rw [← value, coordQ, map_nsmul, mulVec_smul, Pi.smul_apply, nsmul_eq_mul]
    exact integral (fun j k => (forth j k).1) (mem_order_iff.1 ha) j

variable {P : Matrix (Fin x.n) (Fin (rank X.carrier)) ℚ} (hP : ∀ j, basisQ X.carrier j = ∑ k, P k j • X.basis k)
include hP

private theorem eq_toMatrix : P = hX.basisK.toMatrix (basisQ _) := by
  ext k j
  rw [Basis.toMatrix_apply, hP, ← hX.coe_basisK, Basis.repr_sum_self]

private theorem toMatrix_eq (f : X.carrier →ₗ[ℚ] X.carrier) :
    LinearMap.toMatrix (basisQ _) (basisQ _) f = pinv P * LinearMap.toMatrix hX.basisK hX.basisK f * P := by
  rw [eq_toMatrix hX hP, pinv_toMatrix, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]

private theorem table_eq_conj (j) :
    table X.carrier j = (pinv P * (∑ k, P k j • ratM (x.table k)) * P).map Rat.num := by
  have expand : Algebra.leftMulMatrix hX.basisK (basisQ _ j) = ∑ k, P k j • ratM (x.table k) := by
    simp only [hP, map_sum, map_smul, ← leftMulMatrix_of_table (c := hX.basisK) (by simpa using hX.mul), hX.coe_basisK]
  rw [← expand, Algebra.leftMulMatrix_apply, ← toMatrix_eq hX hP]
  ext
  simp [table, LinearMap.toMatrix_apply, -basisQ_apply]

omit hX hP in
/-- A numerator is the product of the number and its denominator. -/
private theorem abs_num_le {μ ν : Type} {A : Matrix μ ν ℚ} {b : ℕ} (h : Ht b A) (j k) :
    |(A j k).num| ≤ 2 ^ (2 * b) := by
  rw [← Int.cast_le (R := ℚ), Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast, two_mul, pow_add, Int.cast_mul]
  exact mul_le_mul (mod_cast h.abs_le j k) (mod_cast h.den_le j k) (by positivity) (by positivity)

/-- The height of the table after a change of basis of height `a` with an inverse of height `a'`. -/
private abbrev changedHt (x : CMData) (a a' : ℕ) : ℕ := 2 * (a' + (a + leafCount x.table + x.n) + x.n + a + x.n)

private theorem abs_table_le {a a' : ℕ} (ht : Ht a P) (ht' : Ht a' (pinv P)) (k j l) :
    |table X.carrier k j l| ≤ 2 ^ changedHt x a a' := by
  have card : Fintype.card (Fin x.n) ≤ 2 ^ x.n := (Fintype.card_fin _).trans_le Nat.lt_two_pow_self.le
  have sum : Ht (a + leafCount x.table + x.n) (∑ s, P s k • ratM (x.table s)) :=
    (ht.dot (htOn_tab_rat x.table) card).ht fun j l => ⟨(P · k), fun s => x.table s j l,
      fun s => ⟨s, k, rfl⟩, fun s => ⟨s, j, l, rfl⟩, by simp [Matrix.sum_apply, dotProduct, ratM]⟩
  rw [table_eq_conj hX hP]
  exact abs_num_le ((ht'.mul_of_le sum card).mul_of_le ht card) j l

private theorem starMat_eq_conj : starMat X.carrier = (pinv P * ratM x.bar * P).map Rat.num := by
  let f : X.carrier →ₗ[ℚ] X.carrier := (starAddEquiv (R := X.carrier)).toAddMonoidHom.toRatLinearMap
  have on_input : LinearMap.toMatrix hX.basisK hX.basisK f = ratM x.bar := by
    ext j k
    have : f (hX.basisK k) = ∑ j, (x.bar j k : ℚ) • hX.basisK j := by
      simpa [f, Int.cast_smul_eq_zsmul, -zsmul_eq_mul] using hX.star_basis k
    rw [LinearMap.toMatrix_apply, this, Basis.repr_sum_self]
    rfl
  rw [← on_input, ← toMatrix_eq hX hP]
  ext
  simp [starMat, LinearMap.toMatrix_apply, f, -basisQ_apply]

private theorem coordQ_basis (k) : coordQ (X.basis k) = (pinv P)ᵀ k := by
  rw [eq_toMatrix hX hP, pinv_toMatrix, ← hX.coe_basisK]
  rfl

private theorem pinv_coordQ_basis : pinv (of fun j k => coordQ (X.basis k) j) = P := by
  rw [eq_toMatrix hX hP, ← pinv_toMatrix, ← hX.coe_basisK]
  rfl

end One

variable {Γ : Ctx} {x : Γ.ι → CMData} {X : ∀ i, Input (x i)} (hx : Poly Γ x) (hX : ∀ i, (X i).Is)
include hx

private theorem poly_basis_of_change {P : ∀ i, Matrix (Fin (x i).n) (Fin (rank (X i).carrier)) ℚ} (hX : ∀ i, (X i).Is)
    (hP : Poly Γ P) (hQ : Poly Γ fun i => pinv (P i)) (low : Low Γ P) (low' : Low Γ fun i => pinv (P i))
    {shape : ∀ i, Tab (rank (X i).carrier) (rank (X i).carrier)} (hs : Poly Γ shape)
    (spec : ∀ i j, basisQ (X i).carrier j = ∑ k, P i k j • (X i).basis k) :
    Poly Γ fun i => ((1 : (X i).carrier), (X i).basis, (Algebra.traceMatrix ℚ (basisQ (X i).carrier))⁻¹) := by
  have hr := hs.enum_of_fun
  have hn : PolyEnum Γ fun i => Fin (x i).n := by poly
  obtain ⟨a, ha, ht⟩ := id low
  obtain ⟨a', ha', ht'⟩ := id low'
  have height : PBd Γ fun i => changedHt (x i) (a i) (a' i) := by poly [changedHt]
  have entries i := abs_table_le (hX i) (spec i) (ht i) (ht' i)
  have table_out : Poly Γ fun i => table (X i).carrier := by
    refine .resize_small (.congr ?_ fun i => funext fun j => (table_eq_conj (hX i) (spec i) j).symm)
      (small_tab hs height) entries
    poly [ratM]
  have lowBar := (low'.mul (.of_poly (Poly.matrix_intCast (by poly : Poly Γ fun i => (x i).bar))) hn.card_bd).mul low
    hn.card_bd
  have bar : Poly Γ fun i => pinv (P i) * ratM (x i).bar * P i := lowBar.resize (.const 1) hr hr (by poly [ratM])
  have bar_out : Poly Γ fun i => starMat (X i).carrier :=
    (bar.matrix_map Poly.var.rat_num).congr fun i => (starMat_eq_conj (hX i) (spec i)).symm
  obtain ⟨c, hc, htc⟩ := lowBar
  have integral {i m} {y : (X i).carrier} {z : _ → ℤ} (e : ∀ l, coordQ y l = z l) (le : ∀ l, |z l| ≤ 2 ^ m) :
      CoHt m y :=
    ⟨1, one_pos, Nat.one_le_two_pow, fun _ ⟨l, same⟩ => same ▸ e l ▸ tame_rat.2 ⟨⟨_, by simp; rfl⟩, mod_cast le l⟩⟩
  have one : Poly Γ fun i => (1 : (X i).carrier) := (poly_one_of_data table_out bar_out).resize
    (bd_one_of_coHt hs.leafCount (fun i => mul_mul_le_leafCount (shape i)) (height.add ((PBd.const 2).mul hc))
      (fun i k j => (integral (coordQ_basis_mul k j) fun l => entries i k l j).mono le_self_add)
      (fun i k => (integral (z := (starMat _ · k)) (fun l => by
        rw [coordQ_star]; simp [coordQ, ratM, mulVec, dotProduct, Finsupp.single_apply, -basisQ_apply]) fun l =>
        starMat_eq_conj (hX i) (spec i) ▸ abs_num_le (htc i) l k).mono le_add_self) hr.un.bd)
  have coords : Poly (Γ.all fun i => Fin (x i).n) fun p => coordQ ((X p.1).basis p.2.1) :=
    ((Poly.transpose hn hQ).rows.weaken.app .var).congr fun p => (coordQ_basis (hX p.1) (spec p.1) _).symm
  refine one.mk (.mk (.lam hn ((TableAlg.poly_of_coord one.weaken coords).resize_small
    (TableAlg.small_coord one (hr.un.bd.mul ha')).weaken fun p => ?_)) (Described.poly_traceInverse one))
  rw [← coordQ, coordQ_basis (hX p.1) (spec p.1)]
  exact HtOn.mono (ht' p.1) fun _ ⟨j, e⟩ => ⟨j, _, e⟩

section
variable {U : ∀ i, Mat (x i).n (x i).n} (hU : Poly Γ U) (reduces : ∀ i, U i = lllBasis (gramOf (x i).table (x i).bar))
include hU reduces

/-- The change to the reduced basis and its inverse. -/
private theorem poly_change (pos : ∀ i, (ratM (gramOf (x i).table (x i).bar)).PosDef) :
    (Poly Γ fun i => (ratM (U i))ᵀ) ∧ (Poly Γ fun i => pinv (ratM (U i))ᵀ) ∧
      (Low Γ fun i => (ratM (U i))ᵀ) ∧ Low Γ fun i => pinv (ratM (U i))ᵀ := by
  have table : Poly Γ fun i => (x i).table := by poly
  have form := poly_gramOf table (by poly : Poly Γ fun i => (x i).bar)
  have small : Low Γ U :=
    .of_int ((PBd.const 3).mul form.leafCount) fun i j k => by rw [reduces]; exact LLL.abs_lllBasis_le (pos i) j k
  have low : Low Γ fun i => (ratM (U i))ᵀ := small.intCast.transpose
  have change : Poly Γ fun i => (ratM (U i))ᵀ := low.resize_like (.const 1) hU hU.matrix_intCast.transpose_sq
  have inverse i : pinv (ratM (U i))ᵀ = (ratM (U i))ᵀ⁻¹ :=
    have unit : IsUnit (ratM (U i))ᵀ.det := by
      rw [det_transpose, ratM, Matrix.det_map_ringHom, eq_intCast, reduces]
      exact (Int.cast_ne_zero.2 (lllBasis_spec (pos i)).1.ne_zero).isUnit
    pinv_eq_of_mul_eq_one (nonsing_inv_mul _ unit) (mul_nonsing_inv _ unit)
  have low' := low.inv table.enum_of_fun.card_bd
  simp only [inverse]
  exact ⟨change, low'.resize_like (.const 1) hU change.matrix_inv, low, low'⟩

/-- The order of the input and its basis are computed in polynomial time from the output of the LLL algorithm. -/
theorem poly_readInput (valid : ∀ i, lsTask.Valid (x i)) :
    Poly Γ fun i => ((1 : (readInput (x i) (U i)).carrier), (readInput (x i) (U i)).basis,
      (Algebra.traceMatrix ℚ (basisQ (readInput (x i) (U i)).carrier))⁻¹) := by
  have pos i := posDef_gramOf (valid i)
  choose A _ bar b ρ h unit same using fun i => readInput_eq (valid i) (reduces i ▸ (lllBasis_spec (pos i)).1)
  suffices ∀ X : ∀ i, Input (x i), (X = fun i => inputOf (h i) (unit i)) →
      Poly Γ fun i => ((1 : (X i).carrier), (X i).basis, (Algebra.traceMatrix ℚ (basisQ (X i).carrier))⁻¹) from
    this _ (funext same)
  rintro _ rfl
  obtain ⟨change, inverse, low, low'⟩ := poly_change hx hU reduces pos
  refine poly_basis_of_change hx (P := fun i => (ratM (U i))ᵀ) (fun i => is_inputOf (h i) (unit i)) change inverse
    low low' (shape := fun i => (x i).table) (by poly : Poly Γ fun i => (x i).table) fun i j =>
      (basisQ_inputOf (h i) (unit i) j).trans ?_
  exact Finset.sum_congr rfl fun k _ => (Int.cast_smul_eq_zsmul ..).symm

/-- The matrix that gives the coordinates in the basis of the input is that of the reduced basis (LS19, Section 3). -/
theorem poly_readInput_change (valid : ∀ i, lsTask.Valid (x i)) :
    Poly Γ fun i => pinv (of fun j k => coordQ ((readInput (x i) (U i)).basis k) j) := by
  have pos i := posDef_gramOf (valid i)
  choose A _ bar b ρ h unit same using fun i => readInput_eq (valid i) (reduces i ▸ (lllBasis_spec (pos i)).1)
  suffices ∀ X : ∀ i, Input (x i), (X = fun i => inputOf (h i) (unit i)) →
      Poly Γ fun i => pinv (of fun j k => coordQ ((X i).basis k) j) from this _ (funext same)
  rintro _ rfl
  refine (poly_change hx hU reduces pos).1.congr fun i => (pinv_coordQ_basis (is_inputOf (h i) (unit i)) fun j =>
    (basisQ_inputOf (h i) (unit i) j).trans ?_).symm
  exact Finset.sum_congr rfl fun k _ => (Int.cast_smul_eq_zsmul ..).symm

end

include hX

/-- The action on the space of the input is computed in polynomial time. -/
theorem poly_input_smul (hb : Poly Γ fun i => (X i).basis)
    (inverse : Poly Γ fun i => pinv (of fun j k => coordQ ((X i).basis k) j)) {a : ∀ i, (X i).carrier}
    {v : ∀ i, Fin (x i).m → ℚ} (ha : Poly Γ a) (hv : Poly Γ v) : Poly Γ fun i => a i • v i := by
  have hn : PolyEnum Γ fun i => Fin (x i).n := by poly
  have hm : PolyEnum Γ fun i => Fin (x i).m := by poly
  have mul : Poly Γ fun i => (x i).mul := by poly
  have coords := Poly.mulVec (.const 1) inverse (TableAlg.poly_coord ha)
  refine .resize_htVec (.const 1) hm (by poly [smulHt]) (fun i => htOn_smul (hX i) (a i) (v i))
    (.congr ?_ fun i => (smul_eq (hX i) ..).symm)
  generalize hc : (fun i => pinv (of fun j k => coordQ ((X i).basis k) j) *ᵥ coordQ (a i)) = c at coords
  simp only [congrFun hc]
  clear hc
  poly [ratM]

theorem poly_input_lattice : Poly Γ fun i => (X i).lattice :=
  have form : Poly Γ fun i => (x i).G := by poly
  poly_of_grp (((Pair.poly_std form.enum_of_matrix).resize_small (Pair.small_near_std form (.const 0))
    fun _ => .refl).congr fun i => (hX i).restrictScalars_lattice.symm)

omit hx hX in
/-- The element with given traces against the basis (LS19, Algorithm 10.10 (iv)). -/
@[poly] theorem poly_solve_traces {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
    [∀ i, CMOrder (K i)] (h1 : Poly Γ fun i => (1 : K i))
    (hT : Poly Γ fun i => (Algebra.traceMatrix ℚ (basisQ (K i)))⁻¹) {τ : ∀ i, Fin (rank (K i)) → ℚ} (hτ : Poly Γ τ) :
    Poly Γ fun i => (basisQ (K i)).equivFun.symm ((Algebra.traceMatrix ℚ (basisQ (K i)))⁻¹ *ᵥ τ i) := by
  have ht := poly_table h1
  have cells : PBd Γ fun i => rank (K i) * (rank (K i) * (2 * (leafCount (table (K i)) + leafCount (table (K i)) +
      (rank (K i) + rank (K i))) + rank (K i)) + leafCount (τ i) + leafCount (τ i)) :=
    (h1.leafCount.mul ((((PBd.const 4).mul ht.leafCount).add ((PBd.const 2).mul hτ.leafCount)).add
        (.const 5))).of_le fun i => by
      nlinarith [Nat.mul_le_mul_right (leafCount (table (K i))) (TableAlg.dim_pow_le (1 : K i) (k := 2) (by decide)),
        TableAlg.dim_pow_le (1 : K i) le_rfl, Nat.mul_le_mul_right (leafCount (τ i))
            (TableAlg.dim_le_leafCount (1 : K i))]
  refine .resize_small (TableAlg.poly_of_coord h1 ?_) (TableAlg.small_coord h1 cells) fun i => ?_ <;>
    simp only [LinearEquiv.apply_symm_apply, traceMatrix_eq]
  · exact .mulVec (.const 1) (hT.congr fun _ => by rw [traceMatrix_eq]) hτ
  · have inverse := (Ht.intCast (R := ℚ) (ht_int.1 (ht_traceMat (table (K i))))).inv
    rw [Fintype.card_fin] at inverse
    exact inverse.mulVec (.values _) (card_le_two_pow_leafCount (τ i))

omit hX in
/-- The traces of LS19, Algorithm 10.10 (iv). -/
theorem poly_traces (h1 : Poly Γ fun i => (1 : (X i).carrier))
    (act : PolySMul Γ (fun i => (X i).carrier) fun i => Fin (x i).m → ℚ) {e : ∀ i, Fin (x i).m → ℚ} (he : Poly Γ e) :
    Poly Γ fun i k => (ratM (x i).G).bilin (basisQ (X i).carrier k • e i) (e i) :=
  have form : Poly Γ fun i => (x i).G := by poly
  (poly_basisQ_smul act h1 he).fun_map (φ := fun i v => (ratM (x i).G).bilin v (e i)) (by poly)

omit hx in
/-- The ideal of LS19, Algorithm 10.10 (iii); a left inverse of `a ↦ a e` bounds its denominators. -/
theorem poly_preimage (h1 : Poly Γ fun i => (1 : (X i).carrier))
    (act : PolySMul Γ (fun i => (X i).carrier) fun i => Fin (x i).m → ℚ) (lattice : Poly Γ fun i => (X i).lattice)
    {e : ∀ i, Fin (x i).m → ℚ} (he : Poly Γ e) (regular : ∀ i, Function.Injective fun a : (X i).carrier => a • e i) :
    Poly Γ fun i => (X i).lattice.comap
      ((LinearMap.toSpanSingleton (X i).carrier _ (e i)).restrictScalars (order (X i).carrier)) := by
  have images := poly_basisQ_smul act h1 he
  have rank := (enum_rank h1).un.bd
  refine (poly_comap_toSpanSingleton act h1 lattice he (fun i => (hX i).fg_lattice) regular).resize_small
    (small_frac h1 rank (TableAlg.bd_cells h1 (by poly))) fun i => near_preimage (hX i) (regular i)

/-- A generator modulo `2` of the lattice of the input is computed in polynomial time. -/
theorem poly_findGenerator_input (one : Poly Γ fun i => (1 : (X i).carrier)) (basis : Poly Γ fun i => (X i).basis)
    (inverse : Poly Γ fun i => pinv (of fun j k => coordQ ((X i).basis k) j))
    (lattice : Poly Γ fun i => (X i).lattice) :
    Poly Γ fun i => findGenerator (.span {(2 : order (X i).carrier)}) (X i).lattice := by
  have hn : PBd Γ fun i => (x i).n := by poly
  have height := (hn.add lattice.leafCount).add lattice.leafCount
  refine .resize_small ?_ (Small.finPi (by poly) (.rat height height)).option fun i e he j => ?_
  swap
  · obtain ⟨c, hc, rfl⟩ := findGenerator_reduced cardQuot_span_two_ne_zero (hX i).fg_lattice e he
    have index : Submodule.cardQuot (Ideal.span {(2 : order (X i).carrier)}) = 2 ^ (x i).n :=
      (cardQuot_span_natCast 2).trans (by rw [finrank_eq_card_basis (basisZ _), Fintype.card_fin, rank_input (hX i)])
    have coords := (coordHt_leafCount (V := fun i => Fin (x i).m → ℚ) (fg_grp (hX i).fg_lattice)).combinations
      (b := (x i).n)
    have member := coordHt_vec.1 (coords.mono (Set.singleton_subset_iff.2
      ⟨c, fun t => (hc t).trans_eq (mod_cast index), rfl⟩))
    have ht : Ht _ (of fun _ : Unit => latticePoint _ c) := (member.mono fun _ ⟨_, k, e⟩ => ⟨_, rfl, k, e⟩).of_le
      (Nat.add_le_add_left ((finrank_le_qdim _).trans (qdim_le_leafCount (V := fun i => Fin (x i).m → ℚ)
        (grp (X i).lattice))) _)
    exact ⟨ht.den_le () j, ht.abs_le () j⟩
  have act : PolySMul Γ (fun i => (X i).carrier) fun i => Fin (x i).m → ℚ :=
    poly_input_smul hx.weaken (fun p => hX p.1) basis.weaken inverse.weaken (by poly) (by poly)
  have two : Poly Γ fun i => Ideal.span {(2 : order (X i).carrier)} := .resize_small (by poly)
    (small_ideal one (.const 1)) fun _ => ⟨2, by simp, Ideal.mem_span_singleton_self _⟩
  have fg i := (hX i).fg_lattice
  exact poly_findGenerator two (fun _ => cardQuot_span_two_ne_zero) act lattice fg (poly_ideal_smul act two lattice fg)

end QL.LS

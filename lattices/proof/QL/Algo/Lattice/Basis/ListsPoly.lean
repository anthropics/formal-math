/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Algo.Lattice.Rat.Poly
import QL.Algo.Lattice.Basis.Poly
public import QL.Algo.Lattice.Basis.Lists
import QL.Algo.Lattice.Rat.Reduce
public import QL.Data.ZModule.Subgroup
import QL.Poly.Tactic.Reuse.Keep
import QL.Lattice.Euclid.Flag.Basic
import QL.Data.Basic.Grow

/-! # Bases as lists of rational vectors: the operations take polynomial time

The dimension is read off `h0 : Poly Γ fun i => (0 : QVec (n i))` where a list may be empty. -/

public section

namespace QL.P02

open Matrix Euclid

open Poly hiding gsSq

variable {Γ : Ctx} {n : Γ.ι → ℕ} {B U G S : ∀ i, List (QVec (n i))} {x t : ∀ i, QVec (n i)}

/-! ## Sizes -/

theorem ht_rowsOf {n : ℕ} (B : List (QVec n)) : Ht (leafCount B) (rowsOf B) := by
  refine ((HtOn.list (B.flatMap (Enumeration.list.map ·))).ht fun j k =>
    ?_).mono (leafCount_flatMap_le leafCount_values_le B)
  exact List.mem_flatMap.2 ⟨_, List.getElem_mem j.2, List.mem_map_of_mem (Enumeration.complete k)⟩

private theorem leafCount_rowsOf_le_add {n : ℕ} (B : List (QVec n)) :
    leafCount (rowsOf B) ≤ leafCount (List.finRange B.length) + leafCount B := by
  refine (leafCount_fun B.get).trans_le (Nat.add_le_add_left ?_ _)
  rw [leafCount_list, Enumeration.sum_map_list, ← Fin.sum_univ_fun_getElem]
  exact Nat.le_succ _

private theorem leafCount_rowsOf_le {n : ℕ} {B : List (QVec n)} (h : Indep B) :
    leafCount (rowsOf B) ≤ 4 * leafCount B + 1 := by
  have labels := leafCount_finRange_le B.length
  have entries : B.length * n ≤ leafCount B := by
    rw [leafCount_list]
    refine le_add_right (le_trans (by simp) (List.length_nsmul_le_sum (B.map leafCount) n fun _ e => ?_))
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 e
    simpa using (card_lt_leafCount u).le
  have square : B.length * B.length ≤ B.length * n := Nat.mul_le_mul_left _ h.length_le
  have := leafCount_rowsOf_le_add B
  omega

theorem normSq_le_of_mem {n : ℕ} {B : List (QVec n)} {u} (hu : u ∈ B) : normSq u ≤ 2 ^ (3 * leafCount B) := by
  have le : leafCount u ≤ leafCount B := leafCount_le_of_mem hu
  obtain ⟨d, -, -, tame⟩ := HtOn.dotProduct u u
  refine (le_abs_self _).trans ((tame_rat.1 (tame _ rfl)).2.trans ?_)
  exact_mod_cast Nat.pow_le_pow_right two_pos (by omega)

/-- Vectors of the lattice of `B` of norm at most `2^(y/2)` have a size that is linear in `y` and the size of `B`. -/
theorem small_short_pow (hn : PBd Γ n) (hB : PBd Γ fun i => leafCount (B i)) {y : Γ.ι → ℕ} (hy : PBd Γ y) :
    Small Γ (fun i => QVec (n i)) fun i u => u ∈ listSpan ℤ (B i) ∧ normSq u ≤ 2 ^ y i :=
  (Small.shortIn hn (G := fun _ => 1) (by simpa using .one) (fun _ => .one) (.two_pow hy)
    ⟨_, hB, fun _ => ht_rowsOf _⟩).mono fun i u h => ⟨range_rowsOf _ ▸ h.1, by simpa [quad, normSq] using h.2⟩

/-- Vectors of a given lattice whose norms are bounded by a given number have polynomial size. -/
theorem small_short (hn : PolyU Γ n) (hB : Poly Γ B) {r : Γ.ι → ℚ} (hr : Poly Γ r) :
    Small Γ (fun i => QVec (n i)) fun i u => u ∈ listSpan ℤ (B i) ∧ normSq u ≤ r i :=
  (small_short_pow hn.bd hB.leafCount hr.leafCount).mono fun _ _ ⟨mem, le⟩ =>
    ⟨mem, le.trans ((le_abs_self _).trans (rat_abs_le_of_leafCount le_rfl))⟩

/-- Size-reduced bases of sublattices of `L(B)` whose Gram-Schmidt vectors are no longer than those of `U`. -/
theorem small_reduced (hn : PBd Γ n) (hB : PBd Γ fun i => leafCount (B i)) (hU : PBd Γ fun i => leafCount (U i)) :
    Small Γ (fun i => List (QVec (n i))) fun i C =>
      Indep C ∧ SizeReduced (fam C) ∧ latL C ≤ latL (B i) ∧ maxGramSchmidtNorm (fam C) ≤
        maxGramSchmidtNorm (fam (U i)) := by
  refine ((small_short_pow hn hB (hn.add ((PBd.const 3).mul hU))).list hn).mono ?_
  rintro i C ⟨indep, size, lat, le⟩
  refine ⟨indep.length_le, fun u hu => ⟨mem_spanZ.2 (lat (fam_mem_latL hu)), ?_⟩⟩
  have longest : maxGramSchmidtNorm (fam (U i)) ≤ √(2 ^ (3 * leafCount (U i))) :=
    maxGramSchmidtNorm_le_of_norm_le (Real.sqrt_nonneg _) fun l =>
    Real.le_sqrt_of_sq_le ((norm_vecR_sq _).trans_le (mod_cast normSq_le_of_mem (List.getElem_mem _)))
  have squared := (Real.le_sqrt (maxGramSchmidtNorm_nonneg _) (by positivity)).1 (le.trans longest)
  grw [indep.normSq_le size (r := 2 ^ (3 * leafCount (U i))) (mod_cast squared) u hu, pow_add]
  gcongr
  exact_mod_cast Nat.lt_two_pow_self.le

/-! ## Rules -/

@[poly] theorem poly_zero (hn : PolyU Γ n) : Poly Γ fun i => (0 : QVec (n i)) := by poly

@[poly] theorem poly_normSq (hx : Poly Γ x) : Poly Γ fun i => normSq (x i) :=
  hx.share fun hx => Poly.dotProduct (const 1) hx hx

@[poly] theorem poly_maxNormSq (hB : Poly Γ B) : Poly Γ fun i => maxNormSq (B i) := by poly [rat_foldr_max, maxNormSq]

@[poly] theorem poly_cols {k : Γ.ι → ℕ} {A : ∀ i, Matrix (Fin (n i)) (Fin (k i)) ℚ} (hk : PolyU Γ k) (hA : Poly Γ A) :
    Poly Γ fun i => cols (A i) := (Poly.cols (.fin hk) hA).ofFn_fun

@[poly high] theorem poly_cols_sq {A : ∀ i, QMat (n i)} (hA : Poly Γ A) : Poly Γ fun i => cols (A i) :=
  hA.transpose_sq.rows.ofFn_fun

@[poly high] theorem polyU_length_cols {k : Γ.ι → ℕ} {A : ∀ i, Matrix (Fin (n i)) (Fin (k i)) ℚ} (hk : PolyU Γ k) :
    PolyU Γ fun i => (cols (A i)).length := hk.congr fun _ => congrArg UnaryNumber.mk (by simp [cols])

/-- The members of a basis are numbered below the dimension. -/
theorem enum_members (hn : PolyU Γ n) (hB : Poly Γ B) (h : ∀ i, Indep (B i)) :
    PolyEnum Γ fun i => Fin (B i).length :=
  .fin (.of_le hB.list_length hn fun i => (h i).length_le)

@[poly] theorem poly_rowsOf (hB : Poly Γ B)
    (members : Known (PolyEnum.fin hB.un_length) := by poly [QL.P02.enum_members]) : Poly Γ fun i => rowsOf (B i) :=
  hB.list_get.resize (((Poly.leafCount members).add hB.leafCount).of_le fun _ => leafCount_rowsOf_le_add _)

@[poly] theorem low_rowsOf (hB : Poly Γ B) : Low Γ fun i => rowsOf (B i) := ⟨_, hB.leafCount, fun _ => ht_rowsOf _⟩

@[poly] theorem poly_gramL (hB : Poly Γ B)
    (members : Known (PolyEnum.fin hB.un_length) := by poly [QL.P02.enum_members]) : Poly Γ fun i => gramL (B i) :=
  mul_transpose (const 1) (poly_rowsOf hB members) members

@[poly] theorem low_gramL (hn : PBd Γ n) (hB : Poly Γ B) : Low Γ fun i => gramL (B i) :=
  (low_rowsOf hB).mul (low_rowsOf hB).transpose (hn.of_le fun _ => (Fintype.card_fin _).le)

/-- The dual basis as the rows of a matrix, from the Gram matrix. -/
theorem poly_dualRows_of_gram (hn : PolyU Γ n) (hB : Poly Γ B) (gram : Poly Γ fun i => gramL (B i))
    (members : Known gram.enum_of_matrix := by poly [QL.P02.enum_members]) :
    Poly Γ fun i => (Common.dualOf (rowsOf (B i))ᵀ)ᵀ :=
  .transpose members (matrix_mul (const 1) members (.transpose (.fin hn) (poly_rowsOf hB members) members)
    (gram.matrix_inv (const 1) members) (.fin hn) (low := (low_rowsOf hB).transpose.mul
      ((low_gramL hn.bd hB).inv (PolyEnum.card_bd members)) (PolyEnum.card_bd members))) (.fin hn)

@[poly] theorem poly_combine (hn : PolyU Γ n) {r : Γ.ι → ℕ} {V : ∀ i, Matrix (Fin (r i)) (Fin (B i).length) ℤ}
    (hB : Poly Γ B) (hV : Poly Γ V) (members : Known (PolyEnum.fin hB.un_length) := by poly [QL.P02.enum_members])
    (rows : Known hV.enum_of_matrix := by poly) (low : Known (Low.of_poly hV) := by poly) :
    Poly Γ fun i => combine (B i) (V i) :=
  (Poly.transpose rows (matrix_mul (const 1) rows (.transpose (.fin hn) (poly_rowsOf hB members) members)
    (Poly.transpose members hV rows).matrix_intCast (.fin hn)
    (low := (low_rowsOf hB).transpose.mul (Low.transpose low).intCast (PolyEnum.card_bd members))) (.fin hn)).ofFn_fun

/-- Size reduction. -/
theorem poly_sizeReduced (hn : PolyU Γ n) (hB : Poly Γ B) (h : ∀ i, Indep (B i)) :
    Poly Γ fun i => combine (B i) (sizeRed (gramL (B i))) :=
  have members := enum_members hn hB h
  (poly_combine hn hB ((poly_gramL hB members).sizeRed (fun i => gsSq_ne_zero (h i).posDef) members)).resize_small
    (small_reduced hn.bd hB.leafCount hB.leafCount) fun i =>
      have ⟨indep, lat, size, norms⟩ := (h i).sizeRed
      ⟨indep, size, lat.le, norms.le⟩

@[poly] theorem poly_coords (hB : Poly Γ B) (hx : Poly Γ x) (hn : Known hx.enum_of_fun := by poly)
    (members : Known (PolyEnum.fin hB.un_length) := by poly [QL.P02.enum_members]) :
    Poly Γ fun i => coords (B i) (x i) :=
  Common.poly_coords_of_dual (PolyEnum.un members).bd
    (poly_dualRows_of_gram (PolyEnum.un hn) hB (poly_gramL hB members) members) hx

@[poly] theorem poly_spanZ (hn : PolyU Γ n) (hB : Poly Γ B) : Poly Γ fun i => listSpan ℤ (B i) :=
  zspan_list (poly_zero hn) hB

@[poly] theorem poly_mem_spanQ (hx : Poly Γ x) (hB : Poly Γ B) : Poly Γ fun i => x i ∈ listSpan ℚ (B i) := by
  exact Poly.sub_mem (const 1) hx (span_list (const 1) hx.enum_of_fun hB)

@[poly] theorem poly_mem_spanZ (hx : Poly Γ x) (hB : Poly Γ B) : Poly Γ fun i => x i ∈ listSpan ℤ (B i) :=
  zmem hx (zspan_list hx.z_zero_of hB) fun _ => fg_listSpan _

/-- The indices are read off the members of the list. -/
@[poly low] theorem poly_pickBasis_list (hS : Poly Γ S) : Poly Γ fun i => pickBasis (S i) := by
  classical
  refine (Poly.keepNew (old := fun _ L x => x ∈ listSpan ℚ L) hS (poly_mem_spanQ var.snd var.fst)).congr fun i => ?_
  simpa only [Set.image_id] using! (keepIndep_eq_keepNew (K := ℚ) (v := id) (l := S i)).symm

@[poly] theorem poly_spanQ (hn : PolyU Γ n) (hB : Poly Γ B) : Poly Γ fun i => listSpan ℚ (B i) :=
  span_list (const 1) (.fin hn) hB

@[poly] theorem poly_projL (hn : PolyU Γ n) (hB : Poly Γ B) : Poly Γ fun i => projL (B i) := (poly_spanQ hn hB).projOf

@[poly] theorem poly_one_sub_projL (hn : PolyU Γ n) (hB : Poly Γ B) : Poly Γ fun i => 1 - projL (B i) :=
  (matrix_one (const 1) (.fin hn)).matrix_sub (poly_projL hn hB)

@[poly] theorem poly_indep (hB : Poly Γ B) : Poly Γ fun i => Indep (B i) :=
  (Poly.linearIndependent (const 1) (poly_rowsOf hB).rows).congr fun _ => propext indep_iff_rat.symm

/-- The squared Gram-Schmidt norms are quotients of minors of the Gram matrix. -/
theorem small_gsSq (hB : PBd Γ fun i => leafCount (B i)) (h : ∀ i, Indep (B i)) :
    Small Γ (fun _ => ℚ) fun i q => ∃ k, q = gsSq (gramL (B i)) k := by
  have minors : Small Γ (fun _ => ℚ) fun i q => ∃ k, ∃ le : k ≤ (B i).length, q = (lead (gramL (B i)) le).det := by
    refine .of_le (m := fun i => leafCount (1 : ℚ) * (24 * (4 * (4 * leafCount (B i) + 1)) + 36)) (by poly) ?_
    rintro i _ ⟨k, le, rfl⟩
    have rows : leafCount ((rowsOf (B i)).submatrix (Fin.castLE le) id) ≤ 4 * leafCount (B i) + 1 :=
      (leafCount_submatrix_fin_le _ (Fin.castLE_injective le) Function.injective_id).trans (leafCount_rowsOf_le (h i))
    have height := HtOn.gram_minors ((rowsOf (B i)).submatrix (Fin.castLE le) id)
      (by simpa using le.trans (h i).length_le)
    exact (height.of_le (Nat.mul_le_mul_left 4 rows)).leafCount_le ⟨_, fun _ _ => .inl rfl, rfl⟩
  refine ((minors.prod minors).image (f := fun _ p => p.1 / p.2) (var.fst.rat_div var.snd)).mono ?_
  rintro i _ ⟨k, rfl⟩
  have ne := gsSq_ne_zero (h i).posDef
  refine ⟨((lead _ k.2).det, (lead _ k.2.le).det), ⟨⟨_, k.2, rfl⟩, _, k.2.le, rfl⟩, ?_⟩
  dsimp only
  rw [det_lead_succ ne, mul_div_cancel_left₀ _ (det_lead_ne_zero ne _)]

/-- One elimination gives all the norms. -/
@[poly] theorem poly_gsList (hB : Poly Γ B) (h : ∀ i, Indep (B i)) :
    Poly Γ fun i => List.ofFn (gsSq (gramL (B i))) :=
  ((poly_gramL hB).gsSq_fun fun i => gsSq_ne_zero (h i).posDef).ofFn_fun.resize_small
    ((small_gsSq hB.leafCount h).list (.length hB)) fun _ =>
      ⟨List.length_ofFn.le, fun _ e => ((List.mem_ofFn' ..).1 e).imp fun _ => .symm⟩

@[poly] theorem poly_gsMaxSq (hB : Poly Γ B) (h : ∀ i, Indep (B i)) : Poly Γ fun i => gsMaxSq (B i) :=
  (poly_gsList hB h).rat_foldr_max.resize_small ((const 0).small.or (small_gsSq hB.leafCount h)) fun _ =>
    (List.foldr_max_eq_or_mem ..).imp_right fun e => ((List.mem_ofFn' ..).1 e).imp fun _ => .symm

@[poly] theorem poly_lll (hn : PolyU Γ n) (hB : Poly Γ B) (h : ∀ i, Indep (B i)) : Poly Γ fun i => lll (B i) :=
  have members := enum_members hn hB h
  have rows := Low.of_poly (poly_rowsOf hB)
  (poly_combine hn hB ((poly_gramL hB members).lllRat (fun i => (h i).posDef)
    (low := rows.mul rows.transpose (PolyEnum.fin hn).card_bd))).resize_small
    (small_reduced hn.bd hB.leafCount hB.leafCount) fun i =>
      have ⟨indep, lat, _, red, le⟩ := (h i).lll
      ⟨indep, red.size, lat.le, le⟩

/-- The basis of P02 Fact 2.1 (b), when the Gram matrix and the dual basis of `B` are at hand. -/
theorem poly_basisFrom_of (hn : PolyU Γ n) (hB : Poly Γ B) (hU : Poly Γ U) (h : ∀ i, Indep (B i))
    (h' : ∀ i, Indep (U i)) (len : ∀ i, (U i).length = (B i).length) (mem : ∀ i, ∀ u ∈ U i, u ∈ listSpan ℤ (B i))
    (gram : Poly Γ fun i => gramL (B i)) (dual : Poly Γ fun i => (Common.dualOf (rowsOf (B i))ᵀ)ᵀ) :
    Poly Γ fun i => basisFrom (B i) (U i) := by
  have members := enum_members hn hB h
  have coordinates : Poly Γ fun i => of fun (j : Fin (B i).length) k => (coords (B i) ((U i).getD j 0) k).num :=
    matrix_of (lam members (fun_map (φ := fun _ => Rat.num)
      (Common.poly_coords_of_dual members.un.bd.weaken dual.weaken
        (hU.weaken.list_getD var.fin_val (poly_zero hn).weaken)) var.rat_num))
  have transform := Poly.basisOfFullRank gram coordinates (fun i => (h i).posDef)
    (fun i => (h i).det_coords_ne_zero (h' i) (len i) (mem i)) members
  refine (poly_combine hn hB transform).resize_small (small_reduced hn.bd hB.leafCount hU.leafCount) fun i => ?_
  obtain ⟨indep, lat, -, -, le, -⟩ := (h i).basisFrom (h' i) (len i) (mem i)
  exact ⟨indep, (h i).sizeReduced_basisFrom (h' i) (len i) (mem i), lat.le, le⟩

theorem poly_basisFrom (hn : PolyU Γ n) (hB : Poly Γ B) (hU : Poly Γ U) (h : ∀ i, Indep (B i)) (h' : ∀ i, Indep (U i))
    (len : ∀ i, (U i).length = (B i).length) (mem : ∀ i, ∀ u ∈ U i, u ∈ listSpan ℤ (B i)) :
    Poly Γ fun i => basisFrom (B i) (U i) :=
  have members := enum_members hn hB h
  have gram := poly_gramL hB members
  poly_basisFrom_of hn hB hU h h' len mem gram (poly_dualRows_of_gram hn hB gram members)

@[poly] theorem poly_interBasis (hn : PolyU Γ n) (hB : Poly Γ B) (hG : Poly Γ G) :
    Poly Γ fun i => interBasis (B i) (G i) :=
  (zinf_subspace (const 1) (poly_spanZ hn hB) (poly_spanQ hn hG) fun _ => fg_listSpan _).zgen_list

/-- The adapted basis, when the projection along `G` is at hand. -/
theorem poly_adapted_of (hn : PolyU Γ n) (hB : Poly Γ B) (hπ : Poly Γ fun i => 1 - projL (G i))
    (members : Known (PolyEnum.fin hB.un_length) := by poly [QL.P02.enum_members]) :
    Poly Γ fun i => adapted (B i) (G i) :=
  poly_combine hn hB (RatLat.poly_kerFirst members (matrix_mul (const 1) members hπ
    (.transpose (.fin hn) (poly_rowsOf hB members) members) (.fin hn)) (.fin hn)).transpose_sq members members

@[poly] theorem poly_adapted (hn : PolyU Γ n) (hB : Poly Γ B) (hG : Poly Γ G)
    (members : Known (PolyEnum.fin hB.un_length) := by poly [QL.P02.enum_members]) :
    Poly Γ fun i => adapted (B i) (G i) :=
  poly_adapted_of hn hB (poly_one_sub_projL hn hG) members

@[poly] theorem poly_dualL (hn : PolyU Γ n) (hB : Poly Γ B)
    (members : Known (PolyEnum.fin hB.un_length) := by poly [QL.P02.enum_members]) : Poly Γ fun i => dualL (B i) :=
  (poly_dualRows_of_gram hn hB (poly_gramL hB members) members).rows.ofFn_fun

/-- The dual basis as a matrix, from the list of its members. -/
theorem poly_dualOf_of_dualL (hn : PolyU Γ n) (hB : Poly Γ B) (hD : Poly Γ fun i => dualL (B i)) :
    Poly Γ fun i => (Common.dualOf (rowsOf (B i))ᵀ)ᵀ := by
  refine hD.share ?_
  keep hD
  exact Poly.congr (a := fun i => (of fun j => (dualL (B i)).getD j 0 : Matrix (Fin (B i).length) _ ℚ)) (by poly)
    fun _ => funext (getD_cols _)

@[poly] theorem poly_nearest (hB : Poly Γ B) (ht : Poly Γ t) (h : ∀ i, Indep (B i))
    (hn : Known ht.enum_of_fun := by poly) : Poly Γ fun i => nearest (B i) (t i) := by
  have members := enum_members (PolyEnum.un hn) hB h
  have plane := (poly_gramL hB members).nearestPlane (fun i => gsSq_ne_zero (h i).posDef)
    ((poly_coords hB ht hn members).pi_neg var.ring_neg)
  have coefficients := fun_map (φ := fun _ (z : ℤ) => ((-z : ℤ) : ℚ)) plane var.int_neg.rat_intCast
  exact (Poly.vecMul (const 1) hn coefficients (poly_rowsOf hB members)).congr fun _ => (nearest_eq ..).symm

theorem poly_map_mulVec {A : ∀ i, QMat (n i)} (hA : Poly Γ A) (hB : Poly Γ B) : Poly Γ fun i => (B i).map (A i *ᵥ ·) :=
  hB.list_map (f := fun i x => A i *ᵥ x) (mulVec (const 1) hA.weaken var)

end QL.P02

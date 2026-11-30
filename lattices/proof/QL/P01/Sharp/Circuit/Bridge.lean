/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Five.SharpCircuits
public import QL.P01.Sieve.Group.Read
public import QL.P01.Decoder.Lattices
import QL.P01.Sieve.Group.ClassState
import QL.Data.ZModule.Subgroup
import QL.Data.Matrix.Elim
public import QL.Poly.Basic
import QL.LinAlg.Matrix.Inverse

/-! # The pair `J ⊆ J♯` of an integral lattice (the beginning of Section 38; the proof of Proposition 38.1)

`J` is `integerVectors ι` with the Gram matrix `G`. -/

public section

namespace QL.Sharp

open Matrix QL.Pair QL.Decoder
open scoped Pointwise

variable {ι κ : Type} [Fintype κ]

theorem rankTwo_le_card (G : Matrix ι κ ℤ) : rankTwo G ≤ Fintype.card κ := rank_le_card_width _

theorem rankTwo_conj_le [Fintype ι] (T : Matrix κ ι ℤ) (G : Matrix ι ι ℤ) : rankTwo (T * G * Tᵀ) ≤ rankTwo G := by
  change ((T * G * Tᵀ).map (Int.castRingHom (ZMod 2))).rank ≤ _
  rw [Matrix.map_mul, Matrix.map_mul]
  exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)

private theorem rank_cons_le {K κ : Type} [Field K] [Fintype κ] {m : ℕ} (v : κ → K) (A : Matrix (Fin m) κ K) :
    (of (vecCons v A)).rank ≤ A.rank + 1 := by
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row, show (of (vecCons v A)).row = Fin.cons v A.row from rfl,
    Fin.range_cons, Submodule.span_insert, add_comm]
  exact (Submodule.finrank_add_le_finrank_add_finrank ..).trans
    (Nat.add_le_add_right ((finrank_span_le_card _).trans (by simp)) _)

/-- One more row and one more column increase the rank modulo `2` by at most two. -/
theorem rankTwo_border_le {m : ℕ} (n : ℤ) (p p' : Fin m → ℤ) (G : Matrix (Fin m) (Fin m) ℤ) :
    rankTwo (border n p p' G) ≤ rankTwo G + 2 := by
  rw [rankTwo, border_map]
  refine (rank_cons_le ..).trans (Nat.succ_le_succ ?_)
  refine (rank_transpose _).ge.trans (.trans (le_of_eq (congrArg rank ?_)) ((rank_cons_le (fun i => (p' i : ZMod 2))
    (G.map Int.cast)ᵀ).trans_eq (congrArg (· + 1) (rank_transpose _))))
  ext i j
  cases i using Fin.cases <;> rfl

theorem rankTwo_two_mul_smul (a : ℤ) (G : Matrix ι κ ℤ) : rankTwo ((2 * a) • G) = 0 := by
  refine (congrArg rank ?_).trans rank_zero
  ext
  simp [show (2 : ZMod 2) = 0 from rfl]

theorem toInt_ratL (P : Submodule ℤ (ι → ℤ)) : toInt (ratL P) = P := Submodule.ext fun _ => ratV_mem_ratL

/-- `2^(rank modulo 2)` is the index of `{u : G u ∈ 2 ℤ^ι}`. -/
private theorem index_comap_two [DecidableEq κ] (G : Matrix ι κ ℤ) :
    (((2 : ℤ) • ⊤ : Submodule ℤ (ι → ℤ)).comap G.mulVecLin).toAddSubgroup.index = 2 ^ rankTwo G := by
  let c : (κ → ℤ) →+ κ → ZMod 2 := (Int.castAddHom _).compLeft κ
  have hc : Function.Surjective c := fun y => ⟨fun j => (y j).val, funext fun j => by simp [c]⟩
  let A := (G.map (Int.cast : ℤ → ZMod 2)).mulVecLin
  have e : (((2 : ℤ) • ⊤ : Submodule ℤ (ι → ℤ)).comap G.mulVecLin).toAddSubgroup = A.toAddMonoidHom.ker.comap c := by
    ext u
    refine (Submodule.mem_smul_pointwise_iff_exists ..).trans
      (Iff.trans ?_ (Eq.congr_left (castVec_mulVec (Int.castRingHom (ZMod 2)) G u)))
    simp [funext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, Dvd.dvd, Classical.skolem, eq_comm]
  rw [e, AddSubgroup.index_comap_of_surjective _ hc, AddSubgroup.index_ker]
  exact (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range A)).trans (by rw [Nat.card_zmod]; rfl)

/-- `dim (N + 2 L)/2 L` is the rank modulo `2` of a matrix whose columns are the coordinates of generators of `N`. -/
theorem dimTwo_map [DecidableEq κ] {V : Type} [AddCommGroup V] {φ : (ι → ℤ) →ₗ[ℤ] V} (inj : Function.Injective φ)
    (G : Matrix ι κ ℤ) : dimTwo ((LinearMap.range G.mulVecLin).map φ ⊔ (2 : ℤ) • LinearMap.range φ)
      ((2 : ℤ) • LinearMap.range φ) = rankTwo G := by
  rw [dimTwo, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_right, ← Submodule.map_top φ,
    ← Submodule.map_pointwise_smul, Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup,
    AddSubgroup.relIndex_map_map_of_injective _ _ inj, ← Nat.log_pow one_lt_two (rankTwo G), ← index_comap_two]
  exact congrArg _ (AddSubgroup.index_comap _ G.mulVecLin.toAddMonoidHom).symm

variable [Fintype ι] [DecidableEq ι] {G W : Matrix ι ι ℤ}

/-- A form of odd determinant has full rank modulo `2`. -/
theorem rankTwo_of_odd (h : Odd G.det) : rankTwo G = Fintype.card ι :=
  rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (by rw [← Int.cast_det, h.intCast_zmod_two]; exact isUnit_one))

variable (hG : Matrix.PosDef G)
include hG

/-- The orthogonal summands of `J♯` that lie in `J` are the unimodular summands of `J`. -/
theorem isSummand_dualLat_iff {P : Submodule ℤ (ι → ℚ)} (hP : P ≤ integerVectors ι) :
    (ratM G).bilin.IsSummand P (dualLat G) ↔ IntLat.IsUnimodularSummand G (toInt P) := by
  obtain ⟨Q, rfl⟩ := exists_ratL_eq hP
  rw [toInt_ratL, isSummand_sharp_iff hG]

omit hG [DecidableEq ι] in
theorem isIndecomposable_toInt {P : Submodule ℤ (ι → ℚ)} (hP : P ≤ integerVectors ι) :
    G.bilin.IsIndecomposable (toInt P) ↔ (ratM G).bilin.IsIndecomposable P := by
  obtain ⟨Q, rfl⟩ := exists_ratL_eq hP
  rw [toInt_ratL, isIndecomposable_ratL]

/-- The indecomposable orthogonal summands of `J♯` that lie in `J` are the indecomposable unimodular summands of `J`. -/
theorem indecomposable_dualLat_iff {P : Submodule ℤ (ι → ℚ)} (hP : P ≤ integerVectors ι) :
    (ratM G).bilin.IsSummand P (dualLat G) ∧ (ratM G).bilin.IsIndecomposable P ↔
      IntLat.IsUnimodularSummand G (toInt P) ∧ G.bilin.IsIndecomposable (toInt P) :=
  (isSummand_dualLat_iff hG hP).and (isIndecomposable_toInt hP).symm

theorem unitsAll_map_toInt {l : List (Submodule ℤ (ι → ℚ))}
    (h : SummandsAll (ratM G) (dualLat G) (integerVectors ι) l) :
    Sieve.UnitsAll G (l.map toInt) := by
  refine fun Q => List.mem_map.trans ⟨?_, fun unit => ⟨ratL Q, (h _).2 ?_, toInt_ratL Q⟩⟩
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨summand, indecomposable, le⟩ := (h P).1 hP
    exact (indecomposable_dualLat_iff hG le).1 ⟨summand, indecomposable⟩
  · obtain ⟨summand, indecomposable⟩ := (indecomposable_dualLat_iff hG ratL_le_std).2 ((toInt_ratL Q).symm ▸ unit)
    exact ⟨summand, indecomposable, ratL_le_std⟩

theorem unitsOk_map_toInt {l : List (Submodule ℤ (ι → ℚ))} (h : SummandsOk (ratM G) (dualLat G) (integerVectors ι) l)
    (ne : ∀ P ∈ l, P ≠ ⊥) : Sieve.UnitsOk G (l.map toInt) := by
  refine ⟨List.forall_mem_map.2 fun P hP => ⟨?_, (isSummand_dualLat_iff hG (h.le P hP)).1 (h.summand P hP)⟩,
    List.pairwise_map.2 (h.orth.imp fun le u hu v hv =>
      Int.cast_eq_zero.1 ((G.bilin_map (Int.castRingHom ℚ) v u).symm.trans (le hu _ hv)))⟩
  obtain ⟨Q, rfl⟩ := exists_ratL_eq (h.le P hP)
  exact (toInt_ratL Q).symm ▸ ratL_eq_bot.not.1 (ne _ hP)

omit hG in
/-- PAPER. Section 38: for a basis of `J` and the dual basis of `J♯` the matrix of the inclusion `J → J♯` is the Gram
matrix. -/
theorem single_eq_sum_dualRows (hG : Matrix.PosDef G) (j) : Pi.single j 1 = ∑ i, G i j • dualRows G 1 i := by
  have column : ∑ i, G i j • ratV ((1 : Matrix _ _ ℤ) i) = ratM G *ᵥ Pi.single j 1 := by
    ext k; simp [ratV, one_apply]
  simp only [dualRows, ← mulVec_smul, ← mulVec_sum]
  rw [column, inv_mulVec_cancel _ hG.map_intCast.isUnit_det]

omit hG in
/-- PAPER. Section 38: hence `dim (J + 2 J♯)/2 J♯` is the rank of the Gram matrix modulo `2`. -/
theorem dimTwo_dualLat (hG : Matrix.PosDef G) : dimTwo (integerVectors ι ⊔ (2 : ℤ) • dualLat G)
    ((2 : ℤ) • dualLat G) = rankTwo G := by
  let φ : (ι → ℤ) →ₗ[ℤ] ι → ℚ := (ratM G)⁻¹.mulVecLin.restrictScalars ℤ ∘ₗ ratV
  have dual : LinearMap.range φ = dualLat G := SetLike.coe_injective (Sieve.range_ofDual hG)
  have inclusion j : φ (G.col j) = Pi.single j 1 := by
    have column : G.col j = ∑ i, G i j • (1 : Matrix ι ι ℤ) i := by ext; simp [one_apply]
    simp only [column, map_sum, map_zsmul, single_eq_sum_dualRows hG j]
    rfl
  have integral : (LinearMap.range G.mulVecLin).map φ = integerVectors ι := by
    rw [range_mulVecLin, Submodule.map_span, ← Set.range_comp, isBasis_integerVectors.spannedLattice_eq.symm]
    exact congrArg _ (congrArg _ (funext inclusion))
  exact dual ▸ integral ▸ dimTwo_map (φ := φ) (Sieve.ofDual_injective hG) G

omit hG

omit [DecidableEq ι] in
open LinearMap.BilinForm in
/-- If `χ₀` is orthogonal to all `χ_i` and `χ'_i - χ_i` is a multiple of `χ₀`, then the Gram-Schmidt vectors of
`χ₀, χ'₁, …, χ'_m` are `χ₀, χ̃₁, …, χ̃_m`. -/
private theorem gs_cons {m : ℕ} {S : Matrix ι ι ℚ} (hS : S.IsSymm) {χ₀ : ι → ℚ} {χ : Fin m → ι → ℚ} (h₀ : quad S χ₀ ≠ 0)
    (orth : ∀ i, S.bilin χ₀ (χ i) = 0) (c : Fin m → ℚ) :
    S.bilin.gramSchmidt (vecCons χ₀ fun i => χ i + c i • χ₀) = vecCons χ₀ (S.bilin.gramSchmidt χ) := by
  have orth' (j) : S.bilin χ₀ (S.bilin.gramSchmidt χ j) = 0 :=
    (Submodule.span_le (p := LinearMap.ker (S.bilin χ₀))).2 (Set.forall_mem_image.2 fun i _ => orth i)
      ((span_gramSchmidt χ isLowerSet_univ).le (Submodule.subset_span ⟨j, trivial, rfl⟩))
  funext i
  induction i using WellFoundedLT.induction with | ind i ih => ?_
  rw [gramSchmidt_eq, Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_Iio.1 hj)]]
  cases i using Fin.cases with
  | zero => simp [← Finset.filter_gt_eq_Iio]
  | succ i =>
    rw [cons_val_succ, cons_val_succ, gramSchmidt_eq χ i]
    simp [← Finset.filter_gt_eq_Iio, Finset.sum_filter, Fin.sum_univ_succ, hS.bilin_comm (χ i) χ₀, orth, orth',
      bilin_self, h₀, add_sub_add_comm]

/-- The squared norms of the Gram-Schmidt vectors of `χ₀, χ'₁, …, χ'_m`, computed in the coordinates for the basis dual
to that of `ℚ e₀ ⊕ Λ'_ℚ`. -/
theorem gsSq_glue {m : ℕ} {G W : Matrix (Fin m) (Fin m) ℤ} {x₀ : Fin m → ℚ} {ϑ : ℚ} {p k : Fin m → ℤ} {n : ℤ}
    (h : Glue G x₀ ϑ p n) : gsSq (ratM (border 1 0 k W) * (ratM (border n p p G))⁻¹ * (ratM (border 1 0 k W))ᵀ) =
      vecCons (1 / ϑ) (gsSq (ratM W * (ratM G)⁻¹ * (ratM W)ᵀ)) := by
  have e : ratM (border 1 0 k W) * (ratM (border n p p G))⁻¹ * (ratM (border 1 0 k W))ᵀ =
      border 1 0 (ratV k - ratM W *ᵥ x₀) (ratM W) * border ϑ⁻¹ 0 0 (ratM G)⁻¹ *
        (border 1 0 (ratV k - ratM W *ᵥ x₀) (ratM W))ᵀ := by
    have one : border 1 0 0 1 = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) := by
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [one_apply, eq_comm]
    have shear : (border 1 x₀ 0 1)⁻¹ = border 1 (-x₀) 0 1 := inv_eq_right_inv (by simp [border_mul, one])
    have blocks : (border ϑ 0 0 (ratM G))⁻¹ = border ϑ⁻¹ 0 0 (ratM G)⁻¹ :=
      inv_eq_right_inv (by simp [border_mul, one, h.pos.ne', mul_nonsing_inv _ h.form.map_intCast.isUnit_det])
    have sheared : ratM (border 1 0 k W) * (border 1 (-x₀) 0 1)ᵀ = border 1 0 (ratV k - ratM W *ᵥ x₀) (ratM W) := by
      simp [border_map, border_mul, sub_eq_add_neg, mulVec_neg]
      rfl
    rw [← h.gram_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv, shear, blocks, ← sheared,
      transpose_mul]
    simp only [Matrix.mul_assoc, transpose_transpose]
  let S := border ϑ⁻¹ 0 0 (ratM G)⁻¹
  let χ₀ : Fin (m + 1) → ℚ := vecCons 1 0
  let χ (i) : Fin (m + 1) → ℚ := vecCons 0 (ratM W i)
  have symm : (ratM G)⁻¹ᵀ = (ratM G)⁻¹ := h.form.map_intCast.inv.isSymm
  have hS : S.IsSymm := by simp [S, IsSymm, symm]
  have first : quad S χ₀ = 1 / ϑ := by simp [S, χ₀, quad_apply]
  have others : ratM W * (ratM G)⁻¹ * (ratM W)ᵀ = gramOn S.bilin χ := by
    exact Matrix.ext fun i j => (conj_apply ..).trans (by simp [S, χ, bilin_apply])
  have rows : border 1 0 (ratV k - ratM W *ᵥ x₀) (ratM W) =
      of (vecCons χ₀ fun i => χ i + (ratV k - ratM W *ᵥ x₀) i • χ₀) := by simp [border, χ₀, χ]
  ext i
  rw [e, rows, others, ← gramQ_eq]
  refine (quad_gs_eq hS (vecCons χ₀ _) i).symm.trans ?_
  rw [gs_cons hS (first ▸ one_div_ne_zero h.pos.ne') (by simp [S, χ₀, χ, bilin_apply])]
  exact i.cases first fun i => quad_gs_eq hS ..

/-- The Gram matrix of vectors of `Λ♯` is the same when they are read as vectors of `Λ'♯`, the rows of `B` being a basis
of `Λ'`. -/
theorem gram_sublattice {B : Matrix ι ι ℤ} (hB : B.det ≠ 0) :
    ratM (W * Bᵀ) * (ratM (B * G * Bᵀ))⁻¹ * (ratM (W * Bᵀ))ᵀ = ratM W * (ratM G)⁻¹ * (ratM W)ᵀ := by
  have h : IsUnit (ratM B).det := ((det_map_ne_zero Int.cast_injective).2 hB).isUnit
  have h' := isUnit_det_transpose _ h
  simp only [Matrix.map_mul, transpose_map, Matrix.mul_inv_rev, transpose_mul, transpose_transpose, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ h', nonsing_inv_mul_cancel_left _ _ h]

theorem _root_.QL.Decoder.IsGsDual.isFrame {r : ℕ} {G W : Matrix (Fin r) (Fin r) ℤ} {R : ℚ} (h : IsGsDual G W R)
    (hG : Matrix.PosDef G) : IsFrame (ratM G) (dualLat G) (dualRows G W) R :=
  Sieve.isFrame_dualRows hG h.det_ne fun i => Rat.cast_le.2 (h.short i)

private theorem toInt_eq_span {r : ℕ} {P : Submodule ℤ (Fin r → ℚ)} (le : P ≤ ℤ^r) :
    toInt P = .span ℤ (Set.range fun j k => (zgen P j k).num) := by
  have fg : P.FG := .of_le Submodule.IsLattice.fg le
  have cast j : ratV (fun k => (zgen P j k).num) = zgen P j := by
    obtain ⟨u, e⟩ := mem_integerVectors_iff_ratV.1 (le ((isBasis_zgen fg).mem j))
    simp [← e, ratV]
  refine le_antisymm (fun u hu => mem_span_iff_latticePoint.2 ⟨zCoord P (ratV u), ratV_injective ?_⟩)
    (Submodule.span_le.2 (Set.forall_mem_range.2 fun j => show ratV _ ∈ P from cast j ▸ (isBasis_zgen fg).mem j))
  conv_rhs => rw [← (isBasis_zgen fg).latticePoint_intSolve hu]
  ext k
  have entry j : ((zgen P j k).num : ℚ) = zgen P j k := congrFun (cast j) k
  simp [latticePoint_apply, ratV, entry]

variable {Γ : Ctx} {r : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}

theorem poly_rankTwo (hr : PolyU Γ r) (hG : Poly Γ G) : Poly Γ fun i => rankTwo (G i) := by poly [rankTwo]

/-- The dual lattice, from the inverse of the Gram matrix. -/
theorem poly_dualLat (inverse : Poly Γ fun i => (ratM (G i))⁻¹) (form : ∀ i, Matrix.PosDef (G i)) :
    Poly Γ fun i => dualLat (G i) :=
  have hn := inverse.enum_of_matrix
  (Poly.zrange_int (f := fun i => (ratM (G i))⁻¹.mulVecLin.restrictScalars ℤ ∘ₗ ratV) hn
    (.pi_zero hn (.const 0)) (.mulVec (.const 1) inverse.weaken (by poly))).congr
    fun i => Submodule.ext fun _ => (exists_congr fun _ => eq_comm).trans (mem_dualLat (form i)).symm

theorem poly_toInt {P : ∀ i, Submodule ℤ (Fin (r i) → ℚ)} (hr : PolyU Γ r) (hP : Poly Γ P)
    (le : ∀ i, P i ≤ ℤ^(r i)) : Poly Γ fun i => toInt (P i) :=
  (Poly.zspan_range (.pi_zero (.fin hr) (.const 0)) ((Poly.zgen hP).fun_map
    (φ := fun _ x k => (x k).num) (Poly.var.fun_map (φ := fun _ => Rat.num) Poly.var.rat_num))).congr
    fun i => by exact (toInt_eq_span (le i)).symm

end QL.Sharp

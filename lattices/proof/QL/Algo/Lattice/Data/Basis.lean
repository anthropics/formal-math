/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Integer.Columns
import QL.Algo.Lattice.Rat.Space
public import QLStatement.Base.Routines.Bases
public import QL.Lattice.Euclid.Integer.Points
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import QL.Algo.Lattice.Rat.Gram
import QL.LinAlg.Form.Rational
import QL.Lattice.Euclid.Flag.Basic
import QL.LinAlg.Matrix.Inverse
public import QL.LinAlg.Integer.Vectors
public import PaperDetails.Common.Norms
public import PaperDefs.Common.Lattices
public import PaperDetails.Common.Sublattices

/-! # The lattice of the columns of a rational matrix -/

public section

namespace QL.Common

open Module Submodule Set Matrix InnerProductSpace Euclid
open scoped Pointwise ENNReal RealInnerProductSpace

variable {d n m : ℕ} {B : RatMatrix d n} {v : RatVector d}

/-! ## Points -/

theorem pt_mulVec (B : RatMatrix d n) (x : RatVector n) :
    toSpace (B *ᵥ x) = ∑ j, (x j : ℝ) • toSpace (B.col j) := by
  ext; simp [mulVec, dotProduct, mul_comm]

/-- Rational vectors are independent over `ℝ` if and only if they are over `ℚ`. -/
theorem linearIndependent_pt {ι : Type} {v : ι → RatVector d} :
    LinearIndependent ℝ (fun i => toSpace (v i)) ↔ LinearIndependent ℚ v :=
  ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.linearIndependent_iff
    (v := fun i => algebraMap ℚ ℝ ∘ v i) (LinearEquiv.ker _)).trans linearIndependent_algebraMap_comp_iff

private theorem pt_mem_span_of_mem {S : Set (RatVector d)} (h : v ∈ span ℚ S) : toSpace v ∈ span ℝ (toSpace '' S) :=
  span_induction (fun _ hx => subset_span (mem_image_of_mem _ hx)) (by simp)
    (fun _ _ _ _ a b => by simpa using add_mem a b) (fun _ _ _ a => toSpace_smul .. ▸ smul_mem _ _ a) h

private theorem exists_span_pt (S : Set (RatVector d)) :
    ∃ b : Fin (finrank ℚ (span ℚ S)) → RatVector d, LinearIndependent ℚ b ∧
    span ℚ (range b) = span ℚ S ∧ span ℝ (range fun i => toSpace (b i)) = span ℝ (toSpace '' S) := by
  obtain ⟨b, mem, e, hb⟩ := exists_fun_fin_finrank_span_eq ℚ S
  refine ⟨b, hb, e, (span_mono (range_subset_iff.2 fun i => mem_image_of_mem _ (mem i))).antisymm (span_le.2 ?_)⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa [← range_comp'] using pt_mem_span_of_mem (e.ge (subset_span hx))

theorem finrank_span_pt (S : Set (RatVector d)) : finrank ℝ (span ℝ (toSpace '' S)) = finrank ℚ (span ℚ S) := by
  obtain ⟨b, hb, -, e⟩ := exists_span_pt S
  rw [← e, finrank_span_eq_card (linearIndependent_pt.2 hb), Fintype.card_fin]

theorem pt_mem_span {S : Set (RatVector d)} : toSpace v ∈ span ℝ (toSpace '' S) ↔ v ∈ span ℚ S := by
  refine ⟨fun h => by_contra fun h' => ?_, pt_mem_span_of_mem⟩
  obtain ⟨b, hb, e, e'⟩ := exists_span_pt S
  exact (linearIndependent_finSucc.1 (linearIndependent_pt.2 (hb.finCons (e.symm ▸ h')))).2 (e'.ge h)

theorem norm_pt_two_sq (v : RatVector d) : ‖toSpace v‖ ^ 2 = (v ⬝ᵥ v : ℚ) := by
  rw [← inner_toSpace, real_inner_self_eq_norm_sq]

theorem norm_pt_two (v : RatVector d) : ‖toSpace v‖ = √(v ⬝ᵥ v : ℚ) := by
  rw [← norm_pt_two_sq, Real.sqrt_sq (norm_nonneg _)]

theorem abs_le_norm_pt (v : RatVector d) (i : Fin d) : |(v i : ℝ)| ≤ ‖toSpace v‖ :=
  PiLp.norm_apply_le (toSpace v) i

theorem norm_pt_le_sum (v : RatVector d) : ‖toSpace v‖ ≤ ∑ i, |(v i : ℝ)| := by
  have e : toSpace v = ∑ i, PiLp.single 2 i (v i : ℝ) := by ext; simp [Pi.single_apply]
  rw [e]
  exact norm_sum_le_of_le _ fun i _ => by simp [-Rat.norm_cast_real]

/-! ## Membership -/

private theorem latticeWithNorm_eq_map (p : ℝ≥0∞) (B : RatMatrix d n) :
    latticeWithNorm p B = (qlat B).map (toLpSpace p) := by
  rw [qlat, map_span, ← range_comp]
  rfl

theorem mem_latticeWithNorm {p : ℝ≥0∞} : toLpSpace p v ∈ latticeWithNorm p B ↔ v ∈ qlat B :=
  latticeWithNorm_eq_map p B ▸
    ⟨fun ⟨_, hw, e⟩ => castPoint_injective Rat.cast_injective e ▸ hw, mem_map_of_mem (f := toLpSpace p)⟩

theorem exists_of_mem_latticeWithNorm {p : ℝ≥0∞} {y : LpSpace p d} (h : y ∈ latticeWithNorm p B) :
    ∃ v ∈ qlat B, toLpSpace p v = y := mem_map.1 (latticeWithNorm_eq_map p B ▸ h)

private theorem latP_eq_map (B : RatMatrix d n) : latticeOf B = (qlat B).map toSpace := latticeWithNorm_eq_map 2 B

theorem mem_latP_iff_qlat : toSpace v ∈ latticeOf B ↔ v ∈ qlat B := mem_latticeWithNorm (p := 2)

theorem latP_le_iff_qlat {C : RatMatrix d m} : latticeOf B ≤ latticeOf C ↔ qlat B ≤ qlat C := by
  rw [latP_eq_map, latP_eq_map]
  exact map_le_map_iff_of_injective toSpace_injective ..

theorem mem_latP : toSpace v ∈ latticeOf B ↔ ∃ z : Fin n → ℤ, v = B *ᵥ ratV z :=
  mem_latP_iff_qlat.trans (mem_spannedLattice_col.trans (exists_congr fun _ => eq_comm))

theorem mem_latP_iff {y : EuclideanSpace ℝ (Fin d)} : y ∈ latticeOf B ↔ ∃ z : Fin n → ℤ, y = toSpace (B *ᵥ ratV z) :=
  ⟨fun h => have ⟨_, hv, e⟩ := latP_eq_map B ▸ h; have ⟨z, hz⟩ := mem_spannedLattice_col.1 hv;
    ⟨z, e ▸ congrArg _ hz.symm⟩,
    fun ⟨z, e⟩ => e ▸ mem_latP.2 ⟨z, rfl⟩⟩

theorem exists_pt_of_mem {y : EuclideanSpace ℝ (Fin d)} (h : y ∈ latticeOf B) : ∃ v, y = toSpace v :=
  have ⟨_, e⟩ := mem_latP_iff.1 h
  ⟨_, e⟩

theorem mulVec_mem_latP (B : RatMatrix d n) (z : Fin n → ℤ) : toSpace (B *ᵥ ratV z) ∈ latticeOf B :=
  mem_latP.2 ⟨z, rfl⟩

theorem col_mem_latP (B : RatMatrix d n) (j : Fin n) : toSpace (B.col j) ∈ latticeOf B := subset_span ⟨j, rfl⟩

theorem latP_le_iff {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} : latticeOf B ≤ L ↔ ∀ j, toSpace (B.col j) ∈ L :=
  span_le.trans range_subset_iff

theorem latP_le_latP_iff {B' : RatMatrix d m} :
    latticeOf B' ≤ latticeOf B ↔ ∃ U : Matrix (Fin n) (Fin m) ℤ, B' = B * ratM U :=
  latP_le_iff_qlat.trans spannedLattice_col_le_iff

theorem latP_mul_le (B : RatMatrix d n) (U : Matrix (Fin n) (Fin m) ℤ) :
    latticeOf (B * ratM U) ≤ latticeOf B :=
  latP_le_latP_iff.2 ⟨U, rfl⟩

theorem latP_mul (B : RatMatrix d n) {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det) :
    latticeOf (B * ratM U) = latticeOf B := by
  rw [latP_eq_map, latP_eq_map, qlat, spannedLattice_col_mul_unit B hU, qlat]

theorem latP_smul (c : ℚ) (B : RatMatrix d n) : latticeOf (c • B) = (c : ℝ) • latticeOf B := by
  rw [latticeOf, latticeOf, spannedLattice, spannedLattice, smul_span, ← range_smul]
  exact congrArg _ (congrArg _ (funext fun j => toSpace_smul c (B.col j)))

theorem span_latP (B : RatMatrix d n) :
    span ℝ (latticeOf B : Set (EuclideanSpace ℝ (Fin d))) = span ℝ (range fun j => toSpace (B.col j)) :=
  span_span_of_tower ℤ ℝ _

theorem pt_mem_span_latP_iff_qsub : toSpace v ∈ span ℝ (latticeOf B : Set (EuclideanSpace ℝ (Fin d))) ↔ v ∈ qsub B := by
  rw [span_latP, qsub, ← pt_mem_span, ← range_comp']

/-- The lattices of rational matrices are discrete, also if the columns are dependent. -/
theorem isLat_latP (B : RatMatrix d n) : IsDiscreteLattice (latticeOf B) := by
  have h1 : IsDiscreteLattice (latticeOf (1 : RatMatrix d d)) :=
    isLat_span (linearIndependent_pt.2 (linearIndependent_cols_of_isUnit isUnit_one))
  refine (h1.smul ((B.den : ℚ)⁻¹ : ℚ)).mono (latP_smul .. ▸ latP_le_latP_iff.2 ⟨B.num, ?_⟩)
  rw [smul_mul, Matrix.one_mul]
  exact B.inv_denom_smul_num.symm

theorem isLat_latticeWithNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (B : RatMatrix d n) : IsDiscreteLattice (latticeWithNorm p B) :=
  by
  have := isLat_latP B
  have mem (x : latticeWithNorm p B) : WithLp.toLp 2 x.1.ofLp ∈ latticeOf B :=
    have ⟨_, hv, e⟩ := exists_of_mem_latticeWithNorm x.2
    e ▸ mem_latP_iff_qlat.2 hv
  exact .of_continuous_injective (f := fun x => (⟨_, mem x⟩ : latticeOf B)) (by fun_prop) fun _ _ e =>
    Subtype.ext (WithLp.ofLp_injective p (WithLp.toLp_injective 2 (congrArg Subtype.val e)))

theorem rk_latP (B : RatMatrix d n) : latticeRank (latticeOf B) = B.rank := by
  rw [(isLat_latP B).rk_eq_finrank_linearSpan, linearSpan, span_latP, range_comp' toSpace, finrank_span_pt,
    rank_eq_finrank_span_cols]

/-! ## Bases -/

theorem gram_pt_col (B : RatMatrix d n) : gram ℝ (fun j => toSpace (B.col j)) = (colGram B).map (↑) :=
  Matrix.ext fun i j => inner_toSpace (B.col i) (B.col j)

theorem isBasis_iff_real : HasIndependentColumns B ↔ LinearIndependent ℝ fun j => toSpace (B.col j) :=
  linearIndependent_pt.symm

theorem isBasis_iff_injective : HasIndependentColumns B ↔ Function.Injective B.mulVec :=
  mulVec_injective_iff.symm

theorem isBasis_iff_det {B : RatMatrix n n} : HasIndependentColumns B ↔ B.det ≠ 0 :=
  linearIndependent_cols_iff_isUnit.trans ((isUnit_iff_isUnit_det B).trans isUnit_iff_ne_zero)

theorem isBasis_iff_det_colGram : HasIndependentColumns B ↔ (colGram B).det ≠ 0 := by
  rw [isBasis_iff_real, ← det_gram_ne_zero_iff_linearIndependent, gram_pt_col, ← Rat.cast_ne_zero (α := ℝ),
    Rat.cast_det]

theorem isBasis_iff_posDef : HasIndependentColumns B ↔ (colGram B).PosDef :=
  ⟨fun h => Matrix.posDef_map_ratCast_iff.1 (gram_pt_col B ▸ posDef_gram_of_linearIndependent (isBasis_iff_real.1 h)),
    fun h => isBasis_iff_det_colGram.2 (det_eq_prod_gsSq (gsSq_ne_zero h) ▸
      Finset.prod_ne_zero_iff.2 fun i _ => (gsSq_pos h i).ne')⟩

theorem isBasis_iff_rank : HasIndependentColumns B ↔ B.rank = n := by
  rw [HasIndependentColumns, linearIndependent_iff_card_eq_finrank_span, rank_eq_finrank_span_cols, Fintype.card_fin,
    eq_comm, Set.finrank]

theorem norm_pt_mulVec_sq (B : RatMatrix d n) (x : RatVector n) :
    ‖toSpace (B *ᵥ x)‖ ^ 2 = (quad (colGram B) x : ℚ) := by
  rw [pt_mulVec, ← quad_gram, gram_pt_col]
  exact quad_map (Rat.castHom ℝ) ..

/-- The points of `QL.Given`. -/
theorem pt_col_eq (B : RatMatrix d n) (x : RatVector n) :
    rationalPoint (fun j => toSpace (B.col j)) x = toSpace (B *ᵥ x) :=
  (pt_mulVec B x).symm

theorem latPoint_col_eq (B : RatMatrix d n) (z : Fin n → ℤ) :
    latticePoint (fun j => toSpace (B.col j)) z = toSpace (B *ᵥ ratV z) :=
  (pt_intCast z).symm.trans (pt_col_eq B _)

theorem lat_eq_latOf (B : RatMatrix d n) : latticeOf B = latOf (fun j => toSpace (B.col j)) ⊤ := latOf_top.symm

theorem isFull_iff {v : Fin n → RatVector d} :
    AreIndependentLatticeVectors B v ↔ (∀ i, toSpace (v i) ∈ latticeOf B) ∧
      LinearIndependent ℝ fun i => toSpace (v i) :=
  and_congr_right' linearIndependent_pt.symm

namespace HasIndependentColumns

variable (h : HasIndependentColumns B)
include h

theorem linearIndependent : LinearIndependent ℝ fun j => toSpace (B.col j) := isBasis_iff_real.1 h

theorem posDef : (colGram B).PosDef := isBasis_iff_posDef.1 h

theorem le : n ≤ d := by
  simpa using h.fintype_card_le_finrank

theorem isGram : IsGram (colGram B) fun j => toSpace (B.col j) := ⟨gram_pt_col B, h.linearIndependent⟩

theorem mul {U : RatMatrix n m} (hU : HasIndependentColumns U) : HasIndependentColumns (B * U) :=
  isBasis_iff_injective.2 fun _ _ e =>
    isBasis_iff_injective.1 hU (isBasis_iff_injective.1 h (by simpa only [mulVec_mulVec] using e))

theorem mul_int {U : Matrix (Fin n) (Fin n) ℤ} (hU : U.det ≠ 0) : HasIndependentColumns (B * ratM U) :=
  h.mul (isBasis_iff_det.2 ((det_map_ne_zero Int.cast_injective).2 hU))

theorem smul {c : ℚ} (hc : c ≠ 0) : HasIndependentColumns (c • B) :=
  isBasis_iff_injective.2 fun _ _ e =>
    isBasis_iff_injective.1 h (smul_right_injective _ hc (by simpa only [smul_mulVec] using e))

theorem mulVec_ratV_injective : Function.Injective fun z => B *ᵥ ratV z :=
  (isBasis_iff_injective.1 h).comp ratV_injective

theorem mulVec_ratV_eq_zero {z : Fin n → ℤ} : B *ᵥ ratV z = 0 ↔ z = 0 := by
  simpa using h.mulVec_ratV_injective.eq_iff (b := 0)

theorem isFull : AreIndependentLatticeVectors B B.col := ⟨col_mem_latP B, h⟩

theorem isBasis : IsBasis (fun j => toSpace (B.col j)) (latticeOf B) := ⟨h.linearIndependent, rfl⟩

theorem coe_basis_symm (z : Fin n → ℤ) : ((h.isBasis).toBasis.equivFun.symm z : EuclideanSpace ℝ (Fin d)) = toSpace
    (B *ᵥ ratV z) := by
  simp [pt_mulVec, Int.cast_smul_eq_zsmul]

theorem coords_mulVec (x : RatVector n) : coords B (B *ᵥ x) = x := by
  rw [coords, mulVec_mulVec x, ← colGram, inv_mulVec_cancel _ (isBasis_iff_det_colGram.1 h).isUnit]

theorem icoords_mulVec (z : Fin n → ℤ) : icoords B (B *ᵥ ratV z) = z := by
  ext; simp [icoords, h.coords_mulVec]

theorem mulVec_icoords (hv : toSpace v ∈ latticeOf B) : B *ᵥ ratV (icoords B v) = v := by
  obtain ⟨z, rfl⟩ := mem_latP.1 hv
  rw [h.icoords_mulVec]

theorem rk_latP : latticeRank (latticeOf B) = n := (Common.rk_latP B).trans (isBasis_iff_rank.1 h)

theorem latP_ne_bot (hn : 1 ≤ n) : latticeOf B ≠ ⊥ :=
  (isLat_latP B).one_le_rk_iff.1 (hn.trans h.rk_latP.ge)

theorem lam_pos {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ n) : 0 < successiveMinimum (latticeOf B) j :=
  Euclid.lam_pos (isLat_latP B) h1 (hj.trans h.rk_latP.ge)

theorem lam_le {j : ℕ} (hj : j ≤ n) {r : ℝ} (hr : 0 ≤ r) (le : ∀ i, ‖toSpace (B.col i)‖ ≤ r) :
    successiveMinimum (latticeOf B) j ≤ r := by
  rcases j.eq_zero_or_pos with rfl | h1
  exacts [(lam_zero _).trans_le hr,
    lam_le_of_linearIndependent h1 (hj.trans (Fintype.card_fin n).ge) (col_mem_latP B) h.linearIndependent le]

theorem exists_minima :
    ∃ v : Fin n → RatVector d, (∀ i, toSpace (v i) ∈ latticeOf B) ∧ LinearIndependent ℚ v ∧
    ∀ i, ‖toSpace (v i)‖ = successiveMinimum (latticeOf B) (i + 1) := by
  obtain ⟨v, mem, hv, e⟩ := Euclid.exists_minima (isLat_latP B) h.rk_latP.ge
  choose w hw using fun i => exists_pt_of_mem (mem i)
  obtain rfl : v = fun i => toSpace (w i) := funext hw
  exact ⟨w, mem, linearIndependent_pt.1 hv, e⟩

theorem exists_shortest (hn : 1 ≤ n) :
    ∃ v, toSpace v ∈ latticeOf B ∧ v ≠ 0 ∧ ‖toSpace v‖ = successiveMinimum (latticeOf B) 1 := by
  obtain ⟨x, hx, h0, e⟩ := Euclid.exists_shortest (isLat_latP B) (h.latP_ne_bot hn)
  obtain ⟨v, rfl⟩ := exists_pt_of_mem hx
  exact ⟨v, hx, toSpace_eq_zero.not.1 h0, e⟩

theorem le_lam_one_iff (hn : 1 ≤ n) {r : ℝ} :
    r ≤ successiveMinimum (latticeOf B) 1 ↔ ∀ z, z ≠ 0 → r ≤ ‖toSpace (B *ᵥ ratV z)‖ := by
  simp [Euclid.le_lam_one_iff (isLat_latP B) (h.latP_ne_bot hn), mem_latP_iff, h.mulVec_ratV_eq_zero]

theorem lt_lam_one_iff (hn : 1 ≤ n) {r : ℝ} :
    r < successiveMinimum (latticeOf B) 1 ↔ ∀ z, z ≠ 0 → r < ‖toSpace (B *ᵥ ratV z)‖ := by
  simp [Euclid.lt_lam_one_iff (isLat_latP B) (h.latP_ne_bot hn), mem_latP_iff, h.mulVec_ratV_eq_zero]

theorem lam_one_le_iff (hn : 1 ≤ n) {r : ℝ} :
    successiveMinimum (latticeOf B) 1 ≤ r ↔ ∃ z, z ≠ 0 ∧ ‖toSpace (B *ᵥ ratV z)‖ ≤ r := by
  simpa using (h.lt_lam_one_iff hn).not

theorem covol_sq : Euclid.covolume (latticeOf B) ^ 2 = ((colGram B).det : ℚ) := by
  rw [lat_eq_latOf, h.isGram.covol_top_sq]

theorem nd_le (hn : 1 ≤ n) {r : ℝ} (le : ∀ i, ‖toSpace (B.col i)‖ ≤ r) :
    Euclid.normalizedDet (latticeOf B) ≤ r :=
  (IsFull.nd_le_maxGramSchmidtNorm (u := fun j => toSpace (B.col j))
  ⟨h.linearIndependent, col_mem_latP B, h.rk_latP.symm⟩
    (isLat_latP B) hn).trans
    (Euclid.maxGramSchmidtNorm_le_of_norm_le ((norm_nonneg _).trans (le ⟨0, hn⟩)) le)

theorem transpose_mul_dualOf : Bᵀ * dualOf B = 1 := by
  rw [dualOf, ← Matrix.mul_assoc, ← colGram, mul_nonsing_inv _ (isBasis_iff_det_colGram.1 h).isUnit]

theorem colGram_dualOf : colGram (dualOf B) = (colGram B)⁻¹ := by
  rw [colGram, dualOf, transpose_mul, Matrix.mul_assoc, ← dualOf, h.transpose_mul_dualOf, Matrix.mul_one,
    transpose_nonsing_inv, colGram, transpose_mul, transpose_transpose]

theorem isBasis_dualOf : HasIndependentColumns (dualOf B) :=
  isBasis_iff_posDef.2 (h.colGram_dualOf ▸ h.posDef.inv)

theorem pt_col_dualOf (j : Fin n) :
    toSpace ((dualOf B).col j) = Euclid.dualFamily (fun j => toSpace (B.col j)) j := by
  refine .trans (congrArg _ ?_) ((RatLat.emb_vecL (M := RatVector d)).map_dualRows (V := Bᵀ) j)
  rw [RatLat.dualRows, gramQ_one, transpose_transpose, ← colGram, ← h.posDef.inv.isSymm.eq, ← transpose_mul]
  rfl

theorem lat_dualOf : latticeOf (dualOf B) = Euclid.dual (latticeOf B) := by
  rw [← (h.isBasis).dual.spannedLattice_eq, ← funext h.pt_col_dualOf,
    latticeOf, spannedLattice]

end HasIndependentColumns

/-- [GMSS99, Proposition 3] for `k = 2`: a shortest nonzero vector has a coordinate that is not a multiple of `k`. -/
theorem exists_not_dvd_of_shortest {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : Submodule ℤ (LpSpace p d)}
    (le : latticeWithNorm p B ≤ L)
    {k : ℕ} (hk : 1 < k) {z : Fin n → ℤ} (ne : B *ᵥ ratV z ≠ 0)
    (shortest : ‖toLpSpace p (B *ᵥ ratV z)‖ = successiveMinimum L 1) : ∃ i, ¬(k : ℤ) ∣ z i := by
  by_contra! all
  choose y hy using all
  have multiple : B *ᵥ ratV z = (k : ℚ) • (B *ᵥ ratV y) := by
    rw [← mulVec_smul]
    congr 1
    funext j
    simp [hy]
  have part_ne : toLpSpace p (B *ᵥ ratV y) ≠ 0 :=
    (map_ne_zero_iff _ (castPoint_injective Rat.cast_injective)).2 fun zero => ne (by rw [multiple, zero, smul_zero])
  have le_part : successiveMinimum L 1 ≤ ‖toLpSpace p (B *ᵥ ratV y)‖ :=
    lam_one_le (le (mem_latticeWithNorm.2 (mem_latP_iff_qlat.1 (mulVec_mem_latP B y)))) part_ne
  have norm_eq : ‖toLpSpace p (B *ᵥ ratV z)‖ = k * ‖toLpSpace p (B *ᵥ ratV y)‖ :=
    by simp [multiple, castPoint_smul, norm_smul]
  nlinarith [norm_pos_iff.2 part_ne, show (1 : ℝ) < k from mod_cast hk]

theorem exists_closest_pt (B : RatMatrix d n) (y : EuclideanSpace ℝ (Fin d)) :
    ∃ v, toSpace v ∈ latticeOf B ∧ ‖toSpace v - y‖ = Metric.infDist y (latticeOf B) := by
  obtain ⟨x, hx, e⟩ := exists_closest (isLat_latP B) y
  obtain ⟨v, rfl⟩ := exists_pt_of_mem hx
  exact ⟨v, hx, e⟩

/-! ## Full rank -/

namespace HasIndependentColumns

variable {B : RatMatrix n n} (h : HasIndependentColumns B)
include h

theorem det_ne_zero : B.det ≠ 0 := isBasis_iff_det.1 h

theorem span_latP_eq_top : span ℝ (latticeOf B : Set (EuclideanSpace ℝ (Fin n))) = ⊤ := by
  rw [span_latP]
  exact h.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by rw [(WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).finrank_eq, finrank_fintype_fun_eq_card])

theorem covol_eq : Euclid.covolume (latticeOf B) = |(B.det : ℝ)| := by
  rw [← sq_eq_sq₀ (isLat_latP B).covol_pos.le (abs_nonneg _), h.covol_sq, colGram, det_mul, det_transpose,
    sq_abs, sq, Rat.cast_mul]

theorem dualOf_eq : dualOf B = B⁻¹ᵀ := by
  rw [transpose_nonsing_inv, inv_eq_right_inv h.transpose_mul_dualOf]

theorem inv_transpose : HasIndependentColumns B⁻¹ᵀ :=
  h.dualOf_eq ▸ h.isBasis_dualOf

theorem lat_inv_transpose : latticeOf B⁻¹ᵀ = Euclid.dual (latticeOf B) :=
  h.dualOf_eq ▸ h.lat_dualOf

end HasIndependentColumns

end QL.Common

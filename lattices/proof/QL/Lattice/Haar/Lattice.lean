/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Haar.Lift
public import QLStatement.Base.Lattice.Haar
public import QLStatement.Base.Lattice.Sublattices
import QL.Lattice.Euclid.Integer.Columns
import QL.Lattice.Euclid.Flag.Blocks
import QL.LinAlg.Det.Entries

/-! # The lattice of a point of `SL_n(ℝ)/SL_n(ℤ)` -/

public section

namespace QL.Haar

open MeasureTheory Matrix Euclid QuotientGroup Submodule

variable {n : ℕ} {μ : Measure (LatticeSpace n)} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The columns of `B`. -/
@[expose] def vecs (B : SL n) (j : Fin n) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => B i j

theorem measurable_vecs : Measurable (vecs : SL n → _) :=
  .of_eval fun j => (WithLp.measurable_toLp 2 _).comp (.of_eval fun i => measurable_coe.eval_matrix (i := i) (j := j))

theorem linearIndependent_vecs (B : SL n) : LinearIndependent ℝ (vecs B) :=
  (indep_col_iff (B := B.1)).2 (B.2.trans_ne one_ne_zero)

theorem vecs_mul (g B : SL n) (j : Fin n) : vecs (g * B) j = toEuclideanLin g.1 (vecs B j) := by
  ext i
  simp [vecs, mul_apply, mulVec, dotProduct]

theorem lattice_mk (B : SL n) : lattice (mk B) = Submodule.span ℤ (Set.range (vecs B)) := by
  obtain ⟨⟨_, γ, rfl⟩, e⟩ := mk_out_eq_mul (integerSubgroup n) B
  rw [lattice, e]
  exact latM_mul_unit B.1 (γ.2.symm ▸ isUnit_one)

theorem lattice_smul (g : SL n) (x : LatticeSpace n) :
    lattice (g • x) = linearImage (toEuclideanLin g.1) (lattice x) := by
  rw [← MulAction.Quotient.mk_smul_out, lattice_mk]
  exact latM_mul g.1 x.out.1

theorem lattice_injective : Function.Injective (lattice : LatticeSpace n → _) := fun x y h => by
  obtain ⟨Z, e⟩ := (latM_le_iff (A := x.out.1) (A' := y.out.1)).1 h.ge
  have hd : Z.det = 1 := by
    have := congrArg det e
    rw [det_mul, x.out.2, y.out.2, one_mul, det_map_ringHom] at this
    simpa using this.symm
  exact Quotient.out_equiv_out.1 (leftRel_apply.2 ⟨⟨_, hd⟩, eq_inv_mul_iff_mul_eq.2 (Subtype.ext e.symm)⟩)

theorem isFullRankLattice_lattice (x : LatticeSpace n) : IsFullRankLattice (lattice x) :=
  isFullRankLattice_latM (B := x.out.1) (x.out.2.trans_ne one_ne_zero)

theorem isLat_lattice (x : LatticeSpace n) : IsDiscreteLattice (lattice x) := (isFullRankLattice_lattice x).isLattice

theorem rk_lattice (x : LatticeSpace n) : latticeRank (lattice x) = n := (isFullRankLattice_lattice x).rk_eq_fin

theorem covol_lattice (x : LatticeSpace n) : covolume (lattice x) = 1 :=
  (covol_latM (B := x.out.1) (by simp)).trans (by simp)

theorem linearSpan_lattice (x : LatticeSpace n) : linearSpan (lattice x) = ⊤ := (isFullRankLattice_lattice x).top

theorem linearImage_lattice_mk (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E) (B : SL n) :
    linearImage L (lattice (B : LatticeSpace n)) = spannedLattice fun j => L (vecs B j) := by
  rw [lattice_mk, linearImage, Submodule.map_span, ← Set.range_comp]
  rfl

theorem isBasis_vecs {L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E} (hL : L.ker = ⊥) (g : SL n) :
    IsBasis (fun j => L (vecs g j)) (linearImage L (lattice (g : LatticeSpace n))) :=
  ⟨(linearIndependent_vecs g).map' _ hL, (linearImage_lattice_mk L g).symm⟩

private theorem det_eq_one_or {x : LatticeSpace n} {a : Fin n → EuclideanSpace ℝ (Fin n)} (ha : IsBasis a (lattice x)) :
    ∃ d : ℤ, (of fun i j => a j i).det = d ∧ d * d = 1 := by
  have unit : |(of fun i j => a j i).det| = 1 :=
    (covol_latM (indep_col_iff.1 ha.indep)).symm.trans
    ((congrArg covolume ha.spannedLattice_eq).trans (covol_lattice x))
  rcases (abs_eq zero_le_one).1 unit with det | det
  · exact ⟨1, det.trans Int.cast_one.symm, rfl⟩
  · exact ⟨-1, det.trans (by simp), rfl⟩

/-- The first vector of a basis is the first column of a matrix of determinant `1`. -/
private theorem exists_mk (hn : 1 ≤ n) {x : LatticeSpace (n + 1)} {a : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))}
    (ha : IsBasis a (lattice x)) : ∃ g : SL (n + 1), mk g = x ∧ vecs g 0 = a 0 := by
  obtain ⟨d, det, unit⟩ := det_eq_one_or ha
  let D : Matrix _ _ ℤ := rowScale (Fin.last n) d
  have det_D : D.det = d := det_rowScale ..
  refine ⟨⟨of (fun i j => a j i) * realM D,
    by rw [det_mul, det, det_map_ringHom, det_D, eq_intCast]; exact_mod_cast unit⟩,
    lattice_injective ?_, ?_⟩
  · exact (lattice_mk _).trans ((latM_mul_unit _ (det_D ▸ .of_mul_eq_one d unit)).trans ha.spannedLattice_eq)
  · ext i
    simp [vecs, D, rowScale, Pi.mulSingle_eq_of_ne (Fin.ne_of_val_ne (by simp; omega) : (0 : Fin (n + 1)) ≠ Fin.last n)]

/-- The primitive vectors form one orbit of `SL_r(ℤ)`. -/
theorem isPrim_eq [FiniteDimensional ℝ E] (hn : 1 ≤ n) {L : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] E} (hL : L.ker = ⊥)
    (x : LatticeSpace (n + 1)) :
    {u | IsPrim (linearImage L (lattice x)) u} = L '' {u | ∃ g : SL (n + 1), mk g = x ∧ vecs g 0 = u} := by
  ext u
  constructor
  · intro prim
    have basis : IsBasis (fun j => L (vecs x.out j)) (linearImage L (lattice x)) := by
      simpa only [out_eq'] using isBasis_vecs hL x.out
    obtain ⟨k, b, hb, rfl⟩ := prim.exists_basis_first basis.isLat
    obtain rfl : k = n := Nat.succ_injective (hb.latticeRank_eq.symm.trans basis.latticeRank_eq)
    choose a mem image using fun j => mem_map.1 (hb.mem j)
    obtain rfl : L ∘ a = b := funext image
    have spans : linearImage L (spannedLattice a) = linearImage L (lattice x) :=
      (linearImage_spannedLattice L a).trans hb.spannedLattice_eq
    exact ⟨a 0, exists_mk hn ⟨.of_comp L hb.indep, map_injective_of_injective (f := L.restrictScalars ℤ)
      (LinearMap.ker_eq_bot (f := L) |>.1 hL) spans⟩, rfl⟩
  · rintro ⟨_, ⟨g, rfl, rfl⟩, rfl⟩
    exact (isBasis_vecs hL g).isPrim_first

/-! ## Invariance of the distribution -/

private def conj {A : Type} [CommRing A] {R : Matrix (Fin n) (Fin n) A} (h : R * R = 1)
    (B : SpecialLinearGroup (Fin n) A) : SpecialLinearGroup (Fin n) A :=
  ⟨R * B.1 * R, by rw [det_mul, det_mul, B.2, mul_one, ← det_mul, h, det_one]⟩

/-- The distribution of the lattice is invariant under the linear maps of determinant `±1`. -/
theorem IsHaarRandom.exists_linearImage (hμ : IsHaarRandom μ) {T : Matrix (Fin n) (Fin n) ℝ} (hT : |T.det| = 1) :
    ∃ τ : LatticeSpace n → LatticeSpace n, MeasurePreserving τ μ μ ∧
      ∀ x, lattice (τ x) = linearImage (toEuclideanLin T) (lattice x) := by
  obtain ⟨D, hD, hd⟩ : ∃ D : Matrix (Fin n) (Fin n) ℤ, D * D = 1 ∧ T.det * D.det = 1 := by
    rcases (abs_eq zero_le_one).1 hT with h | h
    · exact ⟨1, one_mul _, by simp [h]⟩
    · rcases n with _ | n
      · norm_num at h
      · refine ⟨diagonal (Fin.cons (-1) 1), ?_, by simp [h, Fin.prod_univ_succ]⟩
        rw [diagonal_mul_diagonal, ← diagonal_one]
        exact congrArg _ (funext fun i => by cases i using Fin.cases <;> simp)
  set R := D.map (Int.castRingHom ℝ) with hR
  have hRR : R * R = 1 := by rw [← Matrix.map_mul, hD, Matrix.map_one _ (map_zero _) (map_one _)]
  have hRd : R.det = D.det := ((Int.castRingHom ℝ).map_det D).symm
  let g : SL n := ⟨T * R, by rw [det_mul, hRd, hd]⟩
  have h := hμ.preserving_aut (σ := conj hRR)
    (Measurable.subtype_mk (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable.comp
      measurable_coe))
    (fun A B => Subtype.ext (show R * (A.1 * B.1) * R = R * A.1 * R * (R * B.1 * R) by
      simp only [mul_assoc]; rw [← mul_assoc R R, hRR, one_mul]))
    (fun A => Subtype.ext (show R * (R * A.1 * R) * R = A.1 by
      simp only [← mul_assoc]; rw [hRR, one_mul, mul_assoc, hRR, mul_one]))
    (by rintro _ ⟨γ, rfl⟩; exact ⟨conj hD γ, Subtype.ext (Matrix.map_mul.trans (congrArg (· * R) Matrix.map_mul))⟩)
  refine ⟨_, MeasurePreserving.comp ⟨measurable_const_smul g, hμ.invariant g⟩ h, fun x => ?_⟩
  rw [Function.comp_apply, lattice_smul, lattice_mk]
  change linearImage (toEuclideanLin (T * R)) (latM (R * x.out.1 * realM D)) = linearImage _ (latM x.out.1)
  rw [latM_mul_unit _ (isUnit_det_of_left_inverse hD), ← latM_mul, ← latM_mul, mul_assoc, ← mul_assoc R, hRR, one_mul]

/-- The distribution of the lattice is invariant under the passage to the dual. -/
theorem IsHaarRandom.exists_dual (hμ : IsHaarRandom μ) :
    ∃ τ : LatticeSpace n → LatticeSpace n, MeasurePreserving τ μ μ ∧ ∀ x, lattice (τ x) = dual (lattice x) := by
  refine ⟨_, hμ.preserving_aut (σ := fun B => B⁻¹.transpose)
    (Measurable.subtype_mk (continuous_id.matrix_transpose.measurable.comp (measurable_coe.comp measurable_inv)))
    (fun A B => Subtype.ext ?_) (fun A => Subtype.ext ?_) ?_, fun x => ?_⟩
  · rw [_root_.mul_inv_rev]
    exact transpose_mul _ _
  · change A.1.adjugateᵀ.adjugateᵀ = A.1
    rw [adjugate_transpose, transpose_transpose]
    exact congrArg Subtype.val (inv_inv A)
  · rintro _ ⟨γ, rfl⟩
    exact ⟨γ⁻¹.transpose, by rw [← map_inv]; rfl⟩
  · rw [lattice_mk]
    change latM x.out.1.adjugateᵀ = dual (latM x.out.1)
    simp [dual_latM, inv_def]

end QL.Haar

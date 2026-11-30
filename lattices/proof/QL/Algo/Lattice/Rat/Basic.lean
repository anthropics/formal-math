/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Sublattices
public import QLStatement.Base.Routines.Lattice
import QL.Algo.Lattice.LLL
public import QL.Lattice.Euclid.Sub.Quot
public import QL.LinAlg.Canonical.Relations
import QL.LinAlg.Form.Rational
import QL.LinAlg.Form.Schwarz
import QL.LinAlg.Euclid.Numbers
import QL.LinAlg.Span.Basic
import QL.Lattice.Reduce.Reduced

/-! # Rational lattices as data

A form `G` on `ℚ^ι`; families of vectors are the rows of matrices, lattices are subgroups of `ℤ^ι` or `ℚ^ι`. An
embedding (`Emb`) carries each operation to the one on lattices in a Euclidean space. -/

public section

namespace QL.RatLat

open LinearMap.BilinForm (dualFamily_bilin coords_bilin)
open Matrix Module Submodule Euclid InnerProductSpace

variable {ι κ M : Type} [Fintype ι] [AddCommGroup M] {k : ℕ}

omit [Fintype ι] in
@[simp] theorem toQ_rat (x : ι → ℚ) : toQ x = x := rfl

@[simp] theorem toQ_int (x : Fin k → ℤ) (i) : toQ x i = x i := rfl

/-- The coordinates, in the basis `V`, of the orthogonal projection of `t` onto the span of `V`. -/
@[expose] noncomputable def coordsQ [Fintype κ] [DecidableEq κ] (G : Matrix ι ι ℚ) (V : Matrix κ ι ℚ) (t : ι → ℚ) :
    κ → ℚ := (dualRows G V * G) *ᵥ t

section
variable (G : Matrix ι ι ℚ) (V : Matrix (Fin k) ι ℚ)

/-- The basis that the LLL algorithm returns. -/
@[expose] noncomputable def lllRows : Matrix (Fin k) ι ℚ := ratM (lllRat (gramQ G V)) * V

/-- The lattice vector that the nearest plane algorithm returns. -/
@[expose] noncomputable def planeRows (t : ι → ℚ) : ι → ℚ := ratV (nearestPlane (gramQ G V) (coordsQ G V t)) ᵥ* V

end

variable [QVecs M ι]

/-- `det(N)²` -/
@[expose] noncomputable def detSq [ZGen M] (G : Matrix ι ι ℚ) (N : Submodule ℤ M) : ℚ := (gramOf G N).det

variable {G : Matrix ι ι ℚ} {V : Matrix κ ι ℚ} {x y : ι → ℚ} {W N : Submodule ℤ M}

theorem gramQ_dualRows [Fintype κ] [DecidableEq κ] (h : (gramQ G V).PosDef) :
    gramQ G (dualRows G V) = (gramQ G V)⁻¹ := by
  rw [dualRows, gramQ_mul, gramQ_eq (gramQ G V), nonsing_inv_mul _ h.isUnit_det, Matrix.one_mul, h.inv.isSymm.eq]

theorem coordsQ_eq [Fintype κ] [DecidableEq κ] (t) : coordsQ G V t = G.bilin.coords V.row t := (coords_bilin ..).symm

/-- `onto G V` is the matrix of the projection onto the span of the rows. -/
theorem onto_mulVec [Fintype κ] [DecidableEq κ] (hG : G.PosDef) (hV : LinearIndependent ℚ V.row) (x) :
    onto G V *ᵥ x = G.bilin.proj (span ℚ (Set.range V.row)) x := by
  rw [← hG.isInner.isAnisotropic.sum_coords hV, ← coordsQ_eq, onto, ← mulVec_mulVec, mulVec_transpose, vecMul_eq_sum]
  rfl

omit [Fintype ι] in
theorem linearIndependent_toQ {v : κ → M} : LinearIndependent ℚ (fun i => toQ (v i)) ↔ LinearIndependent ℤ v :=
  (LinearIndependent.iff_fractionRing ℤ ℚ).symm.trans (LinearMap.linearIndependent_iff_of_injOn _ toQ_injective.injOn)

section
variable [ZGen M]

variable [LawfulZGen M]

omit [Fintype ι] in
theorem linearIndependent_rows (hN : N.FG) : LinearIndependent ℚ (rows N).row :=
  linearIndependent_toQ.2 (isBasis_zgen hN).indep

theorem posDef_gramOf (hG : G.PosDef) (hN : N.FG) : (gramOf G N).PosDef := posDef_gramQ hG (linearIndependent_rows hN)

end

/-! ## Embeddings -/

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `e` embeds `(ℚ^ι, G)` into a Euclidean space, and `f` is its restriction to `M`. -/
structure Emb (G : Matrix ι ι ℚ) (e : (ι → ℚ) →ₗ[ℤ] F) (f : M →ₗ[ℤ] F) : Prop where
  posDef : G.PosDef
  inner : ∀ x y, ⟪e x, e y⟫_ℝ = G.bilin x y
  eq : ∀ x, f x = e (toQ x)

variable {e : (ι → ℚ) →ₗ[ℤ] F} {f : M →ₗ[ℤ] F}

omit [Fintype ι] in
theorem map_qsmul (e : (ι → ℚ) →ₗ[ℤ] F) (c : ℚ) (x) : e (c • x) = (c : ℝ) • e x := map_ratCast_smul e ℚ ℝ c x

/-- The real span of a rational subspace. -/
@[expose] noncomputable def rspan (e : (ι → ℚ) →ₗ[ℤ] F) (S : Submodule ℚ (ι → ℚ)) : Submodule ℝ F := span ℝ (e '' S)

omit [Fintype ι] in
theorem rspan_span (s : Set (ι → ℚ)) : rspan e (span ℚ s) = span ℝ (e '' s) :=
  span_eq_span (image_span_subset_span (σ₁₂ := Rat.castHom ℝ) ⟨⟨e, map_add e⟩, map_qsmul e⟩ s)
    ((Set.image_mono subset_span).trans subset_span)

omit [Fintype ι] in
theorem map_vecMul [Fintype κ] (e : (ι → ℚ) →ₗ[ℤ] F) (c : κ → ℚ) (V : Matrix κ ι ℚ) :
    e (c ᵥ* V) = ∑ i, (c i : ℝ) • e (V i) := by
  simp only [vecMul_eq_sum, map_sum, map_qsmul]

omit [InnerProductSpace ℝ F] [QVecs M ι] in
theorem map_inf {X : Submodule ℤ F} (H : ∀ x, x ∈ W ↔ f x ∈ X) : (N ⊓ W).map f = N.map f ⊓ X := by
  rw [show W = X.comap f from Submodule.ext H, map_inf_eq_map_inf_comap]

theorem _root_.QL.pt_apply (b : ι → F) (x : ι → ℚ) : rationalPoint b x = ∑ i, (x i : ℝ) • b i := rfl

section
variable {b : ι → F} (h : IsGram G b)
include h

theorem _root_.QL.IsGram.inner_pt (x y : ι → ℚ) : ⟪rationalPoint b x, rationalPoint b y⟫_ℝ = (G.bilin x y : ℚ) := by
  refine (sesq_gramOn (innerₗ F) b _ _).symm.trans ?_
  rw [gramOn_innerₗ, h.gram_eq]
  exact Matrix.bilin_map (Rat.castHom ℝ) G x y

theorem _root_.QL.IsGram.posDef : G.PosDef :=
  Matrix.posDef_map_ratCast_iff.1 (h.gram_eq ▸ posDef_gram_of_linearIndependent h.linearIndependent)

end

theorem _root_.QL.IsGram.gsSq_eq {G : Matrix (Fin k) (Fin k) ℚ} {b : Fin k → F} (h : IsGram G b) (i) :
    ((gsSq G i : ℚ) : ℝ) = ‖gramSchmidt ℝ b i‖ ^ 2 := by
  rw [← gsSq_gram, h.gram_eq]
  exact (gsSq_map (Rat.castHom ℝ) ..).symm

theorem _root_.QL.IsGram.covol_sq_span [FiniteDimensional ℝ F] {G : Matrix (Fin k) (Fin k) ℚ} {b : Fin k → F}
    (h : IsGram G b) : covolume (span ℤ (Set.range b)) ^ 2 = (G.det : ℚ) := by
  rw [Euclid.covol_sq_span h.linearIndependent, h.gram_eq]
  exact ((Rat.castHom ℝ).map_det _).symm

open scoped MatrixOrder in
theorem _root_.QL.isGram_vecsOf [DecidableEq ι] (h : G.PosDef) : IsGram G (vecsOf G) := by
  have hG : (G.map (↑) : Matrix ι ι ℝ).PosDef := Matrix.posDef_map_ratCast_iff.2 h
  set R := CFC.sqrt (G.map (↑) : Matrix ι ι ℝ) with hR
  have symm : Rᵀ = R := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have gram_eq : gram ℝ (vecsOf G) = Rᵀ * R := by
    ext i j
    simp [gram_apply, vecsOf, PiLp.inner_apply, mul_apply, mul_comm, hR]
  rw [symm, CFC.sqrt_mul_sqrt_self _ hG.posSemidef.nonneg] at gram_eq
  exact ⟨gram_eq, linearIndependent_of_posDef_gram (gram_eq ▸ hG)⟩

/-- Every positive definite form has an embedding. -/
theorem exists_emb (M : Type) [AddCommGroup M] [QVecs M ι] (hG : G.PosDef) :
    ∃ (e : (ι → ℚ) →ₗ[ℤ] EuclideanSpace ℝ ι) (f : M →ₗ[ℤ] EuclideanSpace ℝ ι), Emb G e f := by
  classical
  let e := (rationalPoint (vecsOf G)).toIntLinearMap
  exact ⟨e, e ∘ₗ toQ, hG, (isGram_vecsOf hG).inner_pt, fun _ => rfl⟩

/-- Reducedness of a basis is read off its Gram matrix. -/
theorem isRed_iff_gram {b : Fin k → F} (hb : LinearIndependent ℝ b) : IsSiegelReduced b ↔
    IsSizeReduced (gram ℝ b) ∧ ∀ i j : Fin k, (j : ℕ) = i + 1 → gsSq (gram ℝ b) i ≤ 2 * gsSq (gram ℝ b) j := by
  simp only [gsSq_gram, ← sizeReduced_iff_gram hb]
  exact ⟨fun h => ⟨h.size, h.siegel⟩, fun h => ⟨h.1, h.2⟩⟩

namespace Emb

variable (h : Emb G e f)
include h

theorem rat : Emb G e e := ⟨h.posDef, h.inner, fun _ => rfl⟩

/-- An additive map of `ℚ^ι` is semilinear for `ℚ → ℝ`. -/
theorem isEmb : IsFormEmbedding G.bilin (innerₗ F)
    ({ e with map_smul' := map_qsmul e } : (ι → ℚ) →ₛₗ[Rat.castHom ℝ] F) :=
  ⟨(injective_iff_map_eq_zero e).2 fun x hx => h.posDef.isInner.eq_zero (Rat.cast_eq_zero.1
    ((h.inner x x).symm.trans (by simp [hx]))), h.inner⟩

theorem map_gramSchmidt (v : Fin k → ι → ℚ) (i) : e (G.bilin.gramSchmidt v i) = gramSchmidt ℝ (fun j => e (v j)) i :=
  (IsFormMap.map_gramSchmidt h.isEmb.form_eq v i).trans (gramSchmidt_innerₗ ..)

theorem norm_sq (x) : ‖e x‖ ^ 2 = (quad G x : ℚ) := by rw [← real_inner_self_eq_norm_sq, h.inner, bilin_self]

theorem norm_eq (x) : ‖e x‖ = √(quad G x : ℚ) := by rw [← h.norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem norm_le_iff : ‖e x‖ ≤ ‖e y‖ ↔ quad G x ≤ quad G y := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), h.norm_sq, h.norm_sq, Rat.cast_le]

theorem injective : Function.Injective f := fun _ _ same => toQ_injective
    (h.isEmb.inj ((h.eq _).symm.trans (same.trans (h.eq _))))

theorem mem_map {x} : f x ∈ N.map f ↔ x ∈ N := ⟨fun ⟨_, hy, e⟩ => h.injective e ▸ hy, mem_map_of_mem⟩

theorem rk_map (N : Submodule ℤ M) : latticeRank (N.map f) = finrank ℤ N :=
  (N.equivMapOfInjective _ h.injective).finrank_eq.symm

theorem map_proj [FiniteDimensional ℝ F] (S : Submodule ℚ (ι → ℚ)) (x) :
    e (G.bilin.proj S x) = (rspan e S).starProjection (e x) := by
  simpa only [span_eq, proj_innerₗ] using!
    (IsFormMap.map_proj_span h.isEmb.form_eq h.posDef.isInner.isAnisotropic isAnisotropic_innerₗ S x).symm

/-! ### Families -/

theorem gram_rows (V : Matrix κ ι ℚ) : gram ℝ (fun i => e (V i)) = (gramQ G V).map (↑) :=
  Matrix.ext fun _ _ => by rw [gram_apply, h.inner, map_apply, gramQ_apply]

variable [Fintype κ]

theorem linearIndependent_iff : LinearIndependent ℝ (fun i => e (V i)) ↔ LinearIndependent ℚ V.row := by
  refine ⟨fun H => vecMul_injective_iff.1 fun c c' E => funext fun i => Rat.cast_injective (α := ℝ) ?_, fun H =>
    linearIndependent_of_posDef_gram (h.gram_rows V ▸ Matrix.posDef_map_ratCast_iff.2 (posDef_gramQ h.posDef H))⟩
  exact Fintype.linearIndependent_iffₛ.1 H _ _ (by simpa only [map_vecMul] using congrArg e E) i

theorem map_onto (hV : LinearIndependent ℚ V.row) [DecidableEq κ] [FiniteDimensional ℝ F] (x) :
    e (onto G V *ᵥ x) = (span ℝ (Set.range fun i => e (V i))).starProjection (e x) := by
  rw [onto_mulVec h.posDef hV, h.map_proj, rspan_span, ← Set.range_comp]
  rfl

end Emb

namespace Emb

variable {V : Matrix (Fin k) ι ℚ} (h : Emb G e f) (hV : LinearIndependent ℚ V.row)
include h hV

omit hV in
theorem map_dualRows (j) : e (dualRows G V j) = dualFamily (fun i => e (V i)) j :=
  (congrArg e (congrFun (dualFamily_bilin G V.row) j)).symm.trans (IsFormMap.map_dualFamily h.isEmb.form_eq j)

theorem isGram : IsGram (gramQ G V) fun i => e (V i) := ⟨h.gram_rows V, h.linearIndependent_iff.2 hV⟩

theorem gsSq_eq (i) : (gsSq (gramQ G V) i : ℚ) = ‖gramSchmidt ℝ (fun i => e (V i)) i‖ ^ 2 := (h.isGram hV).gsSq_eq i

theorem span_dualRows :
    span ℤ (Set.range fun j => e (dualRows G V j)) = dual (span ℤ (Set.range fun i => e (V i))) := by
  simpa only [h.map_dualRows] using! (isBasis_spannedLattice (h.linearIndependent_iff.2 hV)).dual.spannedLattice_eq

variable [FiniteDimensional ℝ F]

theorem covol_sq_span : covolume (span ℤ (Set.range fun i => e (V i))) ^ 2 = ((gramQ G V).det : ℚ) :=
  (h.isGram hV).covol_sq_span

/-! ### Lattices -/

omit hV
variable [ZGen M] [LawfulZGen M] (hN : N.FG)
include hN

omit [FiniteDimensional ℝ F] in
theorem span_rows : span ℤ (Set.range fun i => e (rows N i)) = N.map f := by
  conv_rhs => rw [← (isBasis_zgen hN).spannedLattice_eq, map_span_range]
  simp only [h.eq]; rfl

omit [FiniteDimensional ℝ F] in
theorem sp_map : linearSpan (N.map f) = span ℝ (Set.range fun i => e (rows N i)) := by
  rw [← h.span_rows hN, linearSpan, span_span_of_tower]

theorem isLat : IsDiscreteLattice (N.map f) :=
  h.span_rows hN ▸ isLat_span (h.linearIndependent_iff.2 (linearIndependent_rows hN))

theorem covol_sq : covolume (N.map f) ^ 2 = (detSq G N : ℚ) :=
  h.span_rows hN ▸ h.covol_sq_span (linearIndependent_rows hN)

omit [FiniteDimensional ℝ F] in
theorem map_dualQ : (dualQ G N).map e = dual (N.map f) := by
  rw [← h.span_rows hN, ← h.span_dualRows (linearIndependent_rows hN), dualQ, map_span_range]; rfl

variable [DecidableEq ι]

theorem map_projMat (x) : e (projMat G N *ᵥ x) = projAlong (N.map f) (e x) := by
  change _ = (linearSpan (N.map f))ᗮ.starProjection (e x)
  rw [projMat, sub_mulVec, one_mulVec, map_sub, h.map_onto (linearIndependent_rows hN), h.sp_map hN,
    starProjection_orthogonal_val]

theorem map_projQ (x) : e (projQ G N x) = projAlong (N.map f) (f x) := h.eq x ▸ h.map_projMat hN _

end Emb

end QL.RatLat

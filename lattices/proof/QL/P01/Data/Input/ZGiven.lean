/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Three.Pseudo
public import QL.P01.Data.Input.Pseudo
import QL.P01.Data.Input.Checks
import QL.Data.Algebra.RealSubfield
import QL.Algo.Lattice.Given.Basic
public import QLStatement.P01.Lemmas.Three.Dictionary
import QL.P01.Lemmas.LatticeOver
import QL.LinAlg.Matrix.Inverse
public import QL.LinAlg.Field.Pinv

/-! # A lattice over `𝓞_N` that is given by a `ℤ`-basis, `tr ∘ h'` and `θ_1` (Lemma C.3 (b)) -/

public section

namespace QL

open Module Matrix

/-- Lemma C.3 (b), second sentence: `h'(x, y) = ∑_j tr h'(θ_j x, y) θ_j / tr(θ_j²)` in `E_ℝ`, that is, at every
place. -/
theorem Metric.bil_eq_sum_inner {k : ℕ} {ι : Type} [Fintype ι] (h : Metric (EN k) ι) (x y : ι → EN k)
    (v : Place (EN k)) : h.bilinearAt v x y =
      ∑ j : Fin (2 ^ k), h.inner (theta k j • x) y * v (theta k j) / (tr (theta k j ^ 2) : ℚ) := by
  rw [← sum_coordR (h.bilinearAt · x y) v]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coordR, pow_two, tr_theta_mul, inner_real, bilinearAt_smul_left, mul_comm (h.bilinearAt _ x y), ite_true,
    Rat.cast_natCast]
  ring

namespace ZGiven

variable {r : ℕ} (q : ZGiven r) (k : ℕ)

/-- The coordinates over `E` in the basis `(y_a)` that is taken from the `ℤ`-basis. -/
noncomputable abbrev toE : (Fin r → ℚ) → Fin (r / 2 ^ k) → EN k := (q.coordMat k).toE

@[inherit_doc CoordMat.fromE]
noncomputable abbrev fromE : (Fin (r / 2 ^ k) → EN k) →ₗ[ℚ] Fin r → ℚ := (q.coordMat k).fromE

@[inherit_doc CoordMat.mod]
noncomputable abbrev mod : Submodule (ON k) (Fin (r / 2 ^ k) → EN k) := (q.coordMat k).mod

/-- The Gram matrix of `h'` on the basis `(y_a)`. -/
noncomputable abbrev gram : Matrix (Fin (r / 2 ^ k)) (Fin (r / 2 ^ k)) (EN k) := (q.coordMat k).gram q.G

/-- The lattice `M = (M', h')` is given by the `ℤ`-basis `b`, its Gram matrix `q.G` with respect to `tr ∘ h'` and the
matrix `q.T` of multiplication by `θ_1`. -/
structure Gives {k : ℕ} {ι : Type} [Fintype ι] (M : HermitianLattice (EN k) ι) (b : Fin r → ι → EN k) : Prop where
  indep : LinearIndependent ℤ b
  span : Submodule.span ℤ (Set.range b) = M.carrierModule.restrictScalars ℤ
  gram : ∀ i j, M.metric.inner (b i) (b j) = q.G i j
  mul : ∀ j, theta k 1 • b j = ∑ i, q.T i j • b i

theorem toE_ratV (z : Fin r → ℤ) : q.toE k (ratV z) = ∑ j, z j • q.toE k (Pi.single j 1) :=
  funext fun a => coord_injective (funext fun l => by
    simp [CoordMat.toE, ← Int.cast_smul_eq_zsmul ℚ, -zsmul_eq_mul, coord_sum_smul, mulVec, dotProduct, mul_comm,
      Pi.single_apply])

/-- The ideals `𝔟_a` of the pseudo-basis. -/
@[expose] noncomputable def ideal (a : Fin (r / 2 ^ k)) : FractionalIdealOf (EN k) := pbIdeal ⊥ (q.mod k) a

/-- The vectors `f_a` of the pseudo-basis, by their rational coordinates in the given `ℤ`-basis. -/
@[expose] noncomputable def vec (a : Fin (r / 2 ^ k)) : Fin r → ℚ := q.fromE k (pbVec ⊥ (q.mod k) a)

/-- The matrices come from a lattice over `𝓞_N`. -/
@[expose] def Valid : Prop := ∃ (ι : Type) (_ : Fintype ι) (M : HermitianLattice (EN k) ι) (b : _), q.Gives M b

variable {q k}

private theorem flat_toE (w) : flat (q.toE k w) = pinv (q.coordMat k) *ᵥ w := by
  ext; simp [flat, CoordMat.toE]

section Gives
variable {ι : Type} [Fintype ι] {M : HermitianLattice (EN k) ι} {b : Fin r → ι → EN k} (g : q.Gives M b)
include g

local notation "pt" => Fintype.linearCombination ℚ b

/-- The columns are the vectors `y_a`. -/
local notation "Y" => Matrix.transpose (of (b ∘ q.keptIdx k))

theorem Gives.valid : q.Valid k := ⟨ι, _, M, b, g⟩

private theorem Gives.injective : Function.Injective pt :=
  ((LinearIndependent.iff_fractionRing ℤ ℚ).1 g.indep).fintypeLinearCombination_injective

private theorem Gives.mem_iff {w} : pt w ∈ M.carrierModule ↔ w ∈ LinearMap.range ratV := by
  have e (z) : pt (ratV z) = ∑ i, z i • b i := by
    simp [Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
  rw [← Submodule.restrictScalars_mem ℤ, ← g.span, Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr fun z => by rw [← e, g.injective.eq_iff]

private theorem Gives.pt_pow (n : ℕ) (w) : pt (q.T ^ n *ᵥ w) = theta k 1 ^ n • pt w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_smul, ← ih]
    generalize q.T ^ n *ᵥ w = x
    simp only [Fintype.linearCombination_apply, Finset.smul_sum, smul_comm (theta k 1), g.mul, mulVec, dotProduct,
      Finset.sum_smul, smul_smul, mul_comm]
    exact Finset.sum_comm

/-- Proof of C.3 (b): `E = ℚ[θ_1]` acts through the given matrix. -/
private theorem Gives.pt_aeval (p : Polynomial ℚ) (w) :
    pt (Polynomial.aeval q.T p *ᵥ w) = Polynomial.aeval (theta k 1) p • pt w := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, sum_mulVec, map_sum, Finset.sum_smul]
  simp only [smul_mulVec, map_smul, g.pt_pow, smul_assoc]

/-- Proof of C.3 (b): the minimal polynomial of the given matrix has degree `N`. -/
theorem Gives.natDegree_minpoly (hr : 0 < r) : (minpoly ℚ q.T).natDegree = 2 ^ k := by
  have roots (p : Polynomial ℚ) : Polynomial.aeval q.T p = 0 ↔ Polynomial.aeval (theta k 1) p = 0 := by
    refine ⟨fun zero => ?_, fun zero => ext_iff_mulVec.2 fun w => g.injective (by simp [g.pt_aeval, zero])⟩
    have value := g.pt_aeval p (Pi.single ⟨0, hr⟩ 1)
    rw [zero, zero_mulVec, map_zero, Fintype.linearCombination_apply_single, one_smul] at value
    exact (smul_eq_zero.1 value.symm).resolve_right (g.indep.ne_zero _)
  have associated : Associated (minpoly ℚ q.T) (minpoly ℚ (theta k 1)) := associated_of_dvd_dvd
    (minpoly.dvd _ _ ((roots _).2 (minpoly.aeval ..))) (minpoly.dvd _ _ ((roots _).1 (minpoly.aeval ..)))
  rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated associated), minpoly_theta_one,
    natDegree_cN]

private theorem Gives.pt_thetaMat (j : ℕ) (w) : pt (q.thetaMat j *ᵥ w) = theta k j • pt w := by
  unfold thetaMat theta
  split_ifs
  · simp
  · rw [cheb_eq_aeval, ← Polynomial.aeval_map_algebraMap ℚ, g.pt_aeval, Polynomial.aeval_map_algebraMap]

private theorem Gives.pt_col (j : ℕ) (i) : pt ((q.thetaMat j).col i) = theta k j • b i := by
  rw [← mulVec_single_one, g.pt_thetaMat, Fintype.linearCombination_apply_single, one_smul]

/-- Hence `N` is the least number `j` such that the matrix of `θ_j`, a monic polynomial of degree `j` in the given
matrix, is zero. -/
private theorem Gives.isLeast_degree (hr : 0 < r) : IsLeast {j | q.thetaMat j = 0} (2 ^ k) := by
  have last : theta k (2 ^ k) = 0 := (theta_of_ne _ k.two_pow_pos.ne').trans (cheb_pow k)
  refine ⟨ext_iff_mulVec.2 fun w => g.injective (by simp [g.pt_thetaMat, last]), fun j zero => ?_⟩
  have : NeZero r := ⟨hr.ne'⟩
  rw [Set.mem_ofPred, thetaMat] at zero
  split_ifs at zero with first
  · exact absurd zero one_ne_zero
  rw [← Polynomial.aeval_map_algebraMap ℚ, Polynomial.Chebyshev.map_C] at zero
  rw [← g.natDegree_minpoly hr, ← natDegree_chebyshevC (R := ℚ) j]
  exact Polynomial.natDegree_le_natDegree (minpoly.min _ _ (monic_chebyshevC first) zero)

private theorem Gives.pt_fromE (x) : pt (q.fromE k x) = Y *ᵥ x := by
  have e : q.fromE k x = ∑ a, ∑ j, coord (x a) j • (q.thetaMat j).col (q.keptIdx k a) := by
    ext i
    simp [CoordMat.fromE, mulVec, dotProduct, Fintype.sum_prod_type, coordMat, flat, mul_comm]
  rw [e, map_sum, mulVec_transpose, vecMul_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [← ofCoord_coord (x a), ofCoord, Finset.sum_smul]
  simp only [map_sum, map_smul, g.pt_col, smul_assoc]
  rfl

open Pointwise in
/-- The vectors that are kept are those that do not lie in the span over `E` of the preceding ones. -/
private theorem Gives.kept_eq : q.kept k = indepRows (EN k) b := Finset.ext fun i => by
  classical
  rw [mem_indepRows_fin, kept, Finset.mem_filter_univ, ← Submodule.apply_mem_span_image_iff_mem_span g.injective,
    Fintype.linearCombination_apply_single, one_smul, ← Submodule.restrictScalars_mem ℚ (Submodule.span (EN k) _),
    ← Submodule.span_smul_of_span_eq_top (thetaBasis k).span_eq, ← Set.range_comp]
  refine not_congr (SetLike.ext_iff.1 (le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)) _)
  · rintro _ ⟨⟨j, l⟩, rfl⟩
    by_cases lt : l < i
    · exact Submodule.subset_span ⟨_, ⟨j, rfl⟩, _, ⟨l, lt, rfl⟩, by simp [lt, g.pt_col]⟩
    · simp [lt]
  · rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨l, lt, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨(j, l), by simp [show l < i from lt, g.pt_col]⟩

/-- The vectors `y_a` are a basis of `M'_E`. -/
private theorem Gives.basis : LinearIndependent (EN k) (b ∘ q.keptIdx k) ∧
    Submodule.span (EN k) (Set.range (b ∘ q.keptIdx k)) = Submodule.span (EN k) (Set.range b) := by
  have card : (q.kept k).card = r / 2 ^ k := by
    have rank := zrk_eq M.finitelyGenerated
    rw [zrk, ← g.span, finrank_span_eq_card g.indep, Fintype.card_fin, finrank_EN] at rank
    rw [g.kept_eq, card_indepRows, ← Submodule.span_span_of_tower ℤ, g.span, rank, Nat.mul_div_cancel _ k.two_pow_pos]
    rfl
  have order : q.keptIdx k = (q.kept k).orderEmbOfFin card := funext fun a => by
    rw [keptIdx, Finset.orderEmbOfFin_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [card])]
    rfl
  have range : Set.range (q.keptIdx k) = indepRows (EN k) b := by rw [order, Finset.range_orderEmbOfFin, g.kept_eq]
  refine ⟨(linearIndepOn_indepRows b).comp (fun a => ⟨_, range.le ⟨a, rfl⟩⟩) fun a c e => ?_,
    by rw [Set.range_comp, range, span_indepRows]⟩
  exact ((q.kept k).orderEmbOfFin card).injective (order ▸ congrArg Subtype.val e)

private theorem Gives.injective_Y : Function.Injective (Y).mulVec := mulVec_injective_iff.2 g.basis.1

private theorem Gives.fromE_bijective : Function.Bijective (q.fromE k) := by
  refine ⟨fun x y e => g.injective_Y (by rw [← g.pt_fromE, e, g.pt_fromE]), fun w => ?_⟩
  have mem : pt w ∈ Submodule.span (EN k) (Set.range (b ∘ q.keptIdx k)) :=
    g.basis.2.ge (Submodule.span_le_restrictScalars ℚ _ _ ((Fintype.range_linearCombination ℚ b).le ⟨w, rfl⟩))
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 mem
  exact ⟨x, g.injective (by rw [g.pt_fromE, mulVec_transpose, vecMul_eq_sum, ← hx]; rfl)⟩

private theorem Gives.fromE_toE (w) : q.fromE k (q.toE k w) = w := by
  have : Function.Surjective (q.coordMat k).mulVec := .of_comp g.fromE_bijective.2
  change _ *ᵥ _ = _
  rw [flat_toE, mulVec_mulVec, mul_pinv_eq_one this, one_mulVec]

private theorem Gives.mapMat_mod : imageUnder Y (q.mod k) = M.carrierModule := by
  have e (i) : Y *ᵥ q.toE k (Pi.single i 1) = b i := by simp [← g.pt_fromE, g.fromE_toE]
  rw [imageUnder, mod, CoordMat.mod, Submodule.map_span, ← Set.range_comp]
  refine (congrArg (Submodule.span _ <| Set.range ·) (funext e)).trans ?_
  rw [← Submodule.span_span_of_tower ℤ, g.span]
  exact Submodule.span_eq _

/-- The Gram matrix of `h'` on the basis `(y_a)`, by the second sentence of Lemma C.3 (b). -/
private theorem Gives.over : (M.metric.pullBack Y g.injective_Y).Over (q.gram k) := fun v => Matrix.ext fun a c => by
  have inner (j : ℕ) (l i) : M.metric.inner (theta k j • b l) (b i) = (((q.thetaMat j)ᵀ * q.G) l i : ℚ) := by
    rw [← g.pt_col, ← M.metric.inner_emb, Fintype.linearCombination_apply, map_sum, sum_inner, mul_apply, Rat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [M.metric.inner_emb, Rat.cast_mul, ← g.gram]
    simp [← Rat.cast_smul_eq_qsmul (EN k), Metric.inner_real, Metric.bilinearAt_smul_left, mean_mul_left]
  rw [← Metric.bil_single, Metric.bilinearAt_pullBack, mulVec_single_one, mulVec_single_one, Metric.bil_eq_sum_inner,
    map_apply, ZGiven.gram, CoordMat.gram, of_apply, ofCoord, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Y).col a = b _ from rfl, show (Y).col c = b _ from rfl, inner, pow_two, tr_theta_mul, map_rat_smul]
  simp [coordMat, thetaMat, mul_apply, one_apply, Rat.smul_def, mul_div_right_comm]

end Gives

variable (h : q.Valid k)

section
include h

theorem Valid.isLeast_degree (hr : 0 < r) : IsLeast {j | q.thetaMat j = 0} (2 ^ k) :=
  have ⟨_, _, _, _, g⟩ := h; g.isLeast_degree hr

theorem Valid.fromE_bijective : Function.Bijective (q.fromE k) := have ⟨_, _, _, _, g⟩ := h; g.fromE_bijective

theorem Valid.fromE_toE (w) : q.fromE k (q.toE k w) = w := have ⟨_, _, _, _, g⟩ := h; g.fromE_toE w

theorem Valid.coordMat_injective : Function.Injective (q.coordMat k).mulVec := fun c d e => by
  rw [← flat_ofCoord c, ← flat_ofCoord d] at e ⊢
  exact congrArg flat (h.fromE_bijective.1 e)

theorem Valid.le_mul : r ≤ r / 2 ^ k * 2 ^ k := by
  simpa using LinearMap.finrank_le_finrank_of_surjective (f := (q.coordMat k).mulVecLin) (.of_comp h.fromE_bijective.2)

theorem Valid.mem_mod {x} : x ∈ q.mod k ↔ q.fromE k x ∈ LinearMap.range ratV := by
  obtain ⟨_, _, _, _, g⟩ := h
  rw [← g.mem_iff, g.pt_fromE, ← g.mapMat_mod]
  exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨_, hy, e⟩ => g.injective_Y e ▸ hy⟩

theorem Valid.totPos_gram : TotPos (q.gram k) := fun v => have ⟨_, _, _, _, g⟩ := h; g.over v ▸ Metric.posDef _ v

theorem Valid.span_mod : Submodule.span (EN k) (q.mod k : Set (Fin (r / 2 ^ k) → EN k)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  refine (h.fromE_bijective.1 (a₁ := ∑ i, q.fromE k x i • q.toE k (Pi.single i 1)) (a₂ := x) (by
    simp only [map_sum, map_smul, h.fromE_toE]; ext; simp [Pi.single_apply])).subst (motive := (· ∈ _)) ?_
  exact sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (Submodule.subset_span ⟨i, rfl⟩))

end

/-- The lattice over `𝓞_N` in the basis `(y_a)`. -/
@[expose] noncomputable def Valid.lat : HermitianLattice (EN k) (Fin (r / 2 ^ k)) :=
  ⟨q.mod k, Submodule.fg_span (Set.finite_range _), .ofE _ h.totPos_gram⟩

instance : h.lat.Full := ⟨h.span_mod⟩

theorem Valid.over : h.lat.metric.Over (q.gram k) := Metric.over_ofE _ h.totPos_gram

/-- The encoding (Definition C.2) of the lattice: the ideals `𝔟_a` and the Gram matrix of the `f_a`. -/
@[expose] noncomputable def Valid.data : LatData (EN k) (Fin (r / 2 ^ k)) := h.lat.data h.over

/-- The value of the text of Lemma C.3 (b). -/
@[expose] noncomputable def Valid.encoded {δ : ℕ} (rank : r / 2 ^ k = δ) : ZEncoded r δ k :=
  rank ▸ (h.data, q.coordMat k, pbMat (q.mod k))

section Gives
variable {ι : Type} [Fintype ι] {M : HermitianLattice (EN k) ι} {b : Fin r → ι → EN k} (g : q.Gives M b)
include g

private theorem Gives.vec_eq :
    (fun a => ∑ i, q.vec k a i • b i) = fun a => (of (b ∘ q.keptIdx k))ᵀ *ᵥ (pbMat (q.mod k)).col a :=
  funext fun _ => g.pt_fromE _

/-- Lemma C.3 (b), first sentence: the ideals `q.ideal k` and the vectors with the coordinates `q.vec k` in the given
`ℤ`-basis are a pseudo-basis of `M'`. -/
theorem Gives.isPseudoBasis : IsPseudoBasis M.carrierModule (q.ideal k) fun a => ∑ i, q.vec k a i • b i := by
  rw [g.vec_eq, ← g.mapMat_mod]
  exact g.valid.lat.isPseudoBasis_pbMat.imageUnder (g.valid.lat.isPseudoBasis_pbMat.indep.map' (mulVecLin _)
    (LinearMap.ker_eq_bot.2 g.injective_Y))

/-- `data` is the encoding of `(M', h')` in the coordinates of this pseudo-basis. -/
theorem Gives.lat_data : g.valid.data.lat =
    M.pull (of fun a => ∑ i, q.vec k a i • b i)ᵀ (mulVec_injective_iff.2 g.isPseudoBasis.indep) := by
  refine HermitianLattice.ext g.isPseudoBasis.preimageUnder_eq.symm
    (Metric.ext (funext fun v => Matrix.ext fun a c => ?_))
  rw [← Metric.bil_single, ← Metric.bil_single, show g.valid.data.lat = _ from g.valid.lat.lat_data _]
  simp only [HermitianLattice.pull, Metric.bilinearAt_pullBack, g.vec_eq]
  rw [mulVec_single_one, mulVec_single_one, mulVec_single_one, mulVec_single_one]
  exact (g.valid.over.bilinearAt_eq ..).trans ((g.over.bilinearAt_eq ..).symm.trans (Metric.bilinearAt_pullBack ..))

variable {δ : ℕ} (rank : r / 2 ^ k = δ)

theorem Gives.pseudoCols_injective : Function.Injective (pseudoCols (g.valid.encoded rank) b).mulVec := by
  subst rank
  exact mulVec_injective_iff.2 g.isPseudoBasis.indep

theorem Gives.lat_encoded :
    (g.valid.encoded rank).1.lat = M.pull (pseudoCols (g.valid.encoded rank) b) (g.pseudoCols_injective rank) := by
  subst rank
  exact g.lat_data

end Gives

variable {ι : Type} {b : Fin r → ι → EN k}

private theorem flatCols_mulVec (c : Fin r → ℚ) : flatCols b *ᵥ c = flat (∑ j, c j • b j) := by
  ext p
  simp [flatCols, flat, mulVec, dotProduct, coord_sum_smul, mul_comm]

theorem flatCols_injective (hb : LinearIndependent ℤ b) : Function.Injective (flatCols b).mulVec := fun c d e => by
  rw [flatCols_mulVec, flatCols_mulVec] at e
  refine ((LinearIndependent.iff_fractionRing ℤ ℚ).1 hb).fintypeLinearCombination_injective ?_
  exact funext fun a => coord_injective (funext fun j => congrFun e (a, j))

variable [Fintype ι]

/-- If `θ b_j = ∑ z_i b_i`, the `z_i` are the column `j` of the matrix of `θ`. -/
theorem ofBasis_col (hb : LinearIndependent ℤ b) (G) {θ : EN k} {j} {z : Fin r → ℚ} (hz : ∑ i, z i • b i = θ • b j) :
    (ofBasis b G θ).T.col j = z := by
  have image : (flatCols fun j => θ • b j).col j = flatCols b *ᵥ z := by rw [flatCols_mulVec, hz]; rfl
  rw [ofBasis, ← mulVec_single_one, ← mulVec_mulVec, mulVec_single_one, image, mulVec_mulVec,
    pinv_mul_eq_one (flatCols_injective hb), one_mulVec]

/-- A lattice `M` over `𝓞_(2^l)` whose vectors are written over `E`: the map `φ` turns `θ` into `θ_1`, and `tr ∘ G` into
the inner product. -/
theorem gives_of_map {l : ℕ} {κ : Type} [Fintype κ] {M : HermitianLattice (EN l) κ} {G : Matrix ι ι (EN k)} {θ : EN k}
    (φ : (ι → EN k) →ₗ[ℚ] κ → EN l) (injective : Function.Injective φ) (mul : ∀ x, φ (θ • x) = theta l 1 • φ x)
    (inner : ∀ x y, M.metric.inner (φ x) (φ y) = tr (x ⬝ᵥ G *ᵥ y)) (hb : LinearIndependent ℤ b)
    (hs : Submodule.span ℤ (Set.range (φ ∘ b)) = M.carrierModule.restrictScalars ℤ) :
    (ofBasis b G θ).Gives M (φ ∘ b) := by
  refine ⟨hb.map' (φ.restrictScalars ℤ) (LinearMap.ker_eq_bot.2 injective), hs, fun i j => inner .., fun j => ?_⟩
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
    (hs.ge (M.carrierModule.smul_mem (thetaO l 1) (hs.le (Submodule.subset_span ⟨j, rfl⟩))))
  have image : ∑ i, (z i : ℚ) • φ (b i) = theta l 1 • φ (b j) := by
    simp only [Int.cast_smul_eq_zsmul]
    exact hz
  have multiple : ∑ i, (z i : ℚ) • b i = θ • b j := injective (by simp only [map_sum, map_smul, mul, image])
  exact image.symm.trans (Finset.sum_congr rfl fun i _ => congrArg (· • φ (b i))
    (congrFun (ofBasis_col hb G multiple) i).symm)

/-- Every lattice whose metric is defined over `E` is given in this way, in any `ℤ`-basis. -/
theorem gives_ofBasis {M : HermitianLattice (EN k) ι} {G : Matrix ι ι (EN k)} (hG : M.metric.Over G)
    (hb : LinearIndependent ℤ b) (hs : Submodule.span ℤ (Set.range b) = M.carrierModule.restrictScalars ℤ) :
    (ofBasis b G (theta k 1)).Gives M b :=
  gives_of_map .id Function.injective_id (fun _ => rfl) hG.inner_eq hb hs

end ZGiven

/-! ## A lattice of full rank, given by its HNF basis -/

namespace HermitianLattice

variable {k δ : ℕ} (M : HermitianLattice (EN k) (Fin δ)) [M.Full] {G : Matrix (Fin δ) (Fin δ) (EN k)}
  (hG : M.metric.Over G)

theorem zrk_full : zrk M.carrierModule = δ * 2 ^ k := by
  rw [zrk_eq M.finitelyGenerated, finrank_EN, show QL.moduleRank M.carrierModule = _ from M.rk_eq_card,
    Fintype.card_fin]

/-- The HNF basis. -/
noncomputable abbrev hnfFamily : Fin (δ * 2 ^ k) → Fin δ → EN k := rankBasis _ (M.carrierModule.restrictScalars ℤ)

include hG in
theorem gives : (ZGiven.ofBasis M.hnfFamily G (theta k 1)).Gives M M.hnfFamily :=
  ZGiven.gives_ofBasis hG (linearIndependent_rankBasis (fg_restrictScalars M.finitelyGenerated) M.zrk_full)
    (span_rankBasis (fg_restrictScalars M.finitelyGenerated) M.zrk_full.le)

/-- The value of the text of Lemma C.3 (b) for the HNF basis. -/
@[expose] noncomputable def encoded : ZEncoded (δ * 2 ^ k) δ k :=
  (M.gives hG).valid.encoded (Nat.mul_div_cancel δ (Nat.two_pow_pos k))

/-- The columns are the vectors of the pseudo-basis. -/
@[expose]
noncomputable def basisMat : Matrix (Fin δ) (Fin δ) (EN k) := pseudoCols (M.encoded hG) M.hnfFamily

theorem isUnit_basisMat : IsUnit (M.basisMat hG) :=
  mulVec_injective_iff_isUnit.1 ((M.gives hG).pseudoCols_injective _)

theorem lat_encoded :
    (M.encoded hG).1.lat = M.pull (M.basisMat hG) (mulVec_injective_iff_isUnit.2 (M.isUnit_basisMat hG)) :=
  (M.gives hG).lat_encoded _

end HermitianLattice

/-! ## The lattice over `𝓞_N` of a module lattice that is given by `G` and `ζ` -/

namespace Given

variable {r : ℕ} (q : Given r) (n : ℕ)

/-- The matrix of the pseudo-basis in the coordinates of `ZGiven.toE`. -/
noncomputable abbrev overBasis : Matrix (Fin (overRank r n)) (Fin (overRank r n)) (EN (halfLog n)) :=
  pbMat ((q.toZ n).mod (halfLog n))

/-- From the coordinates of the pseudo-basis to `ℚ^r`. -/
@[expose] noncomputable def overMap : (Fin (overRank r n) → EN (halfLog n)) →+ Fin r → ℚ :=
  ((q.toZ n).fromE (halfLog n)).toAddMonoidHom.comp (q.overBasis n).mulVecLin.toAddMonoidHom

theorem overMap_apply (x) : q.overMap n x = (q.toZ n).fromE (halfLog n) (q.overBasis n *ᵥ x) := rfl

variable {q n} {k : ℕ} (h : q.Valid n k)
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {b : Fin r → F} {Λ : Submodule ℤ F}
  {ζ : F ≃ₗᵢ[ℝ] F}

include h in
/-- The lattice over `𝓞_N` of `(Λ, ζ)` (Definition 15.6) is given by `G` and the matrix of `θ_1` (`toZ`). -/
private theorem Valid.exists_gives (hb : q.Realizes b Λ ζ) :
    ∃ (δ : ℕ) (M : HermitianLattice (EN (halfLog n)) (Fin δ)) (φ x : _),
    IsLatticeOver n Λ ζ M φ ∧ (q.toZ n).Gives M x ∧ ∀ w, φ (Fintype.linearCombination ℚ x w) = rationalPoint b w := by
  obtain ⟨M, φ, o⟩ := exists_isLatticeOver (hb.isModLat h)
  choose x hx e using fun i => o.imageZ_mod.ge (hb.latticePoint_mem (Pi.single i 1))
  replace e i : φ (x i) = b i := (e i).trans (by simp)
  have value w : φ (Fintype.linearCombination ℚ x w) = rationalPoint b w := by
    simp only [Fintype.linearCombination_apply, map_sum, pt_apply, ← e]
    exact Finset.sum_congr rfl fun i _ => by rw [← _root_.map_ratCast_smul φ ℚ ℝ, Rat.cast_id]
  have injective := o.realizes.injective
  refine ⟨_, M, φ, x, o, ⟨.of_comp φ.toIntLinearMap (funext e ▸ hb.linearIndependent.restrict_scalars' ℤ :), ?_,
    fun i j => by rw [← o.inner_eq, e, e]; exact congrFun₂ hb.gram_eq i j, fun j => injective ?_⟩, value⟩
  · refine Submodule.map_injective_of_injective (f := φ.toIntLinearMap) injective (.trans ?_ o.imageZ_mod.symm)
    rw [Submodule.map_span, ← Set.range_comp, ← hb.lat_eq, latOf_top]
    exact congrArg (Submodule.span _ <| Set.range ·) (funext e)
  refine .trans ?_ ((value ((q.toZ n).T *ᵥ Pi.single j 1)).symm.trans (by simp [Fintype.linearCombination_apply]))
  have unit : IsUnit q.Z.det := (isUnit_iff_isUnit_det _).1 ((isUnit_pow_iff h.pos.ne').1 (h.pow ▸ isUnit_one.neg))
  have single : rationalPoint b (Pi.single j 1) = b j := (value _).symm.trans (by simp [e])
  rw [Given.toZ]
  split_ifs with two
  · rw [o.theta_smul two, e, add_mulVec, map_add, hb.zeta, single, add_right_inj, ζ.symm_apply_eq, ← hb.zeta,
      mulVec_inv_cancel _ unit, single]
  · obtain rfl : n = 1 := by have := h.pos; omega
    rw [show theta (halfLog 1) 1 = 0 from cheb_pow 0, zero_smul, zero_mulVec, map_zero, map_zero]

include h in
theorem Valid.toZ : (q.toZ n).Valid (halfLog n) :=
  have ⟨_, _, _, _, _, g, _⟩ := h.exists_gives h.realizes; g.valid

/-- The encoding of the lattice over `𝓞_N` of `(Λ, ζ)`, by Lemma C.3 (b). -/
@[expose] noncomputable def Valid.overO : LatData (EN (halfLog n)) (Fin (overRank r n)) := h.toZ.data

/-- The sublattice `U ∩ S` in the coordinates of `Λ`. -/
noncomputable abbrev Valid.under :
    Submodule (EN (halfLog n)) (Fin (overRank r n) → EN (halfLog n)) → Submodule ℤ (Fin r → ℤ) :=
  ((q.toZ n).coordMat (halfLog n)).under h.overO (q.overBasis n)

private theorem Valid.mem_overO {x} : x ∈ h.overO.lat.carrierModule ↔ q.overMap n x ∈ LinearMap.range ratV :=
  (congrArg (x ∈ ·.carrierModule) (h.toZ.lat.lat_data h.toZ.over)).to_iff.trans h.toZ.mem_mod

include h in
private theorem Valid.overMap_bijective : Function.Bijective (q.overMap n) :=
  h.toZ.fromE_bijective.comp ⟨h.toZ.lat.pbMat_injective, mulVec_surjective_iff_isUnit.2 h.toZ.lat.isUnit_pbMat⟩

/-- Lemma C.3 (b); Lemma 15.7, last assertion. -/
theorem Valid.isLatticeOver (hb : q.Realizes b Λ ζ) :
    IsLatticeOver n Λ ζ h.overO.lat ((rationalPoint b).comp (q.overMap n)) := by
  obtain ⟨_, M, φ, x, o, g, value⟩ := h.exists_gives hb
  have map (y) : (rationalPoint b).comp (q.overMap n) y = φ ((of fun a => ∑ i, (q.toZ n).vec _ a i • x i)ᵀ *ᵥ y) := by
    rw [g.vec_eq, AddMonoidHom.comp_apply, overMap_apply, ← value, g.pt_fromE, mulVec_mulVec]
    rfl
  have pulled : h.overO.lat = _ := g.lat_data
  refine ⟨rfl, inferInstance, ?_, fun two y => by rw [map, map, mulVec_smul, o.theta_smul two], fun y z => ?_⟩
  · rw [← o.map_eq, g.isPseudoBasis.eq_imageUnder]
    exact AddSubgroup.ext fun _ => ⟨fun ⟨y, hy, e⟩ => ⟨_, ⟨y, hy, rfl⟩, (map y).symm.trans e⟩,
      fun ⟨_, ⟨y, hy, e⟩, e'⟩ => ⟨y, hy, (map y).trans ((congrArg φ e).trans e')⟩⟩
  · simp only [map, o.inner_eq, pulled, Metric.inner_real, HermitianLattice.pull, Metric.bilinearAt_pullBack]

variable (S : Submodule (EN (halfLog n)) (Fin (overRank r n) → EN (halfLog n)))

omit [FiniteDimensional ℝ F] in
theorem Valid.latOf_under : latOf b (h.under S) = imageZ ((rationalPoint b).comp (q.overMap n))
    (h.overO.lat.intersection S) := by
  refine Submodule.ext fun _ => ⟨fun ⟨z, ⟨x, hx, hz⟩, hy⟩ => ⟨x, hx, ?_⟩, fun ⟨x, hx, hy⟩ => ?_⟩
  · exact (congrArg (rationalPoint b) hz).trans ((pt_intCast z).trans hy)
  · obtain ⟨z, hz⟩ := h.mem_overO.1 (HermitianLattice.intersection_le _ S hx)
    exact ⟨z, ⟨x, hx, hz.symm⟩, ((pt_intCast z).symm.trans (congrArg _ hz)).trans hy⟩

theorem Valid.mem_under {z} :
    z ∈ h.under S ↔ (q.overBasis n)⁻¹ *ᵥ (q.toZ n).toE (halfLog n) (ratV z) ∈ S := by
  have unit : IsUnit (q.overBasis n).det := (isUnit_iff_isUnit_det _).1 h.toZ.lat.isUnit_pbMat
  have back (w) : q.overMap n ((q.overBasis n)⁻¹ *ᵥ (q.toZ n).toE (halfLog n) w) = w := by
    rw [overMap_apply, mulVec_inv_cancel _ unit, h.toZ.fromE_toE]
  refine ⟨fun ⟨x, hx, hz⟩ => ?_, fun hz => ⟨_, ⟨h.mem_overO.2 ⟨z, (back _).symm⟩, hz⟩, back _⟩⟩
  rw [h.overMap_bijective.1 ((back _).trans hz.symm)]
  exact hx.2

end Given

end QL

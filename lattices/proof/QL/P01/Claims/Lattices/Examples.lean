/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Module.Ideals
import QL.P01.Dense.Cvp
public import QL.P01.Dense.Sivp
import QL.P01.MLWE.Lattice
import QL.P01.Decode.Lattice.VJ
import QL.Text.Alg.Loops.Lists
public import QL.P01.MLWE.Uniform
public import QLStatement.P01.Side.Eleven
public import QLStatement.P01.Side.Thirteen
import QL.P01.Claims.Programs.WithOracle
import QL.Lattice.Euclid.Flag.Basic
import QL.LinAlg.Saturated.Integer

/-! # Examples of Euclidean lattices: 10.2, 11.16, 13.3, and the example after Corollary 12.2

The ring degree is `n = 1`, so that `ζ = -1`. -/

public section

namespace QL.Text

open Euclid Module Matrix Alg
open scoped InnerProductSpace

section General

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Submodule ℤ F}

/-- Every lattice is a module lattice of ring degree one. -/
theorem isModLat_neg (h : IsDiscreteLattice X) {k : ℕ} (hk : latticeRank X = k) : IsModLat 1 k X (.neg ℝ) := by
  refine ⟨⟨0, rfl⟩, h, hk.trans (mul_one _).symm, Submodule.ext fun x => ⟨?_, fun hx => ?_⟩, fun _ _ => rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact X.neg_mem hy
  · exact mem_act.2 ⟨-x, X.neg_mem hx, neg_neg x⟩

/-- If the inner products of a lattice lie in `c ℤ`, then `nd_min ≥ √c`: the Gram determinants of the sublattices of an
integral lattice are positive integers. -/
theorem sqrt_le_ndMin [FiniteDimensional ℝ F] (h : IsDiscreteLattice X) {c : ℝ} (hc : 0 < c)
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∃ z : ℤ, ⟪x, y⟫_ℝ = c * z) : .ofReal √c ≤ extendedMinNormalizedDet X := by
  refine le_iInf₂ fun W hW => ENNReal.ofReal_le_ofReal ?_
  have lW : IsDiscreteLattice W := h.mono hW.1
  choose A hA using fun i j => hX _ (hW.1 (finBasis ℤ W i).2) _ (hW.1 (finBasis ℤ W j).2)
  have e : (gram ℝ fun i => (finBasis ℤ W i : F)) = c • (of A).map Int.cast := by
    ext i j
    simp [gram_apply, hA]
  have h1 := (lW.isBasis (finBasis ℤ W)).covol_sq
  have h2 := pow_pos lW.covol_pos 2
  rw [e, det_smul, ← Int.cast_det, Fintype.card_fin] at h1
  have h3 : (1 : ℝ) ≤ (of A).det := by exact_mod_cast ((mul_pos_iff_of_pos_left (pow_pos hc _)).1 (h1 ▸ h2) :)
  refine Real.sqrt_le_iff.2 ⟨lW.nd_pos.le,
    (pow_le_pow_iff_left₀ hc.le (sq_nonneg _) (mt lW.rk_eq_zero_iff.1 hW.2)).1 ?_⟩
  rw [← pow_mul, mul_comm, pow_mul, lW.nd_pow, h1]
  exact le_mul_of_one_le_right (pow_pos hc _).le h3

/-- PAPER. Text after Theorem B and Section 13.2, last paragraph: `nd_min(Λ) ≥ 1` and `nd_max(Λ*) ≤ 1` for integral
`Λ`. -/
theorem one_le_ndMin [FiniteDimensional ℝ F] (h : IsDiscreteLattice X) (hX : ∀ x ∈ X, ∀ y ∈ X, ∃ z : ℤ, ⟪x, y⟫_ℝ = z) :
    1 ≤ extendedMinNormalizedDet X ∧ determinantSmoothing (dual X) ≤ 1 := by
  rw [← ENNReal.ofReal_le_one, h.isLat_dual.ndMax_eq_inv, h.dual_dual, ENNReal.inv_le_one, and_self]
  simpa using sqrt_le_ndMin h one_pos (by simpa using hX)

/-- The lattice spanned by the members `e i`, `i ∈ s`, of a family. -/
abbrev spanOn {ι : Type} (e : ι → F) (s : Set ι) : Submodule ℤ F := .span ℤ (e '' s)

/-- The rank and the determinant of the lattice spanned by some members of an orthogonal basis. -/
theorem rk_covol_spanOn [FiniteDimensional ℝ F] {ι : Type} {e : ι → F} (he : Pairwise fun i j => ⟪e i, e j⟫_ℝ = 0)
    (h0 : ∀ i, e i ≠ 0) (s : Finset ι) :
    latticeRank (spanOn e s) = s.card ∧ covolume (spanOn e s) = ∏ i ∈ s, ‖e i‖ := by
  have orth : Pairwise fun i j : s => ⟪e i, e j⟫_ℝ = 0 := he.comp_of_injective Subtype.val_injective
  have indep := linearIndependent_of_ne_zero_of_inner_eq_zero (fun i : s => h0 i) orth
  rw [spanOn, Set.image_eq_range]
  exact ⟨((isBasis_spannedLattice indep).latticeRank_eq_card).trans (Fintype.card_coe s),
    (covol_span_of_orthogonal orth fun _ => h0 _).trans (Finset.prod_coe_sort s fun i => ‖e i‖)⟩

variable [FiniteDimensional ℝ F] {ι : Type} {e : ι → F} (he : Pairwise fun i j => ⟪e i, e j⟫_ℝ = 0)

include he in
/-- A lattice with an orthogonal basis of vectors of one norm `c` is semistable, with `nd = c`. -/
theorem semistable_span [Fintype ι] [Nonempty ι] {c : ℝ} (h0 : 0 < c) (hc : ∀ i, ‖e i‖ = c) :
    let X := Submodule.span ℤ (Set.range e)
    IsDiscreteLattice X ∧ latticeRank X = Fintype.card ι ∧ Semistable X ∧ normalizedDet X = c := by
  classical
  intro X
  have ne (i) : e i ≠ 0 := norm_pos_iff.1 (hc i ▸ h0)
  have lattice : IsDiscreteLattice X := isLat_span (linearIndependent_of_ne_zero_of_inner_eq_zero ne he)
  obtain ⟨rk_eq, covol_eq⟩ : latticeRank X = Fintype.card ι ∧ covolume X = c ^ Fintype.card ι := by
    simpa [spanOn, hc] using rk_covol_spanOn he ne .univ
  have rk_ne : latticeRank X ≠ 0 := rk_eq ▸ Fintype.card_ne_zero
  have inner_eq (i j) : ⟪e i, e j⟫_ℝ = c ^ 2 * (if i = j then 1 else 0 : ℤ) := by
    split_ifs with h
    · simp [h, hc]
    · simp [he h]
  have nd_eq : normalizedDet X = c :=
    (pow_left_inj₀ lattice.nd_pos.le h0.le rk_ne).1 (by rw [lattice.nd_pow, covol_eq, rk_eq])
  have ne_bot : X ≠ ⊥ := mt lattice.rk_eq_zero_iff.2 rk_ne
  refine ⟨lattice, rk_eq, semistable_iff_ndMin.2 ⟨ne_bot, (ndMin_le_nd ne_bot).antisymm ?_⟩, nd_eq⟩
  rw [nd_eq, ← Real.sqrt_sq h0.le]
  refine sqrt_le_ndMin lattice (pow_pos h0 2) fun x hx y hy => ?_
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hy
  refine ⟨∑ i, a i * b i, ?_⟩
  simp [sum_inner, inner_sum, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_left, inner_smul_right, inner_eq, Finset.mul_sum,
    mul_comm, mul_left_comm, mul_assoc]

include he in
theorem along_spanOn {s t : Set ι} : quotientLattice (spanOn e s) (spanOn e t) = spanOn e (t \ s) := by
  have fixed (j) (hj : j ∉ s) : (linearSpan (spanOn e s))ᗮ.starProjection (e j) = e j := by
    rw [Submodule.starProjection_eq_self_iff, linearSpan, Submodule.span_span_of_tower, Submodule.mem_orthogonal_span]
    exact Set.forall_mem_image.2 fun i hi => he fun e => hj (e ▸ hi)
  rw [quotientLattice, linearImage, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    by_cases hs : j ∈ s
    · have : (linearSpan (spanOn e s))ᗮ.starProjection (e j) = 0 := Submodule.starProjection_orthogonal_apply_eq_zero
        (Submodule.subset_span (Submodule.subset_span ⟨j, hs, rfl⟩))
      exact this.symm ▸ Submodule.zero_mem _
    · exact (fixed j hs).symm ▸ Submodule.subset_span ⟨j, ⟨hj, hs⟩, rfl⟩
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨_, ⟨j, hj.1, rfl⟩, fixed j hj.2⟩

/-- An orthogonal basis `e` whose vectors of level `i < p` have the norm `c i`, which increases with `i`. -/
structure Levels (e : ι → F) (level : ι → ℕ) (p : ℕ) (c : ℕ → ℝ) : Prop where
  orthogonal : Pairwise fun i j => ⟪e i, e j⟫_ℝ = 0
  level_lt : ∀ j, level j < p
  exists_level : ∀ i < p, ∃ j, level j = i
  pos : ∀ i < p, 0 < c i
  norm_eq : ∀ j, ‖e j‖ = c (level j)
  rises : ∀ i, i + 1 < p → c i < c (i + 1)

namespace Levels

variable [Fintype ι] {level : ι → ℕ} {p i : ℕ} {c : ℕ → ℝ} (h : Levels e level p c)
include h

omit [Fintype ι] [FiniteDimensional ℝ F] in
theorem linearIndependent : LinearIndependent ℝ e :=
  linearIndependent_of_ne_zero_of_inner_eq_zero (fun j => norm_pos_iff.1 (h.norm_eq j ▸ h.pos _ (h.level_lt j)))
    h.orthogonal

omit [Fintype ι] in
theorem along_eq :
    quotientLattice (spanOn e {j | level j < i}) (spanOn e {j | level j < i + 1}) = spanOn e {j | level j = i} := by
  rw [along_spanOn h.orthogonal]
  congr 1
  ext j
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
  omega

theorem semistable (hi : i < p) :
    Semistable (spanOn e {j | level j = i}) ∧ normalizedDet (spanOn e {j | level j = i}) = c i := by
  have : Nonempty {j | level j = i} := nonempty_subtype.2 (h.exists_level i hi)
  obtain ⟨-, -, semistable⟩ := semistable_span (h.orthogonal.comp_of_injective Subtype.val_injective) (h.pos i hi)
    fun j : {j | level j = i} => (h.norm_eq j).trans (congrArg c j.2)
  rwa [spanOn, Set.image_eq_range]

/-- The canonical filtration consists of the spans of the vectors of level less than `i`. -/
theorem isStableChain : IsStableChain (.span ℤ (.range e)) (fun i => spanOn e {j | level j < i}) p where
  zero := by simp
  last := by simp [h.level_lt, spanOn]
  isSat i _ := (isBasis_spannedLattice h.linearIndependent).isSaturated_span {j | level j < i}
  lt i hi := by
    refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono fun _ => Nat.lt_succ_of_lt)) fun same => ?_
    refine (h.semistable hi).1.1 ?_
    rw [← h.along_eq, ← same, along_spanOn h.orthogonal]
    simp
  semistable i hi := by
    rw [h.along_eq]
    exact (h.semistable hi).1
  rises i hi := by
    rw [h.along_eq, h.along_eq, (h.semistable (by omega)).2, (h.semistable hi).2]
    exact h.rises i hi

end Levels

/-- The orthogonal basis `(a, 0)`, `(0, c)` with `0 < a < c`. -/
theorem levels_axes {a c : ℝ} (ha : 0 < a) (lt : a < c) :
    Levels ![!₂[a, 0], !₂[0, c]] Fin.val 2 fun i => [a, c].getD i 0 where
  orthogonal i j hij := by fin_cases i <;> fin_cases j <;> simp_all [PiLp.inner_apply]
  level_lt j := j.2
  exists_level i hi := ⟨⟨i, hi⟩, rfl⟩
  pos i hi := by interval_cases i <;> simp [ha, ha.trans lt]
  norm_eq j := by fin_cases j <;> simp [EuclideanSpace.norm_eq, ha.le, (ha.trans lt).le]
  rises i hi := by simp [show i = 0 by omega, lt]

/-- The data that give its lattice, with `ζ = -1`. -/
theorem realizes_axes {a c : ℚ} (ha : 0 < a) (lt : a < c) : Given.Realizes ⟨diagonal ![a ^ 2, c ^ 2], -1⟩
    ![!₂[(a : ℝ), 0], !₂[0, c]] (.span ℤ (.range ![!₂[(a : ℝ), 0], !₂[0, c]])) (.neg ℝ) := by
  refine ⟨⟨?_, (levels_axes (mod_cast ha) (mod_cast lt)).linearIndependent⟩, latOf_top, fun x => by simp [neg_mulVec]⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram_apply, PiLp.inner_apply, sq, -inner_self_eq_norm_sq_to_K]

/-! ## Example 10.2 -/

/-- PAPER. Example 10.2 (Section 10): the canonical filtration of a lattice with an orthogonal basis of norms
`1/4, 1, 1, 2`; its successive quotients, the second of which has an orthonormal basis. -/
theorem orthogonal_basis {e : Fin 4 → F} (he : Pairwise fun i j => ⟪e i, e j⟫_ℝ = 0)
    (hn : ∀ i, ‖e i‖ = ![1 / 4, 1, 1, 2] i) :
    IsCanonical (Submodule.span ℤ (Set.range e)) (orthChain e) 3 ∧ Orthonormal ℝ ![e 1, e 2] ∧
      ∀ i : Fin 3, quotientLattice (orthChain e i) (orthChain e (i + 1)) =
        ![ℤ ∙ e 0, .span ℤ (.range ![e 1, e 2]), ℤ ∙ e 3] i ∧
        Semistable (quotientLattice (orthChain e i) (orthChain e (i + 1))) ∧
        normalizedDet (quotientLattice (orthChain e i) (orthChain e (i + 1))) = ![1 / 4, 1, 2] i := by
  have h : Levels e ![0, 1, 1, 2] 3 fun i => [1 / 4, 1, 2].getD i 0 :=
    { orthogonal := he
      level_lt := by decide
      exists_level := by decide
      pos i hi := by interval_cases i <;> simp
      norm_eq j := by fin_cases j <;> simp [hn]
      rises i hi := by obtain rfl | rfl : i = 0 ∨ i = 1 := (by omega) <;> norm_num }
  have lattice := isLat_span h.linearIndependent
  have chain_eq (i) (hi : i ≤ 3) : orthChain e i = spanOn e {j | ![0, 1, 1, 2] j < i} := by
    have below : {j | ![0, 1, 1, 2] j < i} = [∅, {0}, {0, 1, 2}, .univ].getD i ∅ := by
      ext j
      interval_cases i <;> fin_cases j <;> simp
    rw [below]
    interval_cases i <;> simp [orthChain, spanOn, Set.image_insert_eq, Submodule.span_insert, sup_assoc]
  refine ⟨?_, ⟨fun i => by fin_cases i <;> simp [hn], fun i j hij => ?_⟩, fun i => ?_⟩
  · obtain ⟨len, terms⟩ := (isStableChain_iff lattice).1 h.isStableChain
    exact (isCanonical_iff lattice).2 ⟨len, fun i hi => (chain_eq i hi).trans (terms i hi)⟩
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact he (by decide)
  · have level_eq : {j | ![0, 1, 1, 2] j = i.1} = ![{0}, {1, 2}, {3}] i := by
      ext j
      fin_cases i <;> fin_cases j <;> simp
    obtain ⟨semistable, nd_eq⟩ := h.semistable i.2
    rw [chain_eq i (by omega), chain_eq (i + 1) (by omega), h.along_eq]
    refine ⟨?_, semistable, nd_eq.trans (by fin_cases i <;> rfl)⟩
    rw [level_eq]
    fin_cases i <;> simp [spanOn, Set.image_insert_eq, Set.pair_comm]

end General

/-! ## Example 11.16

The vector `embVec w y c` is `(y, c)` with the last coordinate multiplied by `w`. -/

section General

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Submodule ℤ F}

private theorem kannan_one (t : F) {w : ℝ} (hw : w ≠ 0) :
    kannan 1 X (.neg ℝ) t w = linearImage (embInl 1) X ⊔ ℤ ∙ embVec w t (ringOne 1) :=
  (tower_zero rfl hw).symm.trans (tower_last rfl rfl hw)

variable [FiniteDimensional ℝ F] {a b : F}

private theorem isLat_kannan (h : IsModLat 1 (finrank ℝ F) X (.neg ℝ)) (t : F) {w : ℝ} (hw : 0 < w) :
    IsDiscreteLattice (kannan 1 X (.neg ℝ) t w) := by
  have full : linearSpan X = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [← h.isLat.rk_eq_finrank_linearSpan, h.rk_eq, mul_one])
  exact h.isLat_kannan (full ▸ trivial) hw

/-- Two orthogonal vectors of one norm. -/
private theorem orth_pair (h : ⟪a, b⟫_ℝ = 0) {c : ℝ} (hc : 0 < c) (ha : ‖a‖ = c) (hb : ‖b‖ = c) :
    let X := Submodule.span ℤ {a, b}
    IsDiscreteLattice X ∧ latticeRank X = 2 ∧ Semistable X ∧ normalizedDet X = c := by
  simpa [Set.pair_comm] using semistable_span (e := ![a, b])
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]) hc (Fin.forall_fin_two.2 ⟨ha, hb⟩)

open InnerProductSpace in
/-- A lattice of rank two whose first basis vector is no longer than the second Gram-Schmidt vector. -/
private theorem ndMin_pair (ha : a ≠ 0) (h : ‖a‖ ^ 4 + ⟪a, b⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2) :
    extendedMinNormalizedDet (Submodule.span ℤ {a, b}) = .ofReal ‖a‖ := by
  have hp := norm_pos_iff.2 ha
  have li : LinearIndependent ℝ ![a, b] := (LinearIndependent.pair_iff' ha).2 fun c e => by
    subst e
    simp only [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
    nlinarith [pow_pos hp 4]
  refine (ndMin_le_norm (Submodule.subset_span (by simp)) ha).antisymm ?_
  rw [show {a, b} = Set.range ![a, b] by simp [Set.pair_comm]]
  have l := isLat_span li
  rw [← l.ndj_one (mt l.rk_eq_zero_iff.2 (by simp [(isBasis_spannedLattice li).latticeRank_eq, -Matrix.range_cons]))]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (ndj_mem_Icc_gramSchmidt l (Basis.span (li.restrict_scalars' ℤ)) 0).1)
  simp only [Basis.coe_span_apply]
  have e0 : gramSchmidt ℝ ![a, b] 0 = a := gramSchmidt_bot ..
  refine (Finset.le_inf'_iff ..).2 fun i _ => ?_
  fin_cases i
  · exact (congrArg norm e0).ge
  · change ‖a‖ ≤ ‖gramSchmidt ℝ ![a, b] 1‖
    rw [gramSchmidt_def, show Finset.Iio (1 : Fin 2) = {0} by decide, Finset.sum_singleton, e0,
      Submodule.starProjection_singleton, ← sq_le_sq₀ hp.le (norm_nonneg _), norm_sub_sq_real]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, real_inner_comm a b, RCLike.ofReal_real_eq_id, id]
    field_simp
    nlinarith

/-- PAPER. After Theorem B, and the Overview (decoding radii): decoding is unique at distances less than `λ₁ / 2`. -/
theorem eq_of_lt_half {t x y : F} {ϱ : ℝ} (hϱ : ϱ < successiveMinimum X 1 / 2) (hx : x ∈ X) (hy : y ∈ X)
    (hx' : ‖t - x‖ ≤ ϱ) (hy' : ‖t - y‖ ≤ ϱ) : x = y :=
  eq_of_norm_sub_add_lt (t := t) hx hy (by rw [norm_sub_rev x, norm_sub_rev y]; linarith)

end General

private theorem inner_vec3 (a b c a' b' c' : ℝ) : ⟪vec3 a b c, vec3 a' b' c'⟫_ℝ = a * a' + b * b' + c * c' := by
  simp [vec3, vec1, PiLp.inner_apply, mul_comm]

private theorem norm_vec3 (a b c : ℝ) : ‖vec3 a b c‖ = √(a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [norm_eq_sqrt_real_inner, inner_vec3]; simp only [sq]

private theorem vec3_add (a b c a' b' c' : ℝ) : vec3 a b c + vec3 a' b' c' = vec3 (a + a') (b + b') (c + c') := by
  simp [vec3, vec1, ← WithLp.toLp_add]

private theorem smul_vec3 (x a b c : ℝ) : x • vec3 a b c = vec3 (x * a) (x * b) (x * c) := by
  simp [vec3, vec1, ← WithLp.toLp_smul]

private theorem norm_two (a b : ℝ) : ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = √(a ^ 2 + b ^ 2) := by
  simp [EuclideanSpace.norm_eq]

private theorem lat97_spec : IsDiscreteLattice lat97 ∧ latticeRank lat97 = 2 ∧ Semistable lat97 ∧
    normalizedDet lat97 = √97 :=
  orth_pair (by simp [PiLp.inner_apply]; norm_num) (by positivity) (by rw [norm_two]; norm_num)
    (by rw [norm_two]; norm_num)

private theorem embVec_eq (w a b : ℝ) : embVec w !₂[a, b] (ringOne 1) = vec3 a b w := by
  simp only [embVec, vec3, vec1]
  congr 2
  ext i
  fin_cases i
  simp

private theorem embInl_eq (a b : ℝ) : embInl 1 !₂[a, b] = vec3 a b 0 := by
  rw [embInl_apply 0, ← embVec_eq]
  simp [embVec]

private theorem mem_lat97 {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ lat97 ↔ ∃ a b : ℤ, x 0 = a ∧ x 1 = b ∧ 97 ∣ b - 22 * a := by
  rw [lat97, Submodule.mem_span_pair]
  refine ⟨?_, fun ⟨a, b, h0, h1, c, h⟩ => ⟨a + 4 * c, -2 * a - 9 * c, ?_⟩⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨9 * a + 4 * b, 4 * a - 9 * b, by simp; ring, by simp; ring, ⟨-2 * a - b, by ring⟩⟩
  · have : (b : ℝ) = 22 * a + 97 * c := by exact_mod_cast (by omega)
    ext i
    fin_cases i <;> simp [h0, h1, this] <;> ring

/-- PAPER. Example 11.16: the first lattice is a module lattice for `ζ = -1`. -/
theorem isModLat_lat97 : IsModLat 1 2 lat97 (.neg ℝ) := isModLat_neg lat97_spec.1 lat97_spec.2.1

private theorem sqrt_mem {x a b : ℝ} (hb : 0 < b) (lo : a ^ 2 < x) (hi : x < b ^ 2) : √x ∈ Set.Ioo a b :=
  ⟨Real.lt_sqrt_of_sq_lt lo, (Real.sqrt_lt' hb).2 hi⟩

private theorem ndMin_lat97 : extendedMinNormalizedDet lat97 = .ofReal √97 := by
  obtain ⟨-, -, semistable, nd_eq⟩ := lat97_spec
  rw [semistable.ndMin_eq, nd_eq]

private theorem emb97_eq : emb97 = .span ℤ {vec3 9 4 0, vec3 4 (-9) 0, vec3 0 20 3} := by
  rw [emb97, kannan_one _ three_ne_zero, linearImage, lat97, Submodule.map_span, Set.image_pair, embVec_eq]
  simp only [LinearMap.coe_restrictScalars, embInl_eq, Submodule.span_insert, sup_assoc]

private theorem norm_short : ‖vec3 (-1) (-2) 3‖ = √14 := by rw [norm_vec3]; norm_num

private theorem short_mem : vec3 (-1) (-2) 3 ∈ emb97 := by
  rw [emb97, ← tower_zero rfl three_ne_zero, ← embVec_eq, embVec_one_mem_tower rfl three_ne_zero]
  exact mem_lat97.2 ⟨1, 22, by simp, by simp; norm_num, by norm_num⟩

private theorem along_short :
    quotientLattice (ℤ ∙ vec3 (-1) (-2) 3) emb97 = .span ℤ {vec3 (109 / 14) (22 / 14) (51 / 14), vec3 5 (-7) (-3)} := by
  set v := vec3 (-1) (-2) 3
  have proj (y) : (linearSpan (ℤ ∙ v))ᗮ.starProjection y = y + (-(⟪v, y⟫_ℝ / 14)) • v := by
    simp only [linearSpan, Submodule.span_span_of_tower]
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton, norm_short, neg_smul,
      sub_eq_add_neg]
    simp
  have first : (linearSpan (ℤ ∙ v))ᗮ.starProjection (vec3 9 4 0) = vec3 (109 / 14) (22 / 14) (51 / 14) := by
    rw [proj, inner_vec3, smul_vec3, vec3_add]; norm_num
  have second : (linearSpan (ℤ ∙ v))ᗮ.starProjection (vec3 4 (-9) 0) = vec3 5 (-7) (-3) := by
    rw [proj, inner_vec3, smul_vec3, vec3_add]; norm_num
  have third : (linearSpan (ℤ ∙ v))ᗮ.starProjection (vec3 0 20 3) =
      (1 : ℤ) • vec3 (109 / 14) (22 / 14) (51 / 14) + (-2 : ℤ) • vec3 5 (-7) (-3) := by
    rw [proj, inner_vec3, smul_vec3, vec3_add, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, smul_vec3,
      smul_vec3, vec3_add]
    norm_num
  rw [quotientLattice, linearImage, emb97_eq, Submodule.map_span, Set.image_insert_eq, Set.image_pair]
  simp only [LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe, first, second, third]
  rw [Set.pair_comm, Set.insert_comm, Submodule.span_insert_eq_span (Submodule.mem_span_pair.2 ⟨_, _, rfl⟩)]

private theorem ndMin_along_short :
    extendedMinNormalizedDet (quotientLattice (ℤ ∙ vec3 (-1) (-2) 3) emb97) ∈
      Set.Ioo (ENNReal.ofReal 8.73) (.ofReal 8.74) := by
  have ndMin_eq : extendedMinNormalizedDet (quotientLattice (ℤ ∙ vec3 (-1) (-2) 3) emb97) =
      .ofReal ‖vec3 (109 / 14) (22 / 14) (51 / 14)‖ := by
    rw [along_short]
    refine ndMin_pair (norm_pos_iff.1 (by rw [norm_vec3]; positivity)) ?_
    rw [pow_mul _ 2 2, norm_vec3, norm_vec3, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), inner_vec3]
    norm_num
  obtain ⟨lo, hi⟩ : ‖vec3 (109 / 14) (22 / 14) (51 / 14)‖ ∈ Set.Ioo 8.73 8.74 :=
    norm_vec3 .. ▸ sqrt_mem (by norm_num) (by norm_num) (by norm_num)
  rw [ndMin_eq]
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 lo, (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hi⟩

private theorem below_emb97 : IsBelow emb97 (3 * √2) (ℤ ∙ vec3 (-1) (-2) 3) := by
  have root14 : √14 ∈ Set.Ioo (3.74 : ℝ) 3.75 := sqrt_mem (by norm_num) (by norm_num) (by norm_num)
  have root2 : √2 ∈ Set.Ioo (1.414 : ℝ) 1.415 := sqrt_mem (by norm_num) (by norm_num) (by norm_num)
  have ne : vec3 (-1) (-2) 3 ≠ 0 := norm_pos_iff.1 (by rw [norm_short]; positivity)
  refine ⟨⟨?_, fun x hx hs => ?_⟩, ?_, ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem ..).2 short_mem
  · rw [linearSpan, Submodule.span_span_of_tower, Submodule.mem_span_singleton] at hs
    obtain ⟨c, rfl⟩ := hs
    obtain ⟨z, hz⟩ := ((mem_kannan rfl three_ne_zero).1 hx).1 0
    rw [map_smul, ← embVec_eq, lastCoord_embVec three_ne_zero] at hz
    exact Submodule.mem_span_singleton.2 ⟨z, by rw [← Int.cast_smul_eq_zsmul ℝ, ← hz]; simp⟩
  · rw [(semistable_span_singleton ne).ndMax_eq (isLat_span_singleton ne), nd_span_singleton ne, norm_short]
    linarith [root14.2, root2.1]
  · exact ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith [root2.2])).trans ndMin_along_short.1

private theorem meet_lat97 : meet lat97 (ℤ ∙ vec3 (-1) (-2) 3) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 (mem_meet.1 hx).2
  have last := congrArg (fun u => lastCoord 3 u 0) hz
  rw [map_zsmul, ← embVec_eq, lastCoord_embVec three_ne_zero, embInl_apply 3, lastCoord_embVec three_ne_zero] at last
  obtain rfl : z = 0 := by simpa using last
  rw [zero_smul] at hz
  exact norm_eq_zero.1 (by rw [← norm_embInl (n := 1), ← hz, norm_zero])

private theorem near_lat97 : Euclid.near lat97 !₂[0, 20] 3 = {!₂[1, 22]} := by
  obtain ⟨lattice, rk_eq, semistable, nd_eq⟩ := lat97_spec
  have diff : (!₂[0, 20] - !₂[1, 22] : EuclideanSpace ℝ (Fin 2)) = !₂[-1, -2] := by
    ext i
    fin_cases i <;> norm_num
  have close : ‖(!₂[0, 20] - !₂[1, 22] : EuclideanSpace ℝ (Fin 2))‖ ≤ 3 := by
    rw [diff, norm_two]
    exact (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have mem : !₂[1, 22] ∈ lat97 := mem_lat97.2 ⟨1, 22, by simp, by simp, by norm_num⟩
  have ndj_eq : successiveNormalizedDet lat97 1 = √97 := (semistable.ndj_eq lattice le_rfl (by omega)).trans nd_eq
  have le_min := ndj_le_lam lattice le_rfl (by omega)
  have six_lt : (6 : ℝ) < √97 := Real.lt_sqrt_of_sq_lt (by norm_num)
  exact Set.eq_singleton_iff_unique_mem.2 ⟨⟨mem, close⟩, fun x hx =>
    eq_of_lt_half (by linarith) hx.1 mem hx.2 close⟩

/-- PAPER. Example 11.16, first item: `J = 1`, `ϱ = w = 3`, `λ = 3 √2`. -/
theorem bdd_example :
    (⟪(!₂[9, 4] : EuclideanSpace ℝ (Fin 2)), !₂[4, -9]⟫_ℝ = 0 ∧ ‖(!₂[9, 4] : EuclideanSpace ℝ (Fin 2))‖ = √97 ∧
      ‖(!₂[4, -9] : EuclideanSpace ℝ (Fin 2))‖ = √97 ∧ extendedMinNormalizedDet lat97 = .ofReal √97 ∧
        √97 ∈ Set.Ioo (9.84 : ℝ) 9.85) ∧
    (.ofReal (2 * 3) < extendedMinNormalizedDet lat97 ∧ 3 * √2 = 3 * √(1 + 1 / 1) ∧ 3 * √2 ∈ Set.Ioo (4.24 : ℝ) 4.25) ∧
    emb97 = .span ℤ {vec3 9 4 0, vec3 4 (-9) 0, vec3 0 20 3} ∧
    (vec3 (-1) (-2) 3 ∈ emb97 ∧ ‖vec3 (-1) (-2) 3‖ = √14 ∧ √14 ∈ Set.Ioo (3.74 : ℝ) 3.75) ∧
    extendedMinNormalizedDet (quotientLattice (ℤ ∙ vec3 (-1) (-2) 3) emb97) ∈
      Set.Ioo (ENNReal.ofReal 8.73) (.ofReal 8.74) ∧
    IsBelow emb97 (3 * √2) (ℤ ∙ vec3 (-1) (-2) 3) ∧ (ℤ ∙ vec3 (-1) (-2) 3) ⊓ linearImage (embInl 1) lat97 = ⊥ ∧
    {x | x ∈ lat97 ∧ ‖!₂[0, 20] - x‖ ≤ 3} = {!₂[1, 22]} ∧
    (!₂[0, 20] - !₂[-1, -2] : EuclideanSpace ℝ (Fin 2)) = !₂[1, 22] := by
  have root97 : √97 ∈ Set.Ioo (9.84 : ℝ) 9.85 := sqrt_mem (by norm_num) (by norm_num) (by norm_num)
  have root2 : √2 ∈ Set.Ioo (1.414 : ℝ) 1.415 := sqrt_mem (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_, ?_, ndMin_lat97, root97⟩, ⟨?_, by norm_num, ?_⟩, emb97_eq,
    ⟨short_mem, norm_short, sqrt_mem (by norm_num) (by norm_num) (by norm_num)⟩, ndMin_along_short, below_emb97,
    img_meet.symm.trans ((congrArg _ meet_lat97).trans (Submodule.map_bot _)), near_lat97, ?_⟩
  · simp [PiLp.inner_apply]; norm_num
  · rw [norm_two]; norm_num
  · rw [norm_two]; norm_num
  · rw [ndMin_lat97, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith [root97.1]
  · exact ⟨by linarith [root2.1], by linarith [root2.2]⟩
  · ext i
    fin_cases i <;> norm_num

private theorem inner_vec2 (a c a' c' : ℝ) : ⟪vec2 a c, vec2 a' c'⟫_ℝ = a * a' + c * c' := by
  simp [vec2, vec1, PiLp.inner_apply, mul_comm]

private theorem norm_vec2 (a c : ℝ) : ‖vec2 a c‖ = √(a ^ 2 + c ^ 2) := by
  rw [norm_eq_sqrt_real_inner, inner_vec2]; simp only [sq]

private theorem norm_vec1 (a : ℝ) : ‖vec1 a‖ = |a| := by simp [vec1, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private theorem intLat_one : integerLattice (Fin 1) = ℤ ∙ vec1 1 := by
  ext x
  rw [Submodule.mem_span_singleton, mem_integerLattice_iff_coords, Fin.forall_fin_one]
  refine exists_congr fun z => ⟨fun h => ?_, fun h => by simp [← h, vec1]⟩
  ext i
  fin_cases i
  simp [vec1, h]

private theorem one_ne : vec1 1 ≠ 0 := norm_pos_iff.1 (by simp [norm_vec1])

theorem isModLat_int : IsModLat 1 1 (integerLattice (Fin 1)) (.neg ℝ) :=
  intLat_one ▸ isModLat_neg (isLat_span_singleton one_ne) (latticeRank_span_singleton one_ne)

theorem isLat_embHalf : IsDiscreteLattice embHalf := isLat_kannan (by simpa using isModLat_int) _ one_half_pos

/-- PAPER. Example 11.16, second item: `J = 1`, `ϱ = w = 1/2`, `λ = √2 / 2`; `F = X^{≤ λ} = X`, and `D = F ∩ Λ = ℤ` has
`nd D = 1 = 2 ϱ`. -/
theorem bdd_example_half :
    (‖vec1 (1 / 2) - vec1 0‖ = 1 / 2 ∧ ‖vec1 (1 / 2) - vec1 1‖ = 1 / 2) ∧
    embHalf = .span ℤ {vec2 (1 / 2) (1 / 2), vec2 (-1 / 2) (1 / 2)} ∧
    (⟪vec2 (1 / 2) (1 / 2), vec2 (-1 / 2) (1 / 2)⟫_ℝ = 0 ∧ ‖vec2 (1 / 2) (1 / 2)‖ = √2 / 2 ∧
      ‖vec2 (-1 / 2) (1 / 2)‖ = √2 / 2 ∧ √2 / 2 = 1 / 2 * √(1 + 1 / 1)) ∧
    IsBelow embHalf (√2 / 2) embHalf ∧
      (integerLattice (Fin 1) ⊓ embHalf.comap ((embInl 1).restrictScalars ℤ) = integerLattice (Fin 1) ∧
      normalizedDet (integerLattice (Fin 1)) = 1) ∧ (1 : ℝ) = 2 * (1 / 2) := by
  have n (a : ℝ) (h : a ^ 2 = 1 / 4) : ‖vec2 a (1 / 2)‖ = √2 / 2 := by
    rw [norm_vec2, h, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity), div_mul_div_comm,
      Real.mul_self_sqrt zero_le_two]
    norm_num
  have o : ⟪vec2 (1 / 2) (1 / 2), vec2 (-1 / 2) (1 / 2)⟫_ℝ = 0 := by rw [inner_vec2]; norm_num
  have hX : embHalf = .span ℤ {vec2 (1 / 2) (1 / 2), vec2 (-1 / 2) (1 / 2)} := by
    have e₁ : embVec (1 / 2) (vec1 (1 / 2)) (ringOne 1) = vec2 (1 / 2) (1 / 2) := by
      simp only [embVec, vec2, vec1]
      congr 2
      ext i
      fin_cases i
      simp
    have e₂ : embInl 1 (vec1 1) = vec2 (1 / 2) (1 / 2) - vec2 (-1 / 2) (1 / 2) := by
      simp only [embInl, vec2, vec1, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self]
      norm_num
      exact Subsingleton.elim ..
    rw [embHalf, kannan_one _ one_half_pos.ne', linearImage, intLat_one, Submodule.map_span, Set.image_singleton, e₁,
      LinearMap.coe_restrictScalars, e₂, ← Submodule.span_insert]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;> rintro _ (rfl | rfl)
    exacts [Submodule.mem_span_pair.2 ⟨1, -1, by simp [sub_eq_add_neg]⟩, Submodule.subset_span (.inl rfl),
      Submodule.subset_span (.inr rfl), Submodule.mem_span_pair.2 ⟨-1, 1, by simp⟩]
  have hs := orth_pair o (by positivity) (n _ (by norm_num)) (n _ (by norm_num))
  rw [← hX] at hs
  have hF : below isLat_embHalf (√2 / 2) = embHalf :=
    (below_le ..).antisymm (le_below _ (by positivity) le_rfl hs.2.2.1 hs.2.2.2.le)
  have s (a b : ℝ) : vec1 a - vec1 b = vec1 (a - b) := by simp [vec1, ← WithLp.toLp_sub]
  refine ⟨⟨by rw [s, norm_vec1]; norm_num, by rw [s, norm_vec1]; norm_num⟩, hX,
    ⟨o, n _ (by norm_num), n _ (by norm_num), by norm_num; ring⟩, (eq_below_iff _ (by positivity)).1 hF.symm,
    ⟨inf_eq_left.2 (Submodule.map_le_iff_le_comap.1 le_sup_left), ?_⟩, by norm_num⟩
  rw [intLat_one, nd_span_singleton one_ne, norm_vec1, abs_one]

private theorem bdd_run {q : Given 1} {b : Fin 1 → EuclideanSpace ℝ (Fin 1)}
    (hq : q.Realizes b (integerLattice (Fin 1)) (.neg ℝ))
    {τ : Fin 1 → ℚ} (hτ : rationalPoint b τ = vec1 (1 / 2)) : (decode 1 q τ (1 / 4) 1).Sure filtAns fun y =>
      ∃ W, y = .inr W ∧ latOf b W = integerLattice (Fin 1) ∧ normalizedDet (latOf b W) = 2 * (1 / 2) := by
  obtain ⟨-, -, ⟨-, -, -, root⟩, below, ⟨hD, hn⟩, -⟩ := bdd_example_half
  have hr : Radii 1 (1 / 2) (1 / 2) (√2 / 2) := ⟨le_rfl, one_half_pos, by simp, by simpa using root⟩
  have hF := ((eq_below_iff isLat_embHalf (by positivity)).2 below).symm
  have hR : (1 / 2 : ℝ) ^ 2 = (1 / 4 : ℚ) := by norm_num
  have hk := realizes_kannan (τ := τ) ⟨hq, hr, isModLat_int, hR⟩
  have hW : latOf b (meetZ (n := 1) ⊤) = integerLattice (Fin 1) := by
    rw [latOf_meetZ (τ := τ) hq one_half_pos, embLat, hk.lat_eq, hτ]
    exact meet_le.antisymm fun x hx => mem_meet.2 (hD.ge hx)
  have loop : (decodeLoop 1 q τ (1 / 4) 1).Sure filtAns (Sum.elim (fun p => List.range 1 = [] ∧ p = (⊤, ⊥))
      (· = .inr (meetZ (n := 1) ⊤))) := by
    refine .step_bind (.forEachUntil (fun u p => u = [] ∧ p = (⊤, ⊥)) ⟨rfl, rfl⟩ ?_)
    rintro _ h v _ e ⟨rfl, rfl⟩ y hy
    obtain rfl : h = 0 := by simpa using (List.cons.inj e).1.symm
    obtain ⟨Y, lZ, e, o⟩ := decodeRound_out ⟨hq, hr, isModLat_int, hR⟩ hy
    obtain rfl : Y = ⊤ := hk.toIsGram.latOf_injective (e.trans (by
      have := hk.lat_eq
      rw [hτ] at this
      simp only [embLat, hτ, this]
      exact hF))
    have h1 : oneZ 1 ∈ Submodule.map (lastZ 1 1) ⊤ := ⟨fun _ => 1, trivial, by ext i; fin_cases i; rfl⟩
    have h2 : finrank ℤ (meetZ (r := 1) (n := 1) ⊤) = 1 := by rw [← hq.toIsGram.rk_latOf, hW, isModLat_int.rk_eq]
    have h3 : meetZ (r := 1) (n := 1) ⊤ ≠ ⊥ := fun e => by rw [e] at h2; simp at h2
    simp [decodeExit, lastZ_zSolve_iff.2 h1, h3] at o
    simp [o]
  rintro y ⟨x | x, o, o'⟩
  · exact absurd (loop _ o).1 (by simp)
  · exact ⟨_, o'.trans (loop _ o), hW, by rw [hW, hn]; norm_num⟩

/-- PAPER. Example 11.16, last sentence: Construction 11.13 returns `W = ℤ`, with `nd W = 2 ϱ`; the bound of Corollary
11.15 is attained. -/
theorem bdd_attained {q : Given 1} {b : Fin 1 → EuclideanSpace ℝ (Fin 1)}
    (hq : q.Realizes b (integerLattice (Fin 1)) (.neg ℝ)) {τ : Fin 1 → ℚ} (hτ : rationalPoint b τ = vec1 (1 / 2)) :
    (decode 1 q τ (1 / 4) 1).Sure
      (fun x Y => ModuleLattices.filtrationProblem.IsInstance x → ModuleLattices.filtrationProblem.IsSolution x Y)
      fun y => ∃ W, y = .inr W ∧ latOf b W = integerLattice (Fin 1) ∧ normalizedDet (latOf b W) = 2 * (1 / 2) :=
  fun y run =>
  have hr : Radii 1 (1 / 2) (1 / 2) (√2 / 2) :=
    ⟨le_rfl, one_half_pos, by simp, by simpa using bdd_example_half.2.2.1.2.2.2⟩
  have asks := decode_asks (τ := τ) (R := 1 / 4) ⟨hq, hr, isModLat_int, by norm_num⟩
  bdd_run hq hτ y ((Alg.mono_of_asked fun z asked _ answer =>
    (ModuleLattices.sol_iff (asks z asked).1).1 (answer ⟨(asks z asked).1, (asks z asked).2.1⟩)).1 y run)

open MLWE in
/-- PAPER. After Corollary 12.2: for `A = (22)` and `u = 20`, `Λ_A` and `t` are the first lattice and its target in
Example 11.16, and the point `(1, 22)` corresponds to the solution `(1, -2)`. -/
theorem mlwe_example :
    let A : Matrix (Fin 1) (Fin 1) (NegacyclicMod 1 97) := .of fun _ _ => 22
    let pair (x : EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) × Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
      !₂[x (.inl 0, 0), x (.inr 0, 0)]
    let point (x y : Fin 1 → Negacyclic ℤ 1) := embedVec (weight 1 1 1) (Sum.elim x y)
    (∀ x, ‖pair x‖ = ‖x‖) ∧ (∀ x, x ∈ latA 1 A ↔ pair x ∈ Submodule.span ℤ {!₂[9, 4], !₂[4, -9]}) ∧
      pair (point 0 fun _ => 20) = !₂[0, 20] ∧
      (fun _ => 20) = A.mulVec (reduceVector 97 fun _ => 1) + reduceVector 97 (fun _ => -2) ∧
      pair (point (fun _ => 1) ((fun _ => 20) - fun _ => -2)) = !₂[1, 22] := by
  intro A pair _
  change _ ∧ (∀ x, _ ↔ pair x ∈ lat97) ∧ pair (point 1 0 _) = _ ∧ IsSolution A _ _ _ ∧ pair (point 1 _ _) = _
  have c (z : ℤ) : (z : Negacyclic ℤ 1).coefficients 0 = z := Negacyclic.coefficients_intCast_zero z
  have m (z : Fin 1 ⊕ Fin 1 → Negacyclic ℤ 1) :
      z ∈ qary A ↔ 97 ∣ (z (.inr 0)).coefficients 0 - 22 * (z (.inl 0)).coefficients 0 := by
    have := Negacyclic.reduce_eq_zero_iff (q := 97) (z (.inr 0) - (22 : ℤ) • z (.inl 0))
    rw [Fin.forall_fin_one, map_sub Negacyclic.coefficients, map_smul] at this
    refine Iff.trans ?_ this
    simp [mem_qary, funext_iff, Matrix.mulVec, dotProduct, A, sub_eq_zero, map_ofNat, reduceVector]
  refine ⟨fun x => ?_, fun x => ?_, ?_, ?_, ?_⟩
  · simp [pair, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  · rw [mem_lat97, latA, mem_modLat]
    refine ⟨?_, fun ⟨a, b, h0, h1, h⟩ => ⟨Sum.elim (fun _ => a) fun _ => b, (m _).2 (by simpa [c] using h), ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, _, by simp [pair, weight], by simp [pair, weight], (m z).1 hz⟩
    · ext ⟨i | i, j⟩ <;> fin_cases i <;> fin_cases j
      · simpa [weight, c, pair] using h0.symm
      · simpa [weight, c, pair] using h1.symm
  · ext i
    fin_cases i
    · simp [pair, weight]
    · simpa [pair, weight] using congrArg (Int.cast : ℤ → ℝ) (c 20)
  · funext i
    simp [MLWE.sample, Matrix.mulVec, dotProduct, A, map_ofNat]
    norm_num
  · ext i
    fin_cases i
    · simpa [pair, weight] using congrArg (Int.cast : ℤ → ℝ) (c 1)
    · have := c 20
      have := c 2
      simp_all [pair, weight]

/-! ## Example 13.3 -/

/-- On the queries that are asked, a right answer is "failure" or `filtrationOf`. -/
theorem out_tryAns {α : Type} {t : Alg Both α} {n k : ℕ} (asks : t.Asks (tryAns.add ⊤) (Both.Within n k))
    {P : FiltQuery → Prop} {a : AllowedAnswers dgsSig} {y}
    (o : t.Out (AllowedAnswers.add (S := trySig)
      (fun x o => (ModuleLattices.filtrationProblem.IsInstance x →
        ∀ Y ∈ o, ModuleLattices.filtrationProblem.IsSolution x Y) ∧ P x) a)
        y) :
    t.Out (AllowedAnswers.add (S := trySig) (fun x o => tryAns x o ∧ P x) a) y := by
  refine (mono_of_asked ?_).1 y o
  rintro (x | x) asked answer right
  · obtain ⟨valid, pos, -⟩ :=
      asks _ (asked.mono (ans' := tryAns.add ⊤) fun | .inl _, _, h => h.1 | .inr _, _, _ => trivial)
    exact ⟨fun Y hY => (ModuleLattices.sol_iff valid).1 (right.1 ⟨valid, pos⟩ Y hY), right.2⟩
  · exact right

namespace CvpExample

private theorem span_eq : Submodule.span ℤ (.range basis) = lat := by simp [basis, lat, Submodule.span_insert, sup_comm]

theorem realizes : given.Realizes basis lat (.neg ℝ) := by
  have data : given = ⟨diagonal ![1 ^ 2, 100 ^ 2], -1⟩ := by
    rw [given, diagonal_vec2]
    norm_num
  simpa only [← data, Rat.cast_one, Rat.cast_ofNat, ← span_eq] using!
    realizes_axes (a := 1) (c := 100) one_pos (by norm_num)

theorem isModLat : IsModLat 1 2 lat (.neg ℝ) := realizes.isModLat
  ⟨⟨0, rfl⟩, rfl, realizes.posDef, fun i j => ⟨-(1 : Matrix _ _ ℤ) i j, by simp [given, one_apply]⟩, by simp [given],
    by simp [given]⟩

theorem pt_target : rationalPoint basis target = !₂[0.5, 3] := by
  ext i
  fin_cases i <;> norm_num [pt_apply, basis, target]

private theorem mem_lat {x} : x ∈ lat ↔ ∃ a c : ℤ, x = !₂[(a : ℝ), 100 * c] := by
  simp only [lat, Submodule.mem_sup, Submodule.mem_span_singleton, exists_exists_eq_and, eq_comm (a := x)]
  refine exists₂_congr fun a c => Eq.congr_left ?_
  ext i
  fin_cases i <;> simp [mul_comm]

private theorem proj (x : EuclideanSpace ℝ (Fin 2)) :
    (linearSpan (ℤ ∙ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))).starProjection x = !₂[x 0, 0] ∧
      (linearSpan (ℤ ∙ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))))ᗮ.starProjection x = !₂[0, x 1] := by
  simp only [Submodule.starProjection_orthogonal_val, linearSpan, Submodule.span_span_of_tower]
  rw [Submodule.starProjection_unit_singleton ℝ (by simp [EuclideanSpace.norm_eq])]
  constructor <;> ext i <;> fin_cases i <;> simp [PiLp.inner_apply]

private theorem terms : (degree isModLat.isLat).len = 2 ∧ term isModLat.isLat 1 = ℤ ∙ !₂[1, 0] ∧
    quotientLattice (ℤ ∙ !₂[1, 0]) lat = ℤ ∙ !₂[0, 100] ∧ stepNd isModLat.isLat 1 = 1 ∧ stepNd isModLat.isLat 2 =
      100 := by
  have levels : Levels basis _ 2 _ := levels_axes one_pos (by norm_num)
  obtain ⟨len, term_eq⟩ := (isStableChain_iff isModLat.isLat).1 (span_eq ▸ levels.isStableChain)
  have first : spanOn basis {j | j.1 < 1} = ℤ ∙ !₂[1, 0] := by simp [spanOn, basis]
  have quotient : spanOn basis {j | j.1 = 1} = ℤ ∙ !₂[0, 100] := by
    simp [spanOn, basis, show {j : Fin 2 | j.1 = 1} = {1} by ext j; fin_cases j <;> simp]
  have stepNd_eq (i) (hi : i < 2) : stepNd isModLat.isLat (i + 1) = [1, 100].getD i 0 := by
    rw [stepNd, Nat.add_sub_cancel, ← term_eq i hi.le, ← term_eq _ hi, levels.along_eq]
    exact (levels.semistable hi).2
  refine ⟨len.symm, (term_eq 1 one_le_two).symm.trans first, ?_, stepNd_eq 0 two_pos, stepNd_eq 1 one_lt_two⟩
  rw [← first, ← quotient, ← levels.along_eq, ← span_eq, ← levels.isStableChain.last]

private theorem far {x} (hx : x ∈ lat) : 3 ≤ ‖!₂[0.5, 3] - x‖ := by
  obtain ⟨a, c, rfl⟩ := mem_lat.1 hx
  refine le_trans ?_ (PiLp.norm_apply_le _ 1)
  have : (3 : ℤ) ≤ |3 - 100 * c| := by grind
  simpa using (Int.cast_le (R := ℝ)).2 this

private theorem norm_image : ‖(!₂[0, 3] : EuclideanSpace ℝ (Fin 2))‖ = 3 := by simp [EuclideanSpace.norm_eq]

/-- Steps 1 and 2 in the example: `i_* = 1`, `𝖫 = 3` and `p = 0`. -/
private theorem of_steps {y L ϱ i} (H : CvpSteps isModLat.isLat !₂[0.5, 3] y L ϱ i) : i = 1 ∧ L = 3 ∧ y 1 = 0 := by
  obtain ⟨len, first, -, α₁, α₂⟩ := terms
  have radius_zero : ϱ 0 < 1 / 2 := α₁ ▸ (H.radius 0 (by omega)).2
  have radius_one : 3 ≤ ϱ 1 := by
    refine le_trans ?_ (H.radius 1 (by omega)).1
    rw [α₂, isModLat.rk_eq, div_div, le_div_iff₀ (by positivity)]
    linarith [(Real.sqrt_le_iff (x := kappa (2 * 1)) (y := 2)).2 (by norm_num [kappa])]
  have origin_near : ¬ϱ 1 < ‖(linearSpan (term isModLat.isLat 1))ᗮ.starProjection (!₂[0.5, 3] - 0)‖ := by
    rw [first, (proj _).2]
    simpa [norm_image] using radius_one
  obtain rfl : i = 1 := by
    have := len ▸ H.le
    interval_cases i
    · have near := (H.near (by omega)).1
      simp only [term, Degree.term_zero, Sat.coe_bot, linearSpan, Submodule.bot_coe, Submodule.span_zero_singleton,
        Submodule.bot_orthogonal_eq_top, Submodule.starProjection_top, ContinuousLinearMap.id_apply] at near
      linarith [far H.mem]
    · rfl
    · exact absurd (H.far 1 one_lt_two 0 (zero_mem _)) origin_near
  have image_zero : y 1 = 0 := by_contra fun ne => origin_near <| (H.near (by omega)).2 0 (zero_mem _) fun same => by
    rw [first, (proj _).2, (proj _).2] at same
    exact ne (by simpa using congrArg (· 1) same.symm)
  refine ⟨rfl, ?_, image_zero⟩
  rw [H.eq, first, (proj _).2]
  simp [image_zero, norm_image, show ϱ 0 ≤ 3 by linarith]

private theorem sure_answers {α : Type} {t : Alg Both α} {P : α → Prop}
    (asks : t.Asks (tryAns.add ⊤) (Both.Within 1 2)) (sure : t.Sure (tryAns.add ⊤) P) : t.Sure answers P := fun y o =>
  have right := out_tryAns (P := ⊤) asks (o.mono fun | .inl _, _, h => ⟨h, trivial⟩ | .inr _, _, h => h)
  sure y (right.mono fun | .inl _, _, h => h.1 | .inr _, _, h => h)

/-- PAPER. Example 13.3 -/
theorem spec [denseTask.Method] [halfGapTask.Method] : Spec := by
  obtain ⟨len, term_one, quotient, α₁, α₂⟩ := terms
  have term_two : term isModLat.isLat 2 = lat := by simp [term, ← len]
  have filtration : Euclid.terms isModLat.isLat = [⊥, first, lat] := by
    simp [Euclid.terms, len, List.range_succ, term_one, term_two, first, show term isModLat.isLat 0 = ⊥ by simp [term]]
  have nd_first : normalizedDet first = 1 := by
    simpa [stepNd, term_one, show term isModLat.isLat 0 = ⊥ by simp [term]] using! α₁
  have nd_quotient : normalizedDet (quotientLattice first lat) = 100 := by simpa [stepNd, term_one, term_two] using! α₂
  refine ⟨realizes, pt_target, (isCanonicalList_iff isModLat.isLat).2 filtration.symm, nd_first, nd_quotient,
    fun x hx => by linarith [far hx], quotient, (proj _).2, by norm_num [nd_quotient, norm_image], ?_, ?_, ?_⟩
  · refine sure_answers (overTerms_asks realizes isModLat one_le_two
      (fun _ _ hp => cvpLevel_asks target realizes isModLat hp) fun _ _ => .pure) ?_
    rintro _ o D rfl
    obtain ⟨_, levels, ⟨⟩⟩ := out_overTerms o
    obtain ⟨_, _, -, steps⟩ := cvp_levels target realizes isModLat
      (isLevel_of_outs target realizes isModLat (fun _ _ => id) levels)
    exact (of_steps (pt_target ▸ steps)).1
  · refine sure_answers (cvp_asks target realizes isModLat one_le_two)
      ((cvp_steps target realizes isModLat).mono fun _ h y hy => ?_)
    obtain ⟨L, ϱ, i, sq_eq, steps, close⟩ := h y hy
    rw [pt_target] at steps close
    obtain ⟨rfl, rfl, image_zero⟩ := of_steps steps
    obtain ⟨a, c, coords⟩ := mem_lat.1 steps.mem
    obtain rfl : c = 0 := by simpa [coords] using image_zero
    refine ⟨by exact_mod_cast sq_eq.symm, a, by simpa using! coords, ?_⟩
    have entry := (PiLp.norm_apply_le _ 0).trans (close one_pos)
    rw [term_one, (proj _).1, α₁, mul_one, coords] at entry
    rw [abs_sub_comm]
    exact le_trans (by simpa using entry) (div_le_self (Phi_pos 2).le (one_le_kappa 2))
  · rw [Phi, div_lt_iff₀ (by positivity)]
    have root_lt := (Real.sqrt_lt' (x := (2 : ℕ)) (y := 1.415) (by norm_num)).2 (by norm_num)
    grw [root_lt]
    linarith [Real.pi_gt_d2]

end CvpExample

end QL.Text

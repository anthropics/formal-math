/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Conjectures
import QL.P01.Sharp.Remarks.Gaps
import QL.P01.Sharp.Remarks.Scale
import QL.P01.Sharp.Circuit.Trusted
import QL.Close.Format.Printed
import QL.Data.Matrix.Basic
import QL.Lattice.Geometry.Codes
import QL.Algo.Lattice.Given.Basic
import QL.Lattice.Euclid.Flag.Basic
import QL.Lattice.Slope.Hull

/-! # The gap of a quadratic form (Section 31.4)

It is the gap of any lattice with this Gram matrix; the gaps of `ℤ^n`, of the Barnes-Wall lattices, of Construction A
lattices and of `a Λ ⊥ a' Λ` ([DvW22, Section 8.1]); families to which the conjectures apply. -/

public section

namespace QL.Iso

open Codes Sharp Euclid Matrix Real RatLat Filter
open scoped Pointwise

/-! ## The gap depends only on the Gram matrix -/

section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {r : ℕ} {S S' : Matrix (Fin r) (Fin r) ℚ}

private theorem gap_img {L : Submodule ℤ E} (h : IsDiscreteLattice L) (φ : E →ₗᵢ[ℝ] F) :
    gap (linearImage φ.toLinearMap L) = gap L := by
  have gh_img {M : Submodule ℤ E} (hM : IsDiscreteLattice M) : gh (linearImage φ.toLinearMap M) = gh M := by
    rw [gh, gh, (hM.isometric_map φ).rk_eq, (hM.isometric_map φ).covol_eq]
  rw [gap, gap, dual_linearImage, gh_img h, gh_img h.isLat_dual, (h.isometric_map φ).lam_eq,
    (h.isLat_dual.isometric_map φ).lam_eq]

/-- `formGap S` is the gap of every lattice that has a basis with the Gram matrix `S`. -/
theorem formGap_eq {b : Fin r → F} (hb : LinearIndependent ℝ b) (gram_eq : gram ℝ b = S.map (↑)) :
    formGap S = gap (spannedLattice b) := by
  let s := vecsOf S
  have realized : IsGram S s := isGram_vecsOf (IsGram.posDef ⟨gram_eq, hb⟩)
  have hs := realized.linearIndependent
  obtain ⟨f, image, norm⟩ := exists_isometry hs (realized.gram_eq.trans gram_eq.symm)
  have full : linearSpan (latOf s ⊤) = ⊤ := by
    rw [latOf_top, ← spannedLattice, linearSpan_spannedLattice, hs.span_eq_top_of_card_eq_finrank' (by simp)]
  have onto : linearImage f (spannedLattice s) = spannedLattice b := by
    simpa only [latOf_top, spannedLattice] using image ⊤
  exact (gap_img (isLat_span hs) ⟨f, fun x => norm x (full.ge trivial)⟩).symm.trans (congrArg gap onto)

/-- The same for an isometry onto a rational lattice `X` that `e` embeds. -/
private theorem formGap_eq_map {ι : Type} [Fintype ι] {G : Matrix ι ι ℚ} {e : (ι → ℚ) →ₗ[ℤ] F} (h : Emb G e e)
    {X : Submodule ℤ (ι → ℚ)} {g : Matrix ι (Fin r) ℚ} (hS : S.PosDef)
    (hg : Pair.IsIsometry S (integerVectors _) G X g) :
    formGap S = gap (X.map e) := by
  have gram_eq : gram ℝ (fun j => e (g.col j)) = S.map (↑) := by
    ext i j
    rw [gram_apply, h.inner, map_apply, ← hg.form, Matrix.mul_assoc]
    rfl
  rw [formGap_eq (linearIndependent_of_posDef_gram (gram_eq ▸ Matrix.posDef_map_ratCast_iff.2 hS)) gram_eq, ← hg.onto,
    isBasis_integerVectors.spannedLattice_eq.symm, Pair.act, Submodule.map_span, Submodule.map_span, ← Set.range_comp,
      ← Set.range_comp, spannedLattice]
  congr 3
  ext j
  simp

theorem Isometric.posDef (h : Isometric S S') (hS' : S'.PosDef) : S.PosDef :=
  have ⟨_, hU⟩ := h
  hU.2 ▸ hS'.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 (hU.1.map (Int.castRingHom ℚ).mapMatrix))

/-- The gap is an invariant of the isometry class. -/
theorem Isometric.formGap_eq (h : Isometric S S') (hS' : S'.PosDef) : formGap S = formGap S' := by
  have hS := h.posDef hS'
  obtain ⟨U, hU⟩ := h
  obtain ⟨e, _, he⟩ := exists_emb (Fin r → ℚ) hS'
  rw [formGap_eq_map he.rat hS (isIsometry_iff.1 hU), formGap_eq_map he.rat hS' .one]

end

/-! ## The three classes of lattices -/

section
variable {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}

/-- Section 31.4: the gap of `ℤ^n` is of the order of `n^(1/2)`. -/
theorem formGap_rotation (hn : 1 ≤ n) (h : Isometric Q 1) :
    formGap Q ∈ Set.Icc ((n : ℝ) ^ (1 / 2 : ℝ) / 6) (n ^ (1 / 2 : ℝ)) := by
  have basis := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal
  have gram_eq : gram ℝ (EuclideanSpace.basisFun (Fin n) ℝ) = (1 : Matrix _ _ ℚ).map (↑) := by
    rw [gram_eq_one_iff_orthonormal.2 basis, Matrix.map_one _ Rat.cast_zero Rat.cast_one]
  obtain ⟨lower, upper⟩ := gap_int hn
  rw [h.formGap_eq .one, formGap_eq basis.linearIndependent gram_eq, spannedLattice, ← integerLattice_eq_span,
    ← sqrt_eq_rpow]
  exact ⟨lower, upper.trans (half_le_self (sqrt_nonneg _))⟩

/-- Section 31.4: the gap of a Barnes-Wall lattice of rank `n = 4^j` is of the order of `n^(1/4)`. -/
theorem formGap_barnesWall (h : IsScaledBarnesWall Q) :
    formGap Q ∈ Set.Icc ((n : ℝ) ^ (1 / 4 : ℝ) / 6) (n ^ (1 / 4 : ℝ)) := by
  obtain ⟨j, G, c₀, -, rank, hc₀, rfl, bw⟩ := h
  obtain ⟨posDef, c₁, hc₁, X, hX, φ, hφ⟩ := isBW bw
  obtain ⟨c, hc, hφ⟩ : ∃ c : ℚ, 0 < c ∧ Pair.IsIsometry (c • 1) X (c₀ • ratM G) (integerVectors _) φ :=
    ⟨_, mul_pos hc₀ hc₁, by rw [Matrix.mul_smul, Matrix.smul_mul, hφ.form, smul_smul], hφ.onto⟩
  obtain ⟨ψ, left, right⟩ := hφ.exists_inv (PosDef.one.smul hc)
  obtain ⟨e, _, emb⟩ := exists_emb (BW.Idx (2 * j) → ℚ) (PosDef.one.smul hc)
  rw [formGap_eq_map emb.rat (posDef.map_intCast.smul hc₀) (hφ.inv left right)]
  exact gap_barnesWall rank hc emb.rat hX

private theorem posDef_and_formGap_constructionA {p : ℕ} [NeZero p] {C : Submodule (ZMod p) (Fin n → ZMod p)}
    (h : IsConstructionA Q C.toAddSubgroup) : Q.PosDef ∧ formGap Q = gap (consA C.toAddSubgroup) := by
  obtain ⟨B, rows_eq, rfl⟩ := h
  have lat_eq : spannedLattice (fun i => integerPoint (B i)) = consA C.toAddSubgroup := by
    rw [consA, show preimage C.toAddSubgroup = .span ℤ (Set.range B.row) from rows_eq.symm, Submodule.map_span,
      ← Set.range_comp]
    rfl
  have indep : LinearIndependent ℝ fun i => integerPoint (B i) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
    rw [← Submodule.span_span_of_tower ℤ, ← spannedLattice, lat_eq]
    exact (linearSpan_consA _).ge
  have gram_eq : gram ℝ (fun i => integerPoint (B i)) = (ratM (B * Bᵀ)).map (↑) := by
    ext i j
    simp [gram_apply, inner_integerPoint, mul_apply, dotProduct]
  exact ⟨IsGram.posDef ⟨gram_eq, indep⟩, lat_eq ▸ formGap_eq indep gram_eq⟩

theorem IsConstructionA.posDef {p : ℕ} [NeZero p] {C : Submodule (ZMod p) (Fin n → ZMod p)}
    (h : IsConstructionA Q C.toAddSubgroup) : Q.PosDef := (posDef_and_formGap_constructionA h).1

/-- The gap of a Gram matrix of `C + pℤ^n` is the gap of Definition 42.5. -/
theorem formGap_constructionA {p : ℕ} [NeZero p] {C : Submodule (ZMod p) (Fin n → ZMod p)}
    (h : IsConstructionA Q C.toAddSubgroup) : formGap Q = gap (consA C.toAddSubgroup) :=
  (posDef_and_formGap_constructionA h).2

end

/-! ## The lattices `a Λ ⊥ a' Λ` -/

section
variable {F F' : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
  {m : ℕ} {b : Fin m → F} {v : Fin (m + m) → F'} {a a' low high : ℝ}

/-- `(v_i)` is a basis of `a L ⊥ a' L`, where `(b_i)` is a basis of `L` and `low ≤ a, a' ≤ high`. -/
@[sign] private structure IsDouble (b : Fin m → F) (v : Fin (m + m) → F') (a a' low high : ℝ) : Prop where
  indep : LinearIndependent ℝ b
  indep' : LinearIndependent ℝ v
  gram_eq : gram ℝ v = (fromBlocks (a ^ 2 • gram ℝ b) 0 0 (a' ^ 2 • gram ℝ b)).reindex finSumFinEquiv finSumFinEquiv
  pos : 0 < low
  left : a ∈ Set.Icc low high
  right : a' ∈ Set.Icc low high

private theorem IsDouble.dual (h : IsDouble b v a a' low high) :
    IsDouble (dualFamily b) (dualFamily v) a⁻¹ a'⁻¹ high⁻¹ low⁻¹ := by
  have a_pos := h.pos.trans_le h.left.1
  have a'_pos := h.pos.trans_le h.right.1
  have unit : IsUnit (gram ℝ b).det := (posDef_gram_of_linearIndependent h.indep).isUnit_det
  refine ⟨(isBasis_spannedLattice h.indep).dual.indep, (isBasis_spannedLattice h.indep').dual.indep, ?_,
    inv_pos.2 (a_pos.trans_le h.left.2), ⟨inv_anti₀ a_pos h.left.2, inv_anti₀ h.pos h.left.1⟩,
    inv_anti₀ a'_pos h.right.2, inv_anti₀ h.pos h.right.1⟩
  rw [gram_dualFamily h.indep', gram_dualFamily h.indep, h.gram_eq, inv_reindex]
  congr 1
  refine inv_eq_right_inv ?_
  simp [fromBlocks_multiply, smul_smul, mul_nonsing_inv _ unit, a_pos.ne', a'_pos.ne']

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ F']

private theorem IsDouble.nd_le (h : IsDouble b v a a' low high) (hm : 1 ≤ m) :
    normalizedDet (spannedLattice v) ≤ high * normalizedDet (spannedLattice b) := by
  have lattice : IsDiscreteLattice (spannedLattice b) := isLat_span h.indep
  have lattice' : IsDiscreteLattice (spannedLattice v) := isLat_span h.indep'
  have a_pos := h.pos.trans_le h.left.1
  have a'_pos := h.pos.trans_le h.right.1
  have nd_pos := lattice.nd_pos
  have pow_eq : (normalizedDet (spannedLattice b) ^ m) ^ 2 = (gram ℝ b).det := by
    rw [← covol_sq_span h.indep, ← spannedLattice, ← lattice.nd_pow, spannedLattice,
      (isBasis_spannedLattice h.indep).latticeRank_eq]
  refine le_of_pow_le_pow_left₀ (n := (m + m) * 2) (by omega) (mul_pos (a_pos.trans_le h.left.2) nd_pos).le ?_
  calc normalizedDet (spannedLattice v) ^ ((m + m) * 2) = (gram ℝ v).det := by
        rw [← covol_sq_span h.indep', ← spannedLattice, ← lattice'.nd_pow, spannedLattice,
          (isBasis_spannedLattice h.indep').latticeRank_eq, pow_mul]
    _ = (a ^ 2) ^ m * (normalizedDet (spannedLattice b) ^ m) ^ 2 *
      ((a' ^ 2) ^ m * (normalizedDet (spannedLattice b) ^ m) ^ 2) := by
        simp [h.gram_eq, det_fromBlocks_zero₂₁, pow_eq]
    _ ≤ (high ^ 2) ^ m * (normalizedDet (spannedLattice b) ^ m) ^ 2 *
      ((high ^ 2) ^ m * (normalizedDet (spannedLattice b) ^ m) ^ 2) := by
        gcongr
        exacts [h.left.2, h.right.2]
    _ = (high * normalizedDet (spannedLattice b)) ^ ((m + m) * 2) := by ring

private theorem IsDouble.le_lam (h : IsDouble b v a a' low high) (hm : 1 ≤ m) :
    low * successiveMinimum (spannedLattice b) 1 ≤ successiveMinimum (spannedLattice v) 1 := by
  have lattice' : IsDiscreteLattice (spannedLattice v) := isLat_span h.indep'
  rw [le_lam_one_iff lattice' (lattice'.one_le_rk_iff.1 (by
    rw [(isBasis_spannedLattice h.indep').latticeRank_eq]
    omega))]
  intro x hx x_ne
  obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  let part (f : Fin m → Fin m ⊕ Fin m) : F := ∑ i, z (finSumFinEquiv (f i)) • b i
  have part_mem (f) : part f ∈ spannedLattice b := (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨_, rfl⟩
  have norm_sq : ‖∑ i, z i • v i‖ ^ 2 = (a * ‖part .inl‖) ^ 2 + (a' * ‖part .inr‖) ^ 2 := by
    simp only [part, mul_pow, ← real_inner_self_eq_norm_sq, ← Int.cast_smul_eq_zsmul ℝ,
      ← star_dotProduct_gram_mulVec, h.gram_eq]
    simp [submatrix_mulVec_equiv, fromBlocks_mulVec, smul_mulVec, dotProduct, ← finSumFinEquiv.sum_comp,
      Finset.mul_sum, mul_left_comm, Function.comp_def]
  have long {c f} (hc : low ≤ c) (ne : part f ≠ 0) : (low * successiveMinimum (spannedLattice b) 1) ^ 2 ≤
      (c * ‖part f‖) ^ 2 := by
    have low_pos := h.pos
    have c_pos := low_pos.trans_le hc
    gcongr
    exact lam_one_le (part_mem f) ne
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq]
  by_cases left_zero : part .inl = 0
  · have right_ne : part .inr ≠ 0 := fun right_zero => x_ne (by simpa [left_zero, right_zero] using norm_sq)
    exact le_add_of_nonneg_of_le (sq_nonneg _) (long h.right.1 right_ne)
  · exact le_add_of_le_of_nonneg (long h.left.1 left_zero) (sq_nonneg _)

variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace F'] [BorelSpace F']

omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace F'] [BorelSpace F'] in
private theorem IsDouble.gh_div_lam_le (h : IsDouble b v a a' low high) (hm : 1 ≤ m) :
    gh (spannedLattice v) / successiveMinimum (spannedLattice v) 1 ≤
      6 * (high / low) * (gh (spannedLattice b) / successiveMinimum (spannedLattice b) 1) := by
  have lattice : IsDiscreteLattice (spannedLattice b) := isLat_span h.indep
  have lattice' : IsDiscreteLattice (spannedLattice v) := isLat_span h.indep'
  have rk_eq : latticeRank (spannedLattice b) = m := (isBasis_spannedLattice h.indep).latticeRank_eq
  have rk_eq' : latticeRank (spannedLattice v) = m + m := (isBasis_spannedLattice h.indep').latticeRank_eq
  have ne_bot := lattice.one_le_rk_iff.1 (hm.trans rk_eq.ge)
  have high_pos := (h.pos.trans_le h.left.1).trans_le h.left.2
  have le_gh := (gh_bounds lattice ne_bot).1
  have gh_le := (gh_bounds lattice' (lattice'.one_le_rk_iff.1 (by omega))).2
  rw [rk_eq] at le_gh
  rw [rk_eq'] at gh_le
  have root_le : √(m + m : ℕ) ≤ 2 * √m := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt m.cast_nonneg]
    num
  calc gh (spannedLattice v) / successiveMinimum (spannedLattice v) 1 ≤
    √(m + m : ℕ) / 2 * normalizedDet (spannedLattice v) / (low * successiveMinimum (spannedLattice b) 1) := by
        gcongr
        exact h.le_lam hm
    _ ≤ 2 * √m / 2 * (high * normalizedDet (spannedLattice b)) / (low * successiveMinimum (spannedLattice b) 1) := by
        gcongr
        exact h.nd_le hm
    _ = 6 * (high / low) * (√m / 6 * normalizedDet (spannedLattice b) / successiveMinimum (spannedLattice b) 1) := by
      field_simp
    _ ≤ _ := by gcongr

omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace F'] [BorelSpace F'] in
/-- [DvW22, Section 8.1]: the gap grows at most by a multiple of the ratio of the two scales. -/
private theorem IsDouble.gap_le (h : IsDouble b v a a' low high) (hm : 1 ≤ m) :
    gap (spannedLattice v) ≤ 6 * (high / low) * gap (spannedLattice b) := by
  have dual_lat {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {k} {u : Fin k → F}
      (hu : LinearIndependent ℝ u) : Euclid.dual (spannedLattice u) = spannedLattice (dualFamily u) := by
    exact (isBasis_spannedLattice hu).dual.spannedLattice_eq.symm
  have ratio_nonneg : 0 ≤ 6 * (high / low) := by
    have := (h.pos.trans_le h.left.1).trans_le h.left.2
    positivity
  rw [gap, gap, dual_lat h.indep, dual_lat h.indep', mul_max_of_nonneg _ _ ratio_nonneg]
  exact max_le_max (h.gh_div_lam_le hm) (inv_div_inv low high ▸ h.dual.gh_div_lam_le hm)

end

private theorem exists_basis {r : ℕ} {S : Matrix (Fin r) (Fin r) ℚ} (hS : S.PosDef) :
    ∃ b : Fin r → EuclideanSpace ℝ (Fin r), LinearIndependent ℝ b ∧ gram ℝ b = S.map (↑) :=
  ⟨_, (isGram_vecsOf hS).linearIndependent, (isGram_vecsOf hS).gram_eq⟩

private theorem formGap_twoScales_le {m a a' : ℕ} {S : Matrix (Fin m) (Fin m) ℚ} (hm : 1 ≤ m) (hS : S.PosDef)
    (ha : 1 ≤ a) (le : a ≤ a') :
    formGap ((twoScales S a a').reindex finSumFinEquiv finSumFinEquiv) ≤ 6 * a' * formGap S := by
  obtain ⟨b, hb, gram_b⟩ := exists_basis hS
  obtain ⟨v, hv, gram_v⟩ :=
    exists_basis ((posDef_twoScales hS ha (ha.trans le)).submatrix finSumFinEquiv.symm.injective)
  have double : IsDouble b v a a' 1 a' := by
    refine ⟨hb, hv, ?_, one_pos, ⟨mod_cast ha, mod_cast le⟩, mod_cast ha.trans le, le_rfl⟩
    rw [gram_v, gram_b, ← submatrix_map, reindex_apply]
    congr 1
    ext (i | i) (j | j) <;> simp [twoScales]
  simpa [formGap_eq hb gram_b, formGap_eq hv gram_v] using double.gap_le hm

/-- Section 31.4: the gaps of the two lattices are at most polynomial if this holds for `g` and the gap of `Λ`. -/
theorem formGap_scalePair (a : ℕ) : ∃ a' : ℕ, ∀ m (S : Matrix (Fin m) (Fin m) ℚ) g, 2 ≤ m → S.PosDef → 2 ≤ g →
    g ≤ m ^ a → formGap S ≤ m ^ a → ∀ b, formGap (scalePair S g b) ≤ (m + m) ^ a' := by
  refine ⟨3 * a + 2, fun m S g hm hS hg g_le gap_le b => ?_⟩
  have two_le : (2 : ℝ) ≤ m := mod_cast hm
  have bound {k k' : ℕ} (hk : 1 ≤ k) (le : k ≤ k') (small : k' ≤ 2 * (g * g)) :
      formGap ((twoScales S k k').reindex finSumFinEquiv finSumFinEquiv) ≤ (m + m) ^ (3 * a + 2) :=
    calc _ ≤ 6 * k' * formGap S := formGap_twoScales_le (by omega) hS hk le
      _ ≤ 6 * k' * m ^ a := by gcongr
      _ ≤ 6 * (2 * (m ^ a * m ^ a) : ℕ) * m ^ a := by
          gcongr
          exact small.trans (by gcongr)
      _ = m ^ (3 * a) * 12 := by
          push_cast
          ring
      _ ≤ (m + m) ^ (3 * a) * (m + m) ^ 2 := by gcongr <;> nlinarith
      _ = _ := (pow_add ..).symm
  fin_cases b
  · exact bound (by omega) g.le_succ (by nlinarith)
  · exact bound le_rfl (Nat.mul_pos (by omega) g.succ_pos) (by nlinarith)

/-! ## Families -/

/-- Integer matrices with entries below `2^(63 n)` and polynomial gap. -/
theorem isFamily_rat (R : Subring ℚ) {n : ℕ → ℕ} {G : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ}
    (mono : StrictMono n) (posDef : ∀ i, (ratM (G i)).PosDef) (short : ∀ i j k, |G i j k| < 2 ^ (63 * n i))
    (gap : ∃ a : ℕ, ∀ᶠ i in atTop, formGap (ratM (G i)) ≤ n i ^ a) : IsFamily R n fun i => ratM (G i) := by
  let Γ : Ctx := ⟨{i // 2 ≤ n i}, fun i => enc (UnaryNumber.mk (n i)), fun i => n i⟩
  have hn : PolyU Γ fun i => n i.1 := ⟨.inp, PBd.sz.leafCount_un⟩
  have entries : Small Γ (fun i => Matrix (Fin (n i.1)) (Fin (n i.1)) ℤ) fun i A => ∀ j k, |A j k| ≤ 2 ^ (63 * n i.1) :=
    .pi (.fin hn) (.pi (.fin hn) (.int_abs_le_two_pow ((PBd.const 63).mul .sz)))
  obtain ⟨_, bound, small⟩ := entries.bind (β := fun i : Γ.ι => Matrix (Fin (n i.1)) (Fin (n i.1)) ℚ)
    Poly.var.matrix_intCast.small
  obtain ⟨a, le⟩ := bound.exists_le_pow (·.2)
  refine ⟨mono, posDef, fun i j k => intCast_mem R _, ⟨a, (eventually_ge_atTop 2).mono fun i hi => ?_⟩, gap⟩
  exact (small ⟨i, hi.trans (mono.id_le i)⟩ _ ⟨G i, fun j k => (short i j k).le, rfl⟩).trans (le _)

private theorem formGap_one_le {n : ℕ} (hn : 1 ≤ n) : formGap (1 : Matrix (Fin n) (Fin n) ℚ) ≤ n ^ 1 := by
  refine (formGap_rotation hn ⟨1, isUnit_one, by simp⟩).2.trans ?_
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (mod_cast hn) (by norm_num)

/-- The conjectures speak of the lattices `ℤ^n`, … -/
theorem isFamily_one (R : Subring ℚ) : IsFamily R (· + 1) fun _ => 1 := by
  have cast_one (n) : ratM (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  simpa only [cast_one] using isFamily_rat R (G := fun i => (1 : Matrix (Fin (i + 1)) _ ℤ)) (strictMono_id.add_const 1)
    (fun _ => cast_one _ ▸ .one)
    (fun i j k => (show _ ≤ (1 : ℤ) by rw [one_apply]; split <;> simp).trans_lt (one_lt_pow₀ one_lt_two (by omega)))
    ⟨1, .of_forall fun i => cast_one _ ▸ formGap_one_le i.succ_pos⟩

/-- … and of `2ℤ^m ⊥ 3ℤ^m` and `ℤ^m ⊥ 6ℤ^m`. -/
theorem isFamily_scalePair (R : Subring ℚ) (b : Fin 2) :
    IsFamily R (fun i => (i + 1) + (i + 1)) fun i => scalePair (1 : Matrix (Fin (i + 1)) _ ℚ) 2 b := by
  let blocks (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ := fromBlocks (![4, 1] b • 1) 0 0 (![9, 36] b • 1)
  have cast_eq (m) : ratM ((blocks m).reindex finSumFinEquiv finSumFinEquiv) = scalePair 1 2 b := by
    refine congrArg (reindex finSumFinEquiv finSumFinEquiv) (?_ : ratM (blocks m) = _)
    ext (i | i) (j | j) <;> fin_cases b <;> norm_num [blocks, twoScales, one_apply, ofNat_apply]
  have entries (m) : ∀ i j, |blocks m i j| ≤ 36 := by
    rintro (i | i) (j | j) <;> fin_cases b <;> simp [blocks, one_apply, ofNat_apply, apply_ite abs] <;> split <;>
      norm_num
  obtain ⟨a, gap_le⟩ := formGap_scalePair 1
  simpa only [cast_eq] using isFamily_rat R (G := fun i => (blocks (i + 1)).reindex finSumFinEquiv finSumFinEquiv)
    (fun _ _ _ => by omega) (fun _ => cast_eq _ ▸ posDef_scalePair .one one_le_two b)
    (fun i j k => (entries ..).trans_lt (lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ one_le_two
      (show 6 ≤ _ by omega))))
    ⟨a, (eventually_ge_atTop 1).mono fun i hi => by
      simpa only [cast_eq, Nat.cast_add (i + 1)] using
        gap_le (i + 1) 1 2 (by omega) .one le_rfl (by simpa) (formGap_one_le i.succ_pos) b⟩

end QL.Iso

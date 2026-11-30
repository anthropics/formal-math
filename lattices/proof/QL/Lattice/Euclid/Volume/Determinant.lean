/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Volume.Covolume
public import QL.Lattice.Euclid.FullRank

/-! # Determinants under linear maps -/

public section

namespace QL.Euclid

open Module Matrix
open scoped Pointwise

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {Λ : Submodule ℤ E} {Λ' : Submodule ℤ F} {f : E →ₗ[ℝ] F} {a b c : ℝ}

/-- A map of norm at most `t`, injective on the span, multiplies the determinant by at most `t ^ rk`: the determinant is
the product of the Gram-Schmidt norms (P03, proof of Lemma B.3 (b)). -/
theorem IsDiscreteLattice.covol_linearImage_le_pow
    (h : IsDiscreteLattice Λ) (hf : Disjoint (linearSpan Λ) (LinearMap.ker f)) {t : ℝ}
    (hc : ∀ x ∈ linearSpan Λ, ‖f x‖ ≤ t * ‖x‖) : covolume (linearImage f Λ) ≤ t ^ latticeRank Λ * covolume Λ := by
  obtain ⟨b, hb⟩ := exists_isBasis h
  rw [hb.covol_eq, (hb.map hf).covol_eq, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  gcongr with i
  exact norm_gramSchmidtVector_map_le (fun x hx => hc x (hb.linearSpan_eq ▸ hx)) i

namespace BiLipschitz

section
variable (h : BiLipschitz a b Λ Λ')
include h

theorem covol_le : covolume Λ' ≤ b ^ latticeRank Λ * covolume Λ := by
  obtain ⟨hΛ, f, rfl, hf⟩ := h
  exact hΛ.covol_linearImage_le_pow hf.disjoint_ker hf.upper

/-- For `a = 1` (P04, proof of Lemma 2.4 (a)): the map does not decrease the determinant. -/
theorem le_covol : a ^ latticeRank Λ * covolume Λ ≤ covolume Λ' := by
  simpa [h.rk_eq, le_inv_mul_iff₀ (pow_pos h.pos.1 _)] using h.symm.covol_le

theorem nd_le (h0 : Λ ≠ ⊥) : normalizedDet Λ' ≤ b * normalizedDet Λ := by
  refine le_of_pow_le_pow_left₀ (h.1.rk_eq_zero_iff.not.2 h0) (mul_pos h.pos.2 h.1.nd_pos).le ?_
  rw [mul_pow, h.1.nd_pow, ← h.rk_eq, h.isLat.nd_pow, h.rk_eq]
  exact h.covol_le

theorem le_nd (h0 : Λ ≠ ⊥) : a * normalizedDet Λ ≤ normalizedDet Λ' :=
  (le_inv_mul_iff₀ h.pos.1).1 (h.symm.nd_le (h.ne_bot h0))

end

/-- (Scaling) -/
theorem covol_eq (h : BiLipschitz c c Λ Λ') : covolume Λ' = c ^ latticeRank Λ * covolume Λ :=
  h.covol_le.antisymm h.le_covol

theorem nd_eq (h : BiLipschitz c c Λ Λ') (h0 : Λ ≠ ⊥) : normalizedDet Λ' = c * normalizedDet Λ :=
  (h.nd_le h0).antisymm (h.le_nd h0)

end BiLipschitz

theorem Isometric.covol_eq (h : Isometric Λ Λ') : covolume Λ' = covolume Λ := by simpa using BiLipschitz.covol_eq h

theorem IsDiscreteLattice.covol_smul (h : IsDiscreteLattice Λ) (hc : 0 < c) :
    covolume (c • Λ) = c ^ latticeRank Λ * covolume Λ := (h.similar_smul hc).covol_eq

theorem IsDiscreteLattice.nd_smul (h : IsDiscreteLattice Λ) (h0 : Λ ≠ ⊥) (hc : 0 < c) :
    normalizedDet (c • Λ) = c * normalizedDet Λ := (h.similar_smul hc).nd_eq h0

theorem IsFullRankLattice.nd_pow_fin {n : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (h : IsFullRankLattice L) :
    normalizedDet L ^ n = covolume L := by
  simpa only [h.rk_eq_fin] using h.isLattice.nd_pow

theorem IsFullRankLattice.covol_smul_fin {n : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    (h : IsFullRankLattice L) (hc : 0 < c) :
    covolume (c • L) = c ^ n * covolume L := by
  rw [h.isLattice.covol_smul hc, h.rk_eq_fin]

/-- The determinant of the image through an orthonormal basis `e` of the span. -/
theorem IsDiscreteLattice.covol_linearImage_sq_gram (h : IsDiscreteLattice Λ)
    (hf : Disjoint (linearSpan Λ) (LinearMap.ker f)) {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ (linearSpan Λ)) :
    covolume (linearImage f Λ) ^ 2 = (gram ℝ fun i => f (e i)).det * covolume Λ ^ 2 := by
  let b : Basis ι ℤ Λ := (finBasis ℤ Λ).reindex
    (Fintype.equivOfCardEq
      (by rw [Fintype.card_fin, ← finrank_eq_card_basis e.toBasis, ← h.rk_eq_finrank_linearSpan, latticeRank]))
  let C : Matrix ι ι ℝ := of fun j i => e.repr ⟨b j, Submodule.subset_span (b j).2⟩ i
  have hb : C.comb (fun i => (e i : E)) = fun j => (b j : E) :=
    funext fun j => by simpa [C, comb_apply] using congrArg Subtype.val (e.sum_repr ⟨b j, _⟩)
  have unit : gram ℝ (fun i => (e i : E)) = 1 :=
    gram_eq_one_iff_orthonormal.2 (e.orthonormal.comp_linearIsometry (linearSpan Λ).subtypeₗᵢ)
  have source := det_gramOn_comb (innerₗ E) (fun i => (e i : E)) C
  have image := det_gramOn_comb (innerₗ F) (f ∘ fun i => (e i : E)) C
  rw [← funext (map_comb C _ f), hb] at image
  rw [hb, gramOn_innerₗ, gramOn_innerₗ, unit, det_one, mul_one] at source
  rw [((h.isBasis b).map hf).covol_sq, (h.isBasis b).covol_sq, source, mul_comm]
  exact image

/-- An invertible map multiplies the determinant of a lattice of full rank by the absolute value of its determinant. -/
theorem IsDiscreteLattice.covol_linearImage_equiv (h : IsDiscreteLattice Λ) (full : linearSpan Λ = ⊤) (e : E ≃ₗ[ℝ] E) :
    covolume (linearImage e.toLinearMap Λ) = |LinearMap.det e.toLinearMap| * covolume Λ := by
  have hd : Disjoint (linearSpan Λ) (LinearMap.ker e.toLinearMap) := by simp
  obtain ⟨b, hb⟩ := exists_isBasis h
  let B := Basis.mk hb.indep (full.symm.trans hb.linearSpan_eq).le
  have image : (fun j => e.toLinearMap (b j)) = (LinearMap.toMatrix B B e.toLinearMap)ᵀ.comb b := funext fun j => by
    simpa [B, LinearMap.toMatrix_apply, comb_apply] using (B.sum_repr (e (b j))).symm
  rw [← pow_left_inj₀ (h.isLat_linearImage hd).covol_pos.le (mul_nonneg (abs_nonneg _) h.covol_pos.le) two_ne_zero,
    (hb.map hd).covol_sq, mul_pow, hb.covol_sq, sq_abs, ← LinearMap.det_toMatrix B, image]
  exact (det_gramOn_comb (innerₗ E) b _).trans (by rw [det_transpose, gramOn_innerₗ])

end QL.Euclid

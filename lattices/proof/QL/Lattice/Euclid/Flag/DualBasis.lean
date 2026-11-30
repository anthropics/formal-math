/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Flag.Blocks
public import QL.Lattice.Euclid.Dual.Basic
import QL.Num.Round.Floor
import QL.Num.Rat.Denominator

/-! # Dual bases; the duality of sublattices and quotients through bases (P02 (2.1), P03 (1.1)) -/

public section

namespace QL.Euclid

open InnerProductSpace Submodule

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l : ℕ} {b : Fin k → F} {X X₁ : Submodule ℤ F}

/-- If a basis of `X₁` is extended, the dual vectors that belong to the new basis vectors are orthogonal to `X₁`. -/
theorem _root_.QL.IsBasis.dualFamily_mem_orthogonal {c : Fin l → F} (hb : IsBasis b X₁)
    (hc : IsBasis (Fin.append b c) X)
    (j : Fin l) : dualFamily (Fin.append b c) (.natAdd k j) ∈ (linearSpan X₁)ᗮ := by
  rw [← hb.spannedLattice_eq, spannedLattice, linearSpan, span_span_of_tower]
  refine (isOrtho_span.2 ?_).ge (mem_span_singleton_self _)
  rintro _ ⟨i, rfl⟩ _ rfl
  simpa [real_inner_comm, Fin.ext_iff, (i.2.trans_le (k.le_add_right j)).ne]
    using inner_dualFamily hc.indep (.natAdd k j) (.castAdd l i)

variable [FiniteDimensional ℝ F]

/-- P02 Fact 2.1 (g): `λ_1(X) ≥ 1 / max_j ‖b_j^*‖`. -/
theorem _root_.QL.IsBasis.exists_inv_dual_le (hb : IsBasis b X) (hk : 1 ≤ k) :
    ∃ j, ‖dualFamily b j‖⁻¹ ≤ successiveMinimum X 1 := by
  obtain ⟨x, hx, hx0, e⟩ := exists_shortest hb.isLat (hb.isLat.one_le_rk_iff.1 (hb.latticeRank_eq.symm ▸ hk))
  obtain ⟨z, rfl⟩ := mem_spannedLattice.1 (hb.spannedLattice_eq.ge hx)
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! h0
    exact hx0 (by simp [h0])
  have cauchy := abs_real_inner_le_norm (dualFamily b j) (∑ i, (z i : ℝ) • b i)
  simp only [inner_sum, real_inner_smul_right, inner_dualFamily hb.indep, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at cauchy
  refine ⟨j, e ▸ ?_⟩
  have one_le := (one_le_abs_intCast (K := ℝ) hj).trans cauchy
  exact (inv_le_iff_one_le_mul₀' (norm_pos_iff.2 (hb.dual.indep.ne_zero j))).2 one_le

/-- The first equality of P02 (2.1), with a basis of `X` that extends one of `X₁`. -/
theorem dual_along_eq (h : IsDiscreteLattice X) (hs : IsSaturated X₁ X) :
    dual (quotientLattice X₁ X) = dual X ⊓ (linearSpan X₁)ᗮ.restrictScalars ℤ := by
  obtain ⟨b, hb⟩ := exists_isBasis (h.mono hs.le)
  obtain ⟨q, hq⟩ := exists_isBasis (hs.isLat_along h)
  choose c hc e using fun i => hq.mem i
  have ha := (hb.append hs hc ((funext e : _ ∘ c = q) ▸ hq)).1
  have orth := hb.dualFamily_mem_orthogonal ha
  have last_eq_quot j : dualFamily (Fin.append b c) (.natAdd _ j) = dualFamily q j := by
    have m : dualFamily (Fin.append b c) (.natAdd _ j) ∈ span ℝ (Set.range q) :=
      (hq.linearSpan_eq.symm.trans (linearSpan_linearImage ..)).ge
        ⟨_, ha.linearSpan_eq.ge (LinearMap.BilinForm.dualFamily_mem _ _ _), starProjection_eq_self_iff.2 (orth j)⟩
    have i' i : ⟪dualFamily (Fin.append b c) (.natAdd _ j), q i⟫_ℝ = if i = j then 1 else 0 := by
      rw [← e i]
      refine (Submodule.inner_starProjection_of_mem (orth j) _).trans ?_
      rw [← Fin.append_right b c, inner_dualFamily ha.indep]
      simp
    refine (eq_sum_inner_smul_dualFamily hq.indep m).trans ?_
    simp [i']
  refine le_antisymm ?_ fun w hw => ?_
  · rw [← hq.dual.spannedLattice_eq]
    refine span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    exact last_eq_quot j ▸ ⟨ha.dual.mem _, orth j⟩
  · rw [eq_sum_inner_smul_dualFamily ha.indep (x := w) (ha.linearSpan_eq ▸ hw.1.1)]
    refine sum_mem (Fin.addCases (fun i _ => ?_) fun i _ => ?_)
    · rw [Fin.append_left, (mem_orthogonal' _ _).1 hw.2 _ (subset_span (hb.mem i)), zero_smul]
      exact zero_mem _
    · obtain ⟨z, hz⟩ := (mem_dual.1 hw.1).2 _ (ha.mem (.natAdd _ i))
      rw [hz, last_eq_quot, Int.cast_smul_eq_zsmul]
      exact smul_mem _ _ (hq.dual.mem i)

/-- PAPER. P04 Definition 3.1, part (a): `Λ_i^* = pr_(V_i)(K)`; the second equality of P02 (2.1). -/
theorem img_starProjection_dual (h : IsDiscreteLattice X) (hs : IsSaturated X₁ X) :
    linearImage ((linearSpan X₁).starProjection : F →ₗ[ℝ] F) (dual X) = dual X₁ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact mem_dual.2 ⟨starProjection_apply_mem _ _, fun y hy =>
      ((mem_dual.1 hw).2 y (hs.le hy)).imp fun z => (starProjection_inner_of_mem (subset_span hy) w).trans⟩
  · obtain ⟨b, hb⟩ := exists_isBasis (h.mono hs.le)
    obtain ⟨l, c, hc⟩ := hb.exists_append h hs
    rw [← hb.dual.spannedLattice_eq]
    refine span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    refine ⟨_, hc.dual.mem (.castAdd l j), ?_⟩
    have e i : ⟪(linearSpan X₁).starProjection (dualFamily (Fin.append b c) (.castAdd l j)), b i⟫_ℝ =
        if i = j then 1 else 0 := by
      rw [Submodule.starProjection_inner_of_mem (subset_span (hb.mem i)), ← Fin.append_left b c,
        inner_dualFamily hc.indep]
      simp
    refine (eq_sum_inner_smul_dualFamily hb.indep (hb.linearSpan_eq ▸ starProjection_apply_mem _ _)).trans ?_
    simp [e]

/-- PAPER. P02 (2.1); P03 (1.1); with the sentence on determinants after it. Also P04 Section 3.1, and, the second
clause, `K_i = pr_(V_i)(K)` in P04 Definition 3.1 (a). -/
theorem duality {W : Submodule ℤ F} (h : IsDiscreteLattice X) (hs : IsSaturated X₁ X) (hW : IsSaturated W (dual X)) :
    dual (quotientLattice X₁ X) = dual X ⊓ (linearSpan X₁)ᗮ.restrictScalars ℤ ∧
      linearImage ((linearSpan X₁).starProjection : F →ₗ[ℝ] F) (dual X) = dual X₁ ∧
      dual (X ⊓ (linearSpan W)ᗮ.restrictScalars ℤ) = quotientLattice W (dual X) ∧
      covolume (X ⊓ (linearSpan W)ᗮ.restrictScalars ℤ) = covolume X * covolume W := by
  have quotient : IsDiscreteLattice (quotientLattice W (dual X)) := hW.isLat_along h.isLat_dual
  have dual_quotient : dual (quotientLattice W (dual X)) = X ⊓ (linearSpan W)ᗮ.restrictScalars ℤ := by
    rw [dual_along_eq h.isLat_dual hW, h.dual_dual]
  refine ⟨dual_along_eq h hs, img_starProjection_dual h hs, by rw [← dual_quotient, quotient.dual_dual], ?_⟩
  have covol_quotient := quotient.covol_dual
  have covol_whole := h.covol_dual
  rw [hW.covol_eq_mul h.isLat_dual] at covol_whole
  rw [← dual_quotient]
  refine mul_right_cancel₀ quotient.covol_pos.ne' ?_
  rw [covol_quotient, ← covol_whole]
  ring

end QL.Euclid

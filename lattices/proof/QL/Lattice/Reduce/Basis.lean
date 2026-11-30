/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Basic
import QL.Lattice.Euclid.Sub.Quot
import QL.Lattice.Reduce.Gram.FullRank
import QL.LinAlg.Euclid.Numbers
public import PaperDetails.Common.Gram

/-! # Bases from independent vectors; bases of quotients -/

public section

namespace QL.Euclid

open InnerProductSpace (gramSchmidt)
open Submodule Matrix Finset

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {k : ℕ} {b : Fin k → F}
  {X X₁ : Submodule ℤ F}

/-- P02 Fact 2.1 (b); P03 Fact 1.1 (b), the existence. -/
theorem exists_isBasis_gramSchmidtVector_le (h : IsDiscreteLattice X) {u : Fin k → F} (hu : IsFull X u) :
    ∃ b : Fin k → F, IsBasis b X ∧ ∀ j, ‖gramSchmidt ℝ b j‖ ≤ ‖gramSchmidt ℝ u j‖ := by
  obtain rfl := hu.card
  obtain ⟨c, hc⟩ := exists_isBasis h
  obtain ⟨V, rfl⟩ := Matrix.exists_comb_eq fun i => hc.spannedLattice_eq.ge (hu.mem i)
  have hd := Matrix.det_ne_zero_of_linearIndependent_comb (hu.indep.restrict_scalars' ℤ)
  have hb := hc.comb (isUnit_det_basisOfFullRank (Matrix.gram ℝ c) hd)
  refine ⟨_, hb, fun j => le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  rw [← gsSq_gram, ← gsSq_gram, ← gramOn_innerₗ (Matrix.comb _ c), ← gramOn_innerₗ (V.comb c), gramOn_comb_int,
    gramOn_comb_int]
  exact gsSq_basisOfFullRank_le (Matrix.posDef_gram_of_linearIndependent hc.indep) hd j

/-- PAPER. P02 Lemma 2.2; P03 Lemma 1.2, without the computation (`LiftsQuotient`). -/
theorem _root_.QL.IsBasis.quotient (hb : IsBasis b X) (hs : IsSaturated X₁ X) :
    covolume (quotientLattice X₁ X) ≤ maxGramSchmidtNorm b ^ (latticeRank X - latticeRank X₁) ∧
    ∃ c : Fin (latticeRank X - latticeRank X₁) → F, IsBasis c (quotientLattice X₁ X) ∧
      maxGramSchmidtNorm c ≤ maxGramSchmidtNorm b := by
  let p : F →ₗ[ℝ] F := (linearSpan X₁)ᗮ.starProjection
  have h' := hs.isLat_along hb.isLat
  obtain ⟨m, e, indep, spans, same⟩ := exists_independent_subfamily (p ∘ b)
  have hm : m = latticeRank (quotientLattice X₁ X) := by
    rw [h'.rk_eq_finrank_linearSpan, quotientLattice, linearSpan_linearImage, hb.linearSpan_eq, map_span,
      ← Set.range_comp, ← spans, finrank_span_eq_card indep, Fintype.card_fin]
  have mem i : ((p ∘ b) ∘ e) i ∈ quotientLattice X₁ X := ⟨_, hb.mem (e i), rfl⟩
  have component j : gramSchmidt ℝ ((p ∘ b) ∘ e) j = projAlong (X₁ ∪ b '' Set.Iio (e j)) (b (e j)) :=
    (same j).trans (gramSchmidtVector_projAlong_comp ..)
  have low j : ‖gramSchmidt ℝ ((p ∘ b) ∘ e) j‖ ≤ maxGramSchmidtNorm b :=
    calc _ ≤ ‖projAlong (b '' Set.Iio (e j)) (b (e j))‖ :=
      component j ▸ norm_projAlong_anti (span_mono Set.subset_union_right) _
      _ ≤ maxGramSchmidtNorm b :=
        gramSchmidtVector_eq_projAlong b (e j) ▸ norm_gramSchmidtVector_le_maxGramSchmidtNorm b _
  have det : covolume (quotientLattice X₁ X) ≤ maxGramSchmidtNorm b ^ m :=
    calc _ ≤ ∏ j, ‖gramSchmidt ℝ ((p ∘ b) ∘ e) j‖ := IsFull.covol_le_prod_gramSchmidtVector ⟨indep, mem, hm⟩ h'
      _ ≤ ∏ _j : Fin m, maxGramSchmidtNorm b := prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => low j
      _ = maxGramSchmidtNorm b ^ m := by simp
  obtain ⟨c, hc, le⟩ := exists_isBasis_gramSchmidtVector_le h' ⟨indep, mem, hm⟩
  obtain rfl : m = latticeRank X - latticeRank X₁ := by have := hs.rk_along_add hb.isLat; omega
  exact ⟨det, c, hc, maxGramSchmidtNorm_le (maxGramSchmidtNorm_nonneg b) fun j => (le j).trans (low j)⟩

end QL.Euclid

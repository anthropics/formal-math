/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Form
import QL.Gauss.Form.Transference
import QL.Lattice.Euclid.Minkowski

/-! # Banaszczyk's transference theorem -/

public section

namespace QL.Euclid

open Module Matrix

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X : Submodule ℤ F}

/-- Banaszczyk's transference theorem `λ_1(X) λ_s(X*) ≤ s` for a lattice of rank `s ≥ 1` (Ban93, Theorem 2.1, as stated
in Reg09, Lemma 2.3). -/
theorem transference (h : IsDiscreteLattice X) (h0 : X ≠ ⊥) :
    successiveMinimum X 1 * successiveMinimum (dual X) (latticeRank X) ≤ latticeRank X := by
  obtain ⟨b, hb⟩ := exists_isBasis h
  obtain ⟨⟨x, hx, e⟩, hm⟩ := isLeast_lam_one h h0
  have hl : 0 < successiveMinimum X 1 := e ▸ norm_pos_iff.2 hx.2
  have point {Y} {b : Fin (latticeRank X) → F} (hb : IsBasis b Y) (z) : ∑ i, (z i : ℝ) • b i = hb.point z := by
    rw [hb.coe_point, latticePoint_eq_sum_cast ℝ]
  obtain ⟨W, hW, hq⟩ := exists_short_dual hb.posDef_gram hl fun z hz => by
    rw [quad_gram]
    refine pow_le_pow_left₀ hl.le (hm ⟨_, ⟨point hb z ▸ (hb.point z).2, fun e => hz (funext fun i => ?_)⟩, rfl⟩) 2
    exact Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 hb.indep _ e i)
  let y i := ∑ j, (W i j : ℝ) • dualFamily b j
  have hy : LinearIndependent ℝ y := linearIndependent_of_det_gram_ne_zero (by
    rw [show (gram ℝ y).det = _ from det_gramOn_comb (innerₗ F) (dualFamily b) (W.map (↑)), ← Int.cast_det]
    exact mul_ne_zero (pow_ne_zero 2 (Int.cast_ne_zero.2 hW)) hb.dual.posDef_gram.det_pos.ne')
  rw [← le_div_iff₀' hl]
  refine (isLeast_lam h.isLat_dual (Nat.one_le_iff_ne_zero.2 (h.rk_eq_zero_iff.not.2 h0)) h.rk_dual.ge).2 ?_
  refine le_trans (le_of_eq ?_) (Submodule.finrank_mono (Submodule.span_mono (?_ : Set.range y ⊆ _)))
  · rw [finrank_span_eq_card hy, Fintype.card_fin]
  · rintro _ ⟨i, rfl⟩
    refine ⟨Set.mem_of_eq_of_mem (point hb.dual (W i)) (hb.dual.point (W i)).2, ?_⟩
    have := hq i
    rw [← gram_dualFamily hb.indep, quad_gram, ← mul_pow, Fintype.card_fin] at this
    exact (le_div_iff₀' hl).2 (le_of_sq_le_sq this (by positivity))

theorem lam_mul_lam_one_dual_le (h : IsDiscreteLattice X) :
    successiveMinimum X (latticeRank X) * successiveMinimum (dual X) 1 ≤ latticeRank X := by
  rcases eq_or_ne X ⊥ with rfl | h0
  · simp [h.rk_eq_zero_iff.2 rfl]
  simpa only [h.dual_dual, h.rk_dual, mul_comm] using transference h.isLat_dual (h.dual_ne_bot h0)

/-- PAPER. P02 Fact 2.1 (e); P03 Fact 1.1 (d): Minkowski's first theorem and transference. -/
theorem minkowski_transference (h : IsDiscreteLattice X) (h1 : 1 ≤ latticeRank X) :
    successiveMinimum X 1 ≤ √(latticeRank X) * normalizedDet X ∧
    1 ≤ successiveMinimum (dual X) 1 * successiveMinimum X (latticeRank X) ∧
      successiveMinimum (dual X) 1 * successiveMinimum X (latticeRank X) ≤ latticeRank X := by
  refine ⟨lam_one_le_sqrt_mul_nd h, ?_, mul_comm (successiveMinimum X _) _ ▸ lam_mul_lam_one_dual_le h⟩
  exact mul_comm (successiveMinimum X _) _ ▸ one_le_lam_mul_lam_dual h le_rfl h1 (latticeRank X).lt_succ_self

end QL.Euclid

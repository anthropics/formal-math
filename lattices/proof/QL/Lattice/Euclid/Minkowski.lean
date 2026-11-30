/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Short.Minima
public import QL.Lattice.Euclid.Dual.Basic
import QL.Lattice.Euclid.Volume.Fundamental
import QL.Lattice.Euclid.Section
public import PaperDetails.Common.Orthogonal

/-! # Minkowski's first theorem; minima, determinants and duals -/

public section

namespace QL.Euclid

open Module Submodule Set MeasureTheory
open scoped RealInnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X : Submodule ℤ F} {i j : ℕ}

section
variable [MeasurableSpace F] [BorelSpace F] [DiscreteTopology X]

/-- The translates of a set of diameter below `λ₁` are disjoint. -/
theorem volume_le_covol_of_norm_sub_lt {A : Set (linearSpan X)} (hA : MeasurableSet A)
    (small : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ < successiveMinimum X 1) : volume A ≤ .ofReal (covolume X) := by
  rw [(isometric_cut (W := X) le_rfl).covol_eq]
  exact volume_le_covol hA fun x hx v hv hvx =>
    Subtype.ext (eq_zero_of_norm_lt_lam hv (by simpa using small _ hvx x hx))

/-- Minkowski's first theorem, for the ball. -/
theorem volume_ball_lam_le_covol :
    volume (Metric.ball (0 : linearSpan X) (successiveMinimum X 1 / 2)) ≤ .ofReal (covolume X) :=
  volume_le_covol_of_norm_sub_lt measurableSet_ball fun x hx y hy => (norm_sub_le x y).trans_lt
    ((add_lt_add (mem_ball_zero_iff.1 hx) (mem_ball_zero_iff.1 hy)).trans_eq (add_halves _))

end

/-- Minkowski's first theorem, for the cube: P02 Fact 2.1 (e); P03 Fact 1.1 (d). -/
theorem lam_one_le_sqrt_mul_nd (h : IsDiscreteLattice X) :
    successiveMinimum X 1 ≤ √(latticeRank X) * normalizedDet X := by
  rcases (latticeRank X).eq_zero_or_pos with h0 | h1
  · exact (lam_of_rk_lt h (by omega)).trans_le (by positivity)
  borelize F
  have root : 0 < √(latticeRank X) := by positivity
  set a := successiveMinimum X 1 / √(latticeRank X)
  have side : 0 < a := div_pos (lam_pos h le_rfl h1) root
  let e := h.orthonormalBasis
  have coords := (PiLp.volume_preserving_ofLp _).comp e.measurePreserving_repr
  have cube : MeasurableSet (univ.pi fun _ : Fin (latticeRank X) => Ico 0 a) := .univ_pi fun _ => measurableSet_Ico
  have packing := volume_le_covol_of_norm_sub_lt (X := X) (coords.measurable cube) fun x hx y hy => by
    rw [← e.repr.norm_map, ← mul_div_cancel₀ (successiveMinimum X 1) root.ne', EuclideanSpace.norm_eq,
      Real.sqrt_lt' (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    refine (Finset.sum_lt_sum_of_nonempty ⟨⟨0, h1⟩, Finset.mem_univ _⟩ (g := fun _ => a ^ 2) fun i _ => ?_).trans_eq
      (by simp [a])
    have : |e.repr x i - e.repr y i| < a := abs_sub_lt_of_nonneg_of_lt (hx i trivial).1 (hx i trivial).2
      (hy i trivial).1 (hy i trivial).2
    rw [map_sub]
    exact pow_lt_pow_left₀ this (abs_nonneg _) two_ne_zero
  rw [coords.measure_preimage cube.nullMeasurableSet, Real.volume_pi_Ico, Finset.prod_const, Finset.card_fin, sub_zero,
    ← ENNReal.ofReal_pow side.le, ENNReal.ofReal_le_ofReal_iff h.covol_pos.le,
    ← h.le_nd_iff (h.one_le_rk_iff.1 h1) side.le] at packing
  exact (div_le_iff₀' root).1 packing

/-- Minkowski's first theorem, applied to a sublattice. -/
theorem lam_one_le_sqrt_mul_nd_of_le (h : IsDiscreteLattice X) {W : Submodule ℤ F} (hW : W ≤ X) (h0 : W ≠ ⊥) :
    successiveMinimum X 1 ≤ √(latticeRank X) * normalizedDet W := by
  have sub := h.mono hW
  calc successiveMinimum X 1 ≤ successiveMinimum W 1 := lam_anti h hW (sub.one_le_rk h0)
    _ ≤ √(latticeRank W) * normalizedDet W := lam_one_le_sqrt_mul_nd sub
    _ ≤ √(latticeRank X) * normalizedDet W := by
      gcongr
      exact h.rk_mono hW

/-- PAPER. P02 Section 12.3: `nd X ≤ λ_k(X)` for a lattice of rank `k`. -/
theorem nd_le_lam {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X : Submodule ℤ F}
    (h : IsDiscreteLattice X) (h0 : X ≠ ⊥) : normalizedDet X ≤ successiveMinimum X (latticeRank X) :=
  have ⟨_, hu, norm_eq⟩ := exists_isFull_lam h
  (hu.nd_le_maxGramSchmidtNorm h (h.one_le_rk_iff.2 h0)).trans
    (maxGramSchmidtNorm_le_of_norm_le (lam_nonneg ..) fun i => (norm_eq i).trans_le (lam_mono h i.2 le_rfl))

/-- Transference, the lower bound. -/
theorem one_le_lam_mul_lam_dual (h : IsDiscreteLattice X) (hi : i ≤ latticeRank X) (hj : j ≤ latticeRank X)
    (lt : latticeRank X < i + j) :
    1 ≤ successiveMinimum X i * successiveMinimum (dual X) j := by
  obtain ⟨v, hv, short⟩ := (lam_le_iff_exists h (by omega) hi).1 le_rfl
  obtain ⟨mv, lv⟩ := forall_and.1 short
  obtain ⟨w, hw, short⟩ := (lam_le_iff_exists h.isLat_dual (by omega) (hj.trans h.rk_dual.ge)).1 le_rfl
  obtain ⟨mw, lw⟩ := forall_and.1 short
  by_contra! H
  have orth (k l) : ⟪w l, v k⟫ = 0 := by
    obtain ⟨z, hz⟩ := (mem_dual.1 (mw l)).2 _ (mv k)
    have := (abs_real_inner_le_norm (w l) (v k)).trans_lt
      ((mul_le_mul (lw l) (lv k) (norm_nonneg _) (lam_nonneg ..)).trans_lt (mul_comm (successiveMinimum X i) _ ▸ H))
    rw [hz] at this ⊢
    exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  have li := hw.sum_type hv (isOrtho_span.2 (by rintro _ ⟨l, rfl⟩ _ ⟨k, rfl⟩; exact orth k l)).disjoint
  have := (finrank_span_eq_card li).ge.trans (Submodule.finrank_mono (t := linearSpan X) (span_le.2 (range_subset_iff.2
    (Sum.rec (fun l => (mw l).1) fun k => subset_span (mv k)))))
  rw [← h.rk_eq_finrank_linearSpan, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
  omega

end QL.Euclid

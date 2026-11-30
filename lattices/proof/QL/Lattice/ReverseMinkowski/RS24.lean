/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Smooth
import QL.Lattice.Filtration.NdMax
public import QL.Lattice.ReverseMinkowski.Bound

/-! # The reverse Minkowski theorem of Regev and Stephens-Davidowitz [RS24]

The form that the papers cite, with `t = 10 (log n + 2)` for the rank `n`. [RS24, Theorem 1.2] is derived from the
form with `t² = 130 log (n + 1)`, `ReverseMinkowski.gaussianMass_le`, which is proved as in [LRR26], and the other
statements from it as in [RS24]. -/

public section

namespace QL.RS24

open Euclid Real

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X : Submodule ℤ F}

/-- `ReverseMinkowski.gaussianMass_le` for the lattice `l⁻¹ X`. -/
theorem rhoSet_div_le (h : IsDiscreteLattice X) (h0 : X ≠ ⊥) {l t : ℝ} (hl : 0 < l) (ht : 0 < t)
    (hX : ENNReal.ofReal l ≤ extendedMinNormalizedDet X) (wide : 130 * log (latticeRank X + 1) ≤ t ^ 2) :
    gaussianMass (l / t) (X : Set F) ≤ 3 / 2 := by
  have scale (x) (_ : x ∈ linearSpan X) : ‖LinearMap.lsmul ℝ F l⁻¹ x‖ = l⁻¹ * ‖x‖ := by simp [norm_smul, hl.le]
  have similar := h.similar_linearImage (inv_pos.2 hl) scale
  have hL := similar.isLat
  have hrk := similar.rk_eq
  have one_le : 1 ≤ minNormalizedDet (linearImage (LinearMap.lsmul ℝ F l⁻¹) X) := by
    rwa [similar.minNormalizedDet_eq, one_le_inv_mul₀ hl, ← ENNReal.ofReal_le_ofReal_iff
      (minNormalizedDet_nonneg X),
      ofReal_minNormalizedDet h0]
  have key := ReverseMinkowski.gaussianMass_le hL
    (fun W hW => (one_le_pow₀ one_le).trans (hL.minNormalizedDet_pow_le hW)) ht (by rwa [hrk])
  have hi := smul_right_injective F (inv_pos.2 hl).ne'
  refine le_of_eq_of_le ?_ key
  refine .trans (tsum_congr fun y => ?_) (tsum_image (gaussianWeight (1 / t)) hi.injOn).symm
  rw [gaussianWeight, gaussianWeight, norm_smul, norm_inv, norm_of_nonneg hl.le]
  congr 1
  field_simp

/-- The number `t²` of [RS24, Theorem 1.2] is at least that of `ReverseMinkowski.gaussianMass_le`. -/
private theorem mul_log_le {n : ℕ} (hn : 1 ≤ n) : 130 * log (n + 1) ≤ (10 * (log n + 2)) ^ 2 := by
  have : log (n + 1) ≤ log n + 1 := by logs
  nlinarith [log_natCast_nonneg n]

/-- PAPER. P01 Fact 12.3, [RS24, Theorem 1.2]; derived from `ReverseMinkowski.gaussianMass_le`. -/
theorem reverse_minkowski (h : IsDiscreteLattice X) (h0 : X ≠ ⊥) {l : ℝ} (hl : 0 < l)
    (hX : ENNReal.ofReal l ≤ extendedMinNormalizedDet X) :
    gaussianMass (l / (10 * (log (latticeRank X) + 2))) (X : Set F) ≤ 3 / 2 :=
  rhoSet_div_le h h0 hl (by positivity) hX (mul_log_le (h.one_le_rk h0))

/-- PAPER. [RS24, (1)], the second inequality: Theorem 1.2 for the dual lattice, scaled. -/
theorem eta_le_mul_etaDet (h : IsDiscreteLattice X) (h0 : X ≠ ⊥) :
    smoothingParameter (1 / 2) X ≤ 10 * (log (latticeRank X) + 2) * determinantSmoothing X := by
  have dual_ne := h.dual_ne_bot h0
  have width_pos : 0 < 10 * (log (latticeRank X) + 2) * determinantSmoothing X :=
    mul_pos (by positivity) (h.etaDet_pos h0)
  have reverse := reverse_minkowski h.isLat_dual dual_ne
    (h.isLat_dual.minNormalizedDet_pos dual_ne) (ofReal_minNormalizedDet dual_ne).le
  refine eta_le_of_flatness_le width_pos ?_
  rw [flatness_eq_sub_one h width_pos, h.etaDet_eq_inv, mul_one_div, inv_div, ← h.rk_dual]
  linarith

/-- From the bound `3/2` at the width `l / t` to narrower widths, if all nonzero vectors have norm at least `l`. -/
theorem gaussianMass_diff_le (h : IsDiscreteLattice X) {l s t : ℝ} (hl : 0 < l) (long : ∀ y ∈ X, y ≠ 0 → l ≤ ‖y‖)
    (ht : 0 < t) (mass : gaussianMass (l / t) (X : Set F) ≤ 3 / 2) (hs : 0 < s) (le : s ≤ l / t) :
    gaussianMass s ((X : Set F) \ {0}) ≤ exp (-π * (l ^ 2 / s ^ 2 - t ^ 2)) / 2 := by
  have narrower := gaussianMass_le_exp_mul h hs le (Set.sdiff_subset (t := {0})) hl.le fun y hy => long y hy.1 hy.2
  rw [show l ^ 2 / (l / t) ^ 2 = t ^ 2 by field, gaussianMass_diff_zero h (div_pos hl ht)] at narrower
  rw [div_eq_mul_inv _ 2]
  exact narrower.trans (mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le)

/-- PAPER. [RS24, Theorem 1.3, item 1] for the lattice `l⁻¹ X`, as P03 Remark 10.5 applies it. -/
theorem rhoSet_le_of_le_ndMin (h : IsDiscreteLattice X) (h0 : X ≠ ⊥) {l s : ℝ} (hl : 0 < l)
    (hX : ENNReal.ofReal l ≤ extendedMinNormalizedDet X) (hs : 0 < s) (le : s ≤ l / (10 * (log (latticeRank X) + 2))) :
    gaussianMass s ((X : Set F) \ {0}) ≤ exp (-π * (l ^ 2 / s ^ 2 - (10 * (log (latticeRank X) + 2)) ^ 2)) / 2 :=
  gaussianMass_diff_le h hl (fun _ hy ne => (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1
    (hX.trans (ndMin_le_norm hy ne)))
    (by positivity) (reverse_minkowski h h0 hl hX) hs le

/-- PAPER. [RS24, Theorem 1.3, item 1], which P03 Remark 10.5 cites, in the cited form. -/
theorem rhoSet_le_one_add (h : IsDiscreteLattice X) (h0 : X ≠ ⊥) (stable : ∀ W ≤ X, 1 ≤ covolume W) {s : ℝ} (hs : 0 < s)
    (le : s ≤ 1 / (10 * (log (latticeRank X) + 2))) :
    gaussianMass s (X : Set F) ≤ 1 + exp (-π * (1 / s ^ 2 - (10 * (log (latticeRank X) + 2)) ^ 2)) / 2 := by
  have one_le : ENNReal.ofReal 1 ≤ extendedMinNormalizedDet X := le_iInf₂ fun W hW =>
    ENNReal.ofReal_le_ofReal (one_le_rpow (stable W hW.1) (by positivity))
  have nonzero := rhoSet_le_of_le_ndMin h h0 one_pos one_le hs le
  rw [gaussianMass_diff_zero h hs, one_pow] at nonzero
  linarith

end QL.RS24

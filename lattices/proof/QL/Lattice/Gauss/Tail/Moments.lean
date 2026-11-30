/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Law.Basic
import QL.Gauss.Family.Sum
import QL.Lattice.Gauss.Law.Integer
import QL.Num.Logs.Basic

/-! # Second moments of discrete Gaussians on a lattice -/

public section

namespace QL

open Euclid Real Submodule

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L : Submodule ℤ F} {s : ℝ}

/-- The second moment about the center, from the masses for the widths `s` and `√2 s`. -/
theorem mul_ex_norm_sq_le_log (h : IsDiscreteLattice L) (hs : 0 < s) (c : F) :
    ((cosetLaw L s c).HasEx fun x => ‖x‖ ^ 2) ∧
      π / (2 * s ^ 2) * (cosetLaw L s c).expectation (fun x => ‖x‖ ^ 2) ≤
        log (√2 ^ latticeRank L * (gaussianMass s (L : Set F) / rhoCoset s L c)) := by
  have wide_pos : 0 < √2 * s := by positivity
  have finite : (cosetLaw L s c).HasEx fun x => ‖x‖ ^ 2 := Mild.summable_cosetLaw h hs (by fun_prop) c
  have half (x : F) : ‖x‖ ^ 2 / s ^ 2 - ‖x‖ ^ 2 / (√2 * s) ^ 2 = ‖x‖ ^ 2 / (2 * s ^ 2) := by
    rw [mul_pow, sq_sqrt zero_le_two]
    ring
  have jensen := mul_ex_sub_le_log (summable_rho h hs c) (summable_rho h wide_pos c)
    (by simpa only [half, cosetLaw, latticeGaussian, sub_neg_eq_add, PMF.HasEx.map_iff] using
      finite.div_const (2 * s ^ 2))
  refine ⟨finite, le_of_eq_of_le ?_ (jensen.trans (log_le_log
    (div_pos (rhoCoset_pos h wide_pos c) (rhoCoset_pos h hs c)) ?_))⟩
  · simp only [half, cosetLaw, latticeGaussian, sub_neg_eq_add, PMF.ex_map_eq, PMF.ex_div_const]
    ring
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (rhoCoset_mul_le h hs (one_le_sqrt.2 one_le_two) c) (rhoCoset_pos h hs c).le

/-- The derivative with respect to the width. -/
private theorem hasDerivAt_rhoCoset_width (h : IsDiscreteLattice L) (hs : 0 < s) (c : F) :
    HasDerivAt (fun s => rhoCoset s L c)
    (2 * π / s ^ 3 * ∑' y : L, gaussianWeight s (y + c) * ‖(y : F) + c‖ ^ 2) s := by
  have slope (y : F) : HasDerivAt (fun s : ℝ => ‖y + c‖ ^ 2 / s ^ 2) (-2 / s ^ 3 * ‖y + c‖ ^ 2) s :=
    ((hasDerivAt_const s _).fun_div (hasDerivAt_pow 2 s) (by positivity)).congr_deriv (by simp [field])
  have termwise := (GaussFamily.width contDiffAt_id contDiffAt_const hs.ne').hasDerivAt_tsum h.gaussPoints slope
    (.const (1 : ℝ))
  simp only [smul_eq_mul, mul_one, mul_left_comm _ (-2 / s ^ 3), tsum_mul_left, id] at termwise
  exact termwise.congr_deriv (by simp only [gaussianWeight]; ring)

/-- `ρ_s(L) / s^r` does not increase, so that its derivative is nonpositive (for `ℤ`: Remark 12.12 of paper 1). -/
theorem tsum_gaussianWeight_mul_norm_sq_le (h : IsDiscreteLattice L) (hs : 0 < s) :
    ∑' y : L, gaussianWeight s (y : F) * ‖(y : F)‖ ^ 2 ≤
      latticeRank L * s ^ 2 / (2 * π) * gaussianMass s (L : Set F) := by
  have anti : AntitoneOn (fun s => log (rhoCoset s L 0) - latticeRank L * log s) (Set.Ioi 0) :=
    fun a ha b hb le => by
    simp only [rhoCoset_zero]
    logs [gaussianMass_div_pow_anti h ha le, gaussianMass_pos h ha, gaussianMass_pos h hb, (ha : 0 < a), (hb : 0 < b)]
  have deriv := ((hasDerivAt_rhoCoset_width h hs 0).log (rhoCoset_pos h hs 0).ne').sub
    ((hasDerivAt_log hs.ne').const_mul (latticeRank L : ℝ))
  have := deriv.hasDerivWithinAt.nonpos_of_antitoneOn (uniqueDiffOn_Ioi 0 s hs).accPt anti
  rw [sub_nonpos, div_le_iff₀ (rhoCoset_pos h hs 0), ← le_div_iff₀' (by positivity), rhoCoset_zero] at this
  simpa only [add_zero] using this.trans_eq (by field_simp)

/-- `𝔼 x² ≤ s²/(2π)` for `x ∼ D_{ℤ,s}`. -/
theorem hasSum_integerGaussian_sq (hs : 0 < s) :
    ∃ m ≤ s ^ 2 / (2 * π), HasSum (fun z : ℤ => (integerGaussian s).real z * z ^ 2) m := by
  have h := isLat_span_singleton (one_ne_zero' ℝ)
  have sum := ((by fun_prop : Mild fun x : ℝ => ‖x‖ ^ 2).summable h hs).hasSum.div_const (intMass s 0)
  have le := tsum_gaussianWeight_mul_norm_sq_le h hs
  rw [latticeRank_span_singleton one_ne_zero, gaussianMass_span_singleton one_ne_zero, norm_one, div_one, Nat.cast_one,
    one_mul,
    ← div_le_iff₀ (intMass_pos hs 0)] at le
  refine ⟨_, le, ?_⟩
  convert (LinearEquiv.toSpanNonzeroSingleton ℤ ℝ 1 one_ne_zero).toEquiv.hasSum_iff.2 sum using 2 with z
  simp [integerGaussian_real hs, gaussianWeight, div_mul_eq_mul_div]

end QL

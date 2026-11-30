/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Weight.TailFn
public import QL.Lattice.Gauss.Law.Basic

/-! # Banaszczyk's tail bounds for lattices -/

public section

namespace QL

open Euclid Module Real MeasureTheory
open scoped InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L : Submodule ℤ F}
  {s t : ℝ} {n : ℕ}

/-- P02 Fact 2.3 (b), discrete [Ban93, Lemma 1.5]. -/
theorem gaussianWeight_tail (h : IsDiscreteLattice L) (hs : 0 < s) (hr : latticeRank L ≤ n)
    (ht : (√(2 * π))⁻¹ ≤ t) (c : F) :
    ∑' y : L, {x | t * √n * s ≤ ‖x‖}.indicator (gaussianWeight s) (y + c) ≤
      tailFn t ^ n * gaussianMass s (L : Set F) := by
  have ha := one_le_mul_sqrt ht
  have hs' : 0 < t * √(2 * π) * s := by positivity
  calc _ ≤ ∑' y : L, exp (1 / 2 - π * t ^ 2) ^ n * gaussianWeight (t * √(2 * π) * s) ((y : F) + c) :=
        (summable_indicator_gaussianWeight h hs c _).tsum_le_tsum (fun _ => indicator_gaussianWeight_le hs ht _)
          ((summable_rho h hs' c).mul_left _)
    _ ≤ exp (1 / 2 - π * t ^ 2) ^ n * ((t * √(2 * π)) ^ n * gaussianMass s (L : Set F)) := by
        rw [tsum_mul_left]
        gcongr
        exact (rhoCoset_mul_le h hs ha c).trans (by gcongr)
    _ = _ := by rw [tailFn_eq, mul_pow]; ring

/-- P03 Fact 1.5 (b): cosets. -/
theorem gaussianMass_tail (h : IsDiscreteLattice L) (hs : 0 < s) (hr : latticeRank L ≤ n) (ht : (√(2 * π))⁻¹ ≤ t)
    (c : F) :
    gaussianMass s {x | x - c ∈ L ∧ t * √n * s ≤ ‖x‖} ≤ tailFn t ^ n * gaussianMass s (L : Set F) :=
  (tsum_indicator_gaussianWeight s c _).ge.trans (gaussianWeight_tail h hs hr ht c)

theorem pr_cosetLaw_norm_tail (h : IsDiscreteLattice L) (hs : 0 < s) (hr : latticeRank L ≤ n)
    (ht : (√(2 * π))⁻¹ ≤ t) (c : F) :
    (cosetLaw L s c).prob {x | t * √n * s ≤ ‖x‖} ≤ gaussianMass s (L : Set F) / rhoCoset s L c * tailFn t ^ n := by
  rw [pr_cosetLaw h hs, div_mul_eq_mul_div, mul_comm (gaussianMass ..)]
  exact div_le_div_of_nonneg_right (gaussianWeight_tail h hs hr ht c) (rhoCoset_nonneg ..)

theorem pr_cosetLaw_zero_norm_tail (h : IsDiscreteLattice L) (hs : 0 < s) (hr : latticeRank L ≤ n)
    (ht : (√(2 * π))⁻¹ ≤ t) :
    (cosetLaw L s 0).prob {x | t * √n * s ≤ ‖x‖} ≤ tailFn t ^ n := by
  simpa [(gaussianMass_pos h hs).ne'] using pr_cosetLaw_norm_tail h hs hr ht 0

theorem pr_latticeGaussian_norm_tail (h : IsDiscreteLattice L) (hs : 0 < s) (hr : latticeRank L ≤ n)
    (ht : (√(2 * π))⁻¹ ≤ t) :
    (latticeGaussian L s 0).prob {y | t * √n * s ≤ ‖(y : F)‖} ≤ tailFn t ^ n := by
  simpa [cosetLaw_zero] using! pr_cosetLaw_zero_norm_tail h hs hr ht

/-! ### The tail bounds at `t = 1`, for any base `a ≥ 0.18` -/

theorem pr_latticeGaussian_tail_one (h : IsDiscreteLattice L) (hs : 0 < s) (hr : latticeRank L ≤ n) {a : ℝ}
    (ha : 0.18 ≤ a := by norm_num) : (latticeGaussian L s 0).prob {y | √n * s ≤ ‖(y : F)‖} ≤ a ^ n := by
  simpa only [one_mul] using
    (pr_latticeGaussian_norm_tail h hs hr inv_sqrt_two_pi_le_one).trans (tailFn_one_pow_le n (by linarith))

/-- If the nonzero points have mass at most `δ ρ(L)`, they have mass at most `δ / (1 - δ)`. -/
theorem gaussianMass_diff_le_div (h : IsDiscreteLattice L) (hs : 0 < s) {δ : ℝ} (h1 : δ < 1)
    (le : gaussianMass s ((L : Set F) \ {0}) ≤ δ * gaussianMass s (L : Set F)) :
    gaussianMass s ((L : Set F) \ {0}) ≤ δ / (1 - δ) := by
  rw [gaussianMass_diff_zero h hs] at le ⊢
  rw [le_div_iff₀ (sub_pos.2 h1)]
  linarith

/-- The mass of the nonzero points of a lattice without short vectors (Fact 2.3 (b) of P02, as it is used). -/
theorem gaussianMass_diff_le_of_le_norm (h : IsDiscreteLattice L) (hs : 0 < s) (hn : 1 ≤ n)
    (hr : latticeRank L ≤ n) (ht : (√(2 * π))⁻¹ < t) (long : ∀ y ∈ L, y ≠ 0 → t * √n * s ≤ ‖y‖) :
    gaussianMass s ((L : Set F) \ {0}) ≤ tailFn t ^ n / (1 - tailFn t ^ n) := by
  have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht
  refine gaussianMass_diff_le_div h hs (pow_lt_one₀ (tailFn_nonneg ht0.le) (tailFn_lt_one ht) (by omega))
    (le_trans ?_ (gaussianMass_tail h hs hr ht.le 0))
  exact gaussianMass_mono h hs (fun y hy => ⟨by simpa using hy.1, long y hy.1 hy.2⟩) fun y hy => by simpa using hy.1

end QL

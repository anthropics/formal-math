/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Subgauss.Discrete
public import QL.Lattice.Gauss.Tail.Basic
import QL.Num.Logs.Basic

/-! # Discrete Gaussians on lattices are subgaussian -/

public section

namespace QL

open Euclid Module Real
open scoped InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L : Submodule ℤ F} {s : ℝ}

/-- The exponential moments of a linear form, by completing the square: `ρ(x) e^(2π ⟨x, y⟩) = e^(π ‖y‖²) ρ(x - y)` (P02,
proof of Fact 2.3 (c)). -/
theorem hasSum_cosetLaw_exp (h : IsDiscreteLattice L) (hs : 0 < s) (c y : F) :
    HasSum (fun x => (cosetLaw L s c).real x * exp (2 * π * ⟪x, y⟫_ℝ / s))
      (exp (π * ‖y‖ ^ 2) * rhoCoset s L (c + -(s • y)) / rhoCoset s L c) := by
  have sum : Summable fun x => (cosetLaw L s c).real x * exp (2 * π * ⟪x, y⟫_ℝ / s) :=
    (summable_cosetLaw_iff h hs c _).2 (by
      simpa only [smul_eq_mul, gaussianWeight_mul_exp_inner hs, add_assoc] using (summable_rho h hs _).mul_left _)
  refine sum.hasSum_iff.2 ((ex_cosetLaw h hs c _).trans ?_)
  simp only [gaussianWeight_mul_exp_inner hs, add_assoc, tsum_mul_left, rhoCoset]

/-- `E e^(π ‖x‖² / (2 s²)) = ρ_(√2 s)(L + c) / ρ_s(L + c) ≤ 2^(r/2) ρ_s(L) / ρ_s(L + c)` -/
theorem cosetLaw_ex_exp_norm_sq (h : IsDiscreteLattice L) (hs : 0 < s) (c : F) :
    (Summable fun x => (cosetLaw L s c).real x * exp (π * ‖x‖ ^ 2 / (2 * s ^ 2))) ∧
      (cosetLaw L s c).expectation (fun x => exp (π * ‖x‖ ^ 2 / (2 * s ^ 2))) ≤
        √2 ^ latticeRank L * (gaussianMass s (L : Set F) / rhoCoset s L c) := by
  refine ⟨(summable_cosetLaw_iff h hs c _).2 ?_, ?_⟩
  · simpa only [smul_eq_mul, gaussianWeight_mul_exp hs] using summable_rho h (by positivity) c
  · simp only [ex_cosetLaw h hs, gaussianWeight_mul_exp hs, ← mul_div_assoc]
    gcongr
    exact rhoCoset_mul_le h hs (one_le_sqrt.2 one_le_two) c

/-- P02 Fact 2.3 (c), exponential moments. -/
theorem cosetLaw_ex_exp (h : IsDiscreteLattice L) (hs : 0 < s) (y : F) :
    (Summable fun x => (cosetLaw L s 0).real x * exp (2 * π * ⟪x, y⟫_ℝ / s)) ∧
    (cosetLaw L s 0).expectation (fun x => exp (2 * π * ⟪x, y⟫_ℝ / s)) ≤ exp (π * ‖y‖ ^ 2) ∧
    (Summable fun x => (cosetLaw L s 0).real x * exp (π * ‖x‖ ^ 2 / (2 * s ^ 2))) ∧
    (cosetLaw L s 0).expectation (fun x => exp (π * ‖x‖ ^ 2 / (2 * s ^ 2))) ≤ √2 ^ latticeRank L := by
  have hp := rhoCoset_pos h hs 0
  have sum := hasSum_cosetLaw_exp h hs 0 y
  refine ⟨sum.summable, sum.tsum_eq.trans_le ?_,
    by simpa [(gaussianMass_pos h hs).ne'] using cosetLaw_ex_exp_norm_sq h hs 0⟩
  rw [div_le_iff₀ hp, rhoCoset_zero]
  exact mul_le_mul_of_nonneg_left (rhoCoset_le_rhoSet h hs _) (exp_pos _).le

theorem subgauss_cosetLaw (h : IsDiscreteLattice L) (hs : 0 < s) :
    PSubgauss (cosetLaw L s 0) id s :=
  PSubgaussUpTo.one <| .of_hasSum fun a => by
    obtain ⟨sum, le, -⟩ := cosetLaw_ex_exp h hs (s • a)
    rw [norm_smul, mul_pow, norm_eq_abs, sq_abs, ← mul_assoc] at le
    refine ⟨_, le.trans_eq (one_mul _).symm, sum.hasSum.congr_fun fun x => ?_⟩
    simp [inner_smul_right, real_inner_comm, hs.ne', mul_div_assoc]

/-- [MP12, Lemma 2.8] for the center `0`, in any Euclidean space. -/
theorem subgauss_latticeGaussian (h : IsDiscreteLattice L) (hs : 0 < s) :
    PSubgauss (latticeGaussian L s 0) (fun y => (y : F)) s :=
  PSubgauss.map_iff (Y := id).1 (cosetLaw_zero L s ▸ subgauss_cosetLaw h hs)

/-- `0.179^n / (1 - 0.179^n) ≤ 2^(-2n)`. -/
theorem div_one_sub_le_inv_pow {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (le : δ ≤ 0.179 ^ n) :
    δ / (1 - δ) ≤ (2 ^ (2 * n))⁻¹ := by
  have small : (0.179 : ℝ) ^ n ≤ 0.179 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have split : (0.179 : ℝ) ^ n ≤ 0.716 * (2 ^ (2 * n))⁻¹ := by
    rw [pow_mul, ← inv_pow, show (0.179 : ℝ) = 0.716 * (2 ^ 2)⁻¹ by norm_num, mul_pow]
    gcongr
    exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [div_le_iff₀ (by linarith), mul_comm]
  exact (le.trans split).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- The mass of the nonzero points of a lattice without nonzero vectors of norm below `s √n`. -/
theorem gaussianMass_diff_le_inv_pow (h : IsDiscreteLattice L) (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n)
    (hr : latticeRank L ≤ n) (long : ∀ y ∈ L, y ≠ 0 → s * √n ≤ ‖y‖) :
    gaussianMass s ((L : Set F) \ {0}) ≤ (2 ^ (2 * n))⁻¹ :=
  (gaussianMass_diff_le_of_le_norm h hs hn hr (t := 1) (inv_sqrt_two_pi_lt.trans (by norm_num))
    (by simpa only [one_mul, mul_comm] using long)).trans
    (div_one_sub_le_inv_pow hn (pow_le_pow_left₀ (tailFn_nonneg zero_le_one) (tailFn_one_lt.le.trans (by norm_num)) n))

/-- P02 Fact 2.3 (c), second and fourth moments. -/
theorem cosetLaw_ex_pow (h : IsDiscreteLattice L) (hs : 0 < s) (y : F) :
    (cosetLaw L s 0).expectation (fun x => ⟪x, y⟫_ℝ ^ 2) ≤ s ^ 2 * ‖y‖ ^ 2 / (2 * π) ∧
    (cosetLaw L s 0).expectation (fun x => ⟪x, y⟫_ℝ ^ 4) ≤ 0.235 * s ^ 4 * ‖y‖ ^ 4 ∧
    (cosetLaw L s 0).expectation (fun x => ‖x‖ ^ 2) ≤ latticeRank L * s ^ 2 / (2 * π) ∧
    (cosetLaw L s 0).expectation (fun x => ‖x‖ ^ 4) ≤ 0.235 * latticeRank L ^ 2 * s ^ 4 :=
  have sub := subgauss_cosetLaw h hs
  ⟨(sub.ex_inner_sq_le y).2, (sub.ex_inner_pow_four_le hs y).2,
    h.rk_eq_finrank_linearSpan ▸ sub.ex_norm_pow_le hs fun x hx =>
    Submodule.subset_span (by simpa using (mem_support_cosetLaw h hs).1 hx)⟩

end QL

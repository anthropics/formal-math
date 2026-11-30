/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import QL.Tactic.Small
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Second derivatives at a minimum and along lines -/

public section

open Set Filter Topology

/-- The second derivative at a minimum is not negative. -/
theorem IsMinOn.nonneg_of_hasDerivAt_deriv {f f' : ℝ → ℝ} {a c : ℝ} (min : IsMinOn f univ a)
    (first : ∀ r, HasDerivAt f (f' r) r) (second : HasDerivAt f' c a) : 0 ≤ c := by
  by_contra! neg
  have critical : f' a = 0 := (min.isLocalMin univ_mem).hasDerivAt_eq_zero (first a)
  have falling : ∀ᶠ r in 𝓝[>] a, f' r < 0 := by
    have slopes := (hasDerivAt_iff_tendsto_slope_left_right.1 second).2.eventually_lt_const neg
    filter_upwards [slopes, self_mem_nhdsWithin] with r hr (right : a < r)
    rwa [slope_def_field, critical, sub_zero, div_lt_iff₀ (sub_pos.2 right), zero_mul] at hr
  obtain ⟨b, hb, below⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 falling
  obtain ⟨r, hr, mean⟩ := exists_hasDerivAt_eq_slope f f' hb
    (fun r _ => (first r).continuousAt.continuousWithinAt) fun r _ => first r
  have rising : 0 ≤ f' r := mean ▸ div_nonneg (sub_nonneg.2 (min (mem_univ b))) (sub_pos.2 hb).le
  exact rising.not_gt (below hr)

/-- A function is `m`-strongly convex if its second derivative along each line `y + r a` is at least `m ‖a‖²`. -/
theorem strongConvexOn_univ_of_hasDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ}
    {f' f'' : V → V → ℝ} {m : ℝ} (first : ∀ y a r, HasDerivAt (fun r : ℝ => f (y + r • a)) (f' (y + r • a) a) r)
    (second : ∀ y a r, HasDerivAt (fun r : ℝ => f' (y + r • a) a) (f'' (y + r • a) a) r)
    (le : ∀ y a, m * ‖a‖ ^ 2 ≤ f'' y a) : StrongConvexOn univ m f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb sum => ?_⟩
  set d := y - x
  have first' (r : ℝ) : HasDerivAt (fun r : ℝ => f (x + r • d) - r ^ 2 * (m / 2 * ‖d‖ ^ 2))
      (f' (x + r • d) d - r * (m * ‖d‖ ^ 2)) r :=
    ((first x d r).sub ((hasDerivAt_pow 2 r).mul_const _)).congr_deriv (by simp; ring)
  have convex : ConvexOn ℝ univ fun r : ℝ => f (x + r • d) - r ^ 2 * (m / 2 * ‖d‖ ^ 2) :=
    convexOn_of_hasDerivWithinAt2_nonneg convex_univ (fun r _ => (first' r).continuousAt.continuousWithinAt)
      (fun r _ => (first' r).hasDerivWithinAt)
      (fun r _ => ((second x d r).sub (hasDerivAt_mul_const _)).hasDerivWithinAt) fun r _ => sub_nonneg.2 (le _ _)
  have segment := convex.2 (mem_univ 0) (mem_univ 1) ha hb sum
  obtain rfl : a = 1 - b := eq_sub_of_add_eq sum
  have point : (1 - b) • x + b • y = x + b • d := by simp only [d]; module
  have last : x + d = y := add_sub_cancel x y
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero, one_smul, last] at segment
  rw [point, norm_sub_rev, smul_eq_mul, smul_eq_mul]
  linarith

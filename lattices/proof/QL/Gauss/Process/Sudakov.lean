/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import QL.Gauss.Continuous.Std
import QL.Num.Logs.Basic
import QL.Analysis.Measure.Integrable

/-! # Sudakov's minoration at one scale -/

public section

namespace QL.Chaining

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type} [Fintype ι]

/-- The extent of the points `t i` in the direction `g`: the largest `⟪g, t i - t j⟫`. -/
private noncomputable def extent (t : ι → E) (g : E) : ℝ := (⨆ i, ⟪g, t i⟫) + ⨆ i, ⟪-g, t i⟫

variable (t : ι → E)

private theorem inner_sub_le_extent (g : E) (i j : ι) : ⟪g, t i - t j⟫ ≤ extent t g := by
  have le (g i) : ⟪g, t i⟫ ≤ ⨆ i, ⟪g, t i⟫ := le_ciSup (f := fun i => ⟪g, t i⟫) (Finite.bddAbove_range _) i
  simpa [extent, inner_sub_right, sub_eq_add_neg, inner_add_right] using add_le_add (le g i) (le (-g) j)

/-- The directions of extent below `l a² / 2`, shifted by `l (t i - x)`, form disjoint sets. -/
private theorem disjoint_shifts (x : E) {a l : ℝ} (ha : 0 < a) (hl : 0 < l)
    (hsep : Pairwise fun i j => a ≤ ‖t i - t j‖) :
    Pairwise (Function.onFun Disjoint fun i => {g | extent t (g - l • (t i - x)) < l * a ^ 2 / 2}) := by
  refine fun i j hij => Set.disjoint_left.2 fun g hi hj => ?_
  have from_i := (inner_sub_le_extent t _ j i).trans_lt hi
  have from_j := (inner_sub_le_extent t _ i j).trans_lt hj
  have apart : a ^ 2 ≤ ⟪t i - t j, t i - t j⟫ := by
    rw [real_inner_self_eq_norm_sq]
    gcongr
    exact hsep hij
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left] at from_i from_j apart
  nlinarith [mul_le_mul_of_nonneg_left apart hl.le]

variable [MeasurableSpace E] [BorelSpace E]

private theorem measurableSet_extent_lt (r : ℝ) : MeasurableSet {g | extent t g < r} := by
  have sup : Measurable fun g : E => ⨆ i, ⟪g, t i⟫ := .iSup fun i => by fun_prop
  exact measurableSet_lt (sup.add (sup.comp measurable_neg)) measurable_const

variable [FiniteDimensional ℝ E]

/-- Disjoint shifts of a symmetric set by vectors of norm at most `L`. -/
private theorem card_mul_le_one {K : Set E} (hK : MeasurableSet K) (symmetric : ∀ g ∈ K, -g ∈ K) {v : ι → E} {L : ℝ}
    (short : ∀ i, ‖v i‖ ≤ L) (disjoint : Pairwise (Function.onFun Disjoint fun i => {g | g - v i ∈ K})) :
    (Fintype.card ι : ℝ) * (exp (-L ^ 2 / 2) * (stdGaussian E).real K) ≤ 1 := by
  have shifted (i) : MeasurableSet {g | g - v i ∈ K} := measurable_sub_const _ hK
  refine le_trans ?_ (measureReal_le_one (μ := stdGaussian E) (s := ⋃ i, {g | g - v i ∈ K}))
  rw [measureReal_iUnion_fintype disjoint shifted, ← nsmul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun i _ => le_trans ?_ (exp_mul_stdGaussian_le hK symmetric (v i))
  have : ‖v i‖ ^ 2 ≤ L ^ 2 := by gcongr; exact short i
  gcongr

variable [Nonempty ι]

/-- Markov's inequality for the extent, whose mean is twice the mean of the supremum. -/
private theorem mul_extent_ge_le (r : ℝ) : r * (1 - (stdGaussian E).real {g | extent t g < r}) ≤
    2 * ∫ g, ⨆ i, ⟪g, t i⟫ ∂stdGaussian E := by
  let S (g : E) := ⨆ i, ⟪g, t i⟫
  have int : Integrable S (stdGaussian E) := integrable_iSup fun i => integrable_inner_stdGaussian _
  have mean : ∫ g, extent t g ∂stdGaussian E = 2 * ∫ g, S g ∂stdGaussian E :=
    (integral_add int int.comp_neg).trans (by rw [integral_neg_eq_self S, two_mul])
  obtain ⟨i⟩ := ‹Nonempty ι›
  have nonneg (g) : 0 ≤ extent t g := by simpa using inner_sub_le_extent t g i i
  rw [← mean, ← probReal_compl_eq_one_sub (measurableSet_extent_lt t r)]
  simpa [Set.compl_ofPred] using mul_meas_ge_le_integral_of_nonneg (.of_forall nonneg) (int.add int.comp_neg) r

/-- Sudakov's minoration for `a`-separated points in a ball of radius `D`. -/
theorem sudakov (x : E) {a D : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hsep : Pairwise fun i j => a ≤ ‖t i - t j‖) (hb : ∀ i, ‖t i - x‖ ≤ D) :
    a ^ 2 * √(log (Fintype.card ι)) ≤ 16 * D * ∫ g, ⨆ i, ⟪g, t i⟫ ∂stdGaussian E := by
  set G := ∫ g, ⨆ i, ⟪g, t i⟫ ∂stdGaussian E
  set m := Fintype.card ι
  have hm : 1 ≤ m := Fintype.card_pos
  rcases hm.eq_or_lt with h1 | h1
  · have mean_nonneg : 0 ≤ G := integral_iSup_inner_nonneg t
    simp only [← h1, Nat.cast_one, log_one, sqrt_zero, mul_zero]
    positivity
  set L := √(log m) with hL
  have root_pos : 0 < L := by logs
  set l := L / D
  have hl : 0 < l := by positivity
  set r := l * a ^ 2 / 2 with hr
  let K := {g | extent t g < r}
  have markov : r * (1 - (stdGaussian E).real K) ≤ 2 * G := mul_extent_ge_le t r
  have short (i) : ‖l • (t i - x)‖ ≤ L := by
    rw [norm_smul, norm_of_nonneg hl.le]
    exact (mul_le_mul_of_nonneg_left (hb i) hl.le).trans_eq (div_mul_cancel₀ _ hD.ne')
  have packing : (m : ℝ) * (exp (-L ^ 2 / 2) * (stdGaussian E).real K) ≤ 1 :=
    card_mul_le_one (measurableSet_extent_lt t r) (fun g hg => by simpa [extent, add_comm] using hg) short
      (disjoint_shifts t x ha hl hsep)
  have factor_ge : 4 / 3 ≤ m * exp (-L ^ 2 / 2) := by logs [sq_sqrt (log_natCast_nonneg m)]
  have mass_le : (stdGaussian E).real K ≤ 3 / 4 := by nlinarith [measureReal_nonneg (μ := stdGaussian E) (s := K)]
  have radius_le : r ≤ 8 * G := by
    have : 0 < r := by positivity
    nlinarith
  have radius_eq : a ^ 2 * L = 2 * D * r := by simp only [hr, l]; field_simp
  nlinarith

end QL.Chaining

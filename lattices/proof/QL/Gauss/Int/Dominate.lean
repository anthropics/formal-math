/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Basic
import QL.Gauss.Int.Law
import QL.Num.Logs.Basic
import QL.Num.Extended
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperDetails.Common.Laws

/-! # Weights that dominate the discrete Gaussians on `ℤ` with centers in an interval -/

public section

namespace QL

open Real
open scoped ENNReal

/-- PAPER. P04, proof of Lemma A.5, operation (e): for `ρ = s²`, an integer at distance at least `k + 1/2` from `c` has
probability at most `e^(-π k/s²)`. -/
theorem integerGaussianAt_le_pow {ρ c : ℝ} (hρ : 0 < ρ) {z : ℤ} {k : ℕ} (h : k + 1 / 2 ≤ |z - c|) :
    integerGaussianAt √ρ c z ≤ .ofReal (exp (-π / ρ)) ^ k := by
  have hs := sqrt_pos.2 hρ
  have nearest := exp_le_intMass hs c (round c)
  have gap : 0 ≤ (z - c) ^ 2 - k - (c - round c) ^ 2 := by
    rw [← sq_abs, ← sq_abs (c - _)]
    nlinarith [abs_sub_round c, abs_nonneg (c - round c), k.cast_nonneg (α := ℝ)]
  have weight : exp (-π * ((z - c) ^ 2 / √ρ ^ 2)) ≤
      exp (k * (-π / ρ)) * exp (-π * ((round c - c) ^ 2 / √ρ ^ 2)) := by
    rw [← exp_add, exp_le_exp, sq_sqrt hρ.le, ← sub_nonneg]
    calc 0 ≤ π / ρ * ((z - c) ^ 2 - k - (c - round c) ^ 2) := by positivity
      _ = _ := by ring
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← PMF.ofReal_real (integerGaussianAt √ρ c) z,
    integerGaussianAt_real hs, ← exp_nat_mul]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (intMass_pos hs c)).2 ?_)
  exact weight.trans (mul_le_mul_of_nonneg_left nearest (exp_pos _).le)

private theorem tsum_pow_le {ρ : ℝ} (hρ : 0 < ρ) : ∑' k : ℕ, ENNReal.ofReal (exp (-π / ρ)) ^ k ≤ .ofReal (1 + ρ) := by
  have ratio : exp (-π / ρ) ≤ ρ / (1 + ρ) := by
    rw [neg_div, exp_neg, inv_le_comm₀ (exp_pos _) (by positivity), inv_div, add_div, div_self hρ.ne']
    calc 1 / ρ + 1 ≤ π / ρ + 1 := by gcongr; linarith [pi_gt_three]
      _ ≤ exp (π / ρ) := add_one_le_exp _
  rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (exp_pos _).le, ENNReal.inv_le_iff_inv_le,
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by logs)

/-- Weight 1 between `a` and `b`, and geometric tails of ratio `r` outside. -/
private noncomputable def plateau (a b : ℤ) (r : ℝ≥0∞) (z : ℤ) : ℝ≥0∞ :=
  (if z ∈ Finset.Ioo a b then 1 else 0) +
    ((∑' k : ℕ, if z = a - k then r ^ k else 0) + ∑' k : ℕ, if z = b + k then r ^ k else 0)

private theorem tsum_plateau (a b : ℤ) (r : ℝ≥0∞) :
    ∑' z, plateau a b r z = (Finset.Ioo a b).card + (∑' k : ℕ, r ^ k + ∑' k : ℕ, r ^ k) := by
  simp only [plateau, ENNReal.tsum_add, ENNReal.tsum_comm (α := ℤ), tsum_ite_eq]
  rw [tsum_eq_sum (s := Finset.Ioo a b) fun _ h => ite_eq_right h, Finset.sum_ite_mem, Finset.inter_self,
    Finset.sum_const, nsmul_one]

private theorem le_plateau {a b z : ℤ} {r x : ℝ≥0∞} (one : x ≤ 1) (left : ∀ k : ℕ, z = a - k → x ≤ r ^ k)
    (right : ∀ k : ℕ, z = b + k → x ≤ r ^ k) : x ≤ plateau a b r z := by
  rcases le_or_gt z a with h | h
  · obtain ⟨k, e⟩ : ∃ k : ℕ, z = a - k := ⟨(a - z).toNat, by omega⟩
    refine le_add_left (le_add_right (le_trans ?_ (ENNReal.le_tsum k)))
    exact (left k e).trans_eq (ite_eq_left e).symm
  rcases le_or_gt b z with h' | h'
  · obtain ⟨k, e⟩ : ∃ k : ℕ, z = b + k := ⟨(z - b).toNat, by omega⟩
    refine le_add_left (le_add_left (le_trans ?_ (ENNReal.le_tsum k)))
    exact (right k e).trans_eq (ite_eq_left e).symm
  · exact le_add_right (one.trans_eq (ite_eq_left (Finset.mem_Ioo.2 ⟨h, h'⟩)).symm)

/-- The discrete Gaussians with centers in an interval are dominated by weights with a small sum. -/
theorem exists_integerGaussianAt_le {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 ≤ D) (c₀ : ℝ) :
    ∃ w : ℤ → ℝ≥0∞, ∑' z, w z ≤ .ofReal (2 * D + 4 + 4 * ρ) ∧
      ∀ c, |c - c₀| ≤ D → ∀ z, integerGaussianAt √ρ c z ≤ w z := by
  have below := Int.floor_le (c₀ - D - 1 / 2)
  have below' := Int.lt_floor_add_one (c₀ - D - 1 / 2)
  have above := Int.le_ceil (c₀ + D + 1 / 2)
  have above' := Int.ceil_lt_add_one (c₀ + D + 1 / 2)
  generalize ⌊c₀ - D - 1 / 2⌋ = a at below below'
  generalize ⌈c₀ + D + 1 / 2⌉ = b at above above'
  refine ⟨plateau a b (.ofReal (exp (-π / ρ))), ?_, fun c hc z => le_plateau (PMF.coe_le_one ..) ?_ ?_⟩
  · have middle : ((Finset.Ioo a b).card : ℝ≥0∞) ≤ .ofReal (2 * D + 2) :=
      Int.card_Ioo .. ▸ ENNReal.toNat_le_ofReal (by positivity) (by push_cast; linarith)
    grw [tsum_plateau, middle, tsum_pow_le hρ]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  all_goals
    rintro k rfl
    exact integerGaussianAt_le_pow hρ (by logs)

end QL

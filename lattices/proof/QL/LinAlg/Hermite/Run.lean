/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Hermite.Algorithm
import QL.LinAlg.Hermite.Sizes

/-! # The run of the algorithm for Hermite normal forms: its result is `hnfBasis`, and its states are small -/

public section

namespace QL.Hnf

open Matrix Module Submodule

variable {ν : ℕ} {H : Matrix (Fin ν) (Fin ν) ℤ} {v : Fin ν → ℤ} {A B : ℤ}

/-- The number of pivots is the rank. -/
theorem length_pivots_padded (l : List (Fin ν → ℤ)) : (pivots (padded l)).length = finrank ℤ (span ℤ {x | x ∈ l}) := by
  rw [← (isHNF_padded l).2, (isHNF_padded l).1.finrank_rowSpan]

/-- The rows with a pivot are the Hermite normal form. -/
theorem ofFn_hnfBasis (l : List (Fin ν → ℤ)) {r : ℕ} (hr : finrank ℤ (span ℤ {x | x ∈ l}) = r) :
    List.ofFn (hnfBasis r (span ℤ {x | x ∈ l})).row = (pivots (padded l)).map (padded l) := by
  obtain rfl := (length_pivots_padded l).trans hr
  rw [← (isHNF_padded l).2, (isHNF_padded l).1.hnfBasis_rowSpan]
  exact List.ofFn_getElem_eq_map (pivots (padded l)) (padded l)

/-! ## Sizes -/

private theorem abs_mul_sub_mul_le {a b x y : ℤ} (ha : |a| ≤ B + 1) (hx : |x| ≤ A) (hb : |b| ≤ A) (hy : |y| ≤ B) :
    |a * x - b * y| ≤ (2 * B + 1) * A := by
  have := mul_le_mul ha hx (abs_nonneg _) ((abs_nonneg _).trans ha)
  have := mul_le_mul hb hy (abs_nonneg _) ((abs_nonneg _).trans hb)
  have := abs_sub (a * x) (b * y)
  grind

private theorem abs_le_mul {x y : ℤ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x| ≤ (2 * B + 1) * A :=
  hx.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hx) (by have := (abs_nonneg _).trans hy; omega))

theorem abs_elim_le (hH : ∀ k c, |H k c| ≤ B) (hv : ∀ c, |v c| ≤ A) (k c) : |elim H v k c| ≤ (2 * B + 1) * A := by
  rw [elim]
  split_ifs
  · exact abs_le_mul (hv c) (hH k c)
  · exact abs_mul_sub_mul_le (((Int.abs_ediv_le_abs _ _).trans (hH k k)).trans (by omega)) (hv c)
      ((Int.abs_ediv_le_abs _ _).trans (hv k)) (hH k c)

theorem abs_reduceEntry_le (hH : ∀ k c, |H k c| ≤ B) (hv : ∀ c, |v c| ≤ A) (l k c) :
    |reduceEntry H l v k c| ≤ (2 * B + 1) * A := by
  rw [reduceEntry]
  split_ifs
  · simpa using abs_mul_sub_mul_le (a := 1) (by simpa using (abs_nonneg _).trans (hH k c)) (hv c)
      ((Int.abs_ediv_le_abs _ (H k k)).trans (hv k)) (hH k c)
  · exact abs_le_mul (hv c) (hH k c)

theorem abs_padded_le_sum {l : List (Fin ν → ℤ)} {w : (Fin ν → ℤ) → ℕ}
    (hl : ∀ x ∈ l, (ν : ℤ) ≤ 2 ^ w x ∧ ∀ c, |x c| ≤ 2 ^ w x) (k c) : |padded l k c| ≤ 2 ^ (5 * (l.map w).sum) := by
  by_cases e : padded l k k = 0
  · rw [(padded_spec l).1.row k e, Pi.zero_apply, abs_zero]
    positivity
  have mem : padded l k ∈ (pivots (padded l)).map (padded l) := List.mem_map_of_mem (by simp [pivots, e])
  rw [← ofFn_hnfBasis l rfl, ← Set.range_list_get, List.mem_ofFn] at mem
  obtain ⟨i, hi⟩ := mem
  rw [← hi, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  exact abs_hnfBasis_le_sum (M := of l.get) (fun i => (hl _ (l.get_mem i)).1) (fun i => (hl _ (l.get_mem i)).2) i c

end QL.Hnf

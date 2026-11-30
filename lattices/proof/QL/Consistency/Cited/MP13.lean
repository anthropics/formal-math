/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Data.Read.Reads
meta import Lean.LabelAttribute
meta import Lean.Elab.Tactic.ElabTerm
import QL.Run.Texts.Course
import QL.Data.Real.Complex
import Mathlib.RingTheory.PowerSeries.Exp
import QL.Circuit.Compile.Basic
import QL.Given.Interp.Proc
import QL.Analysis.Fourier.Gaussian
import Mathlib.RingTheory.Polynomial.Chebyshev
import QL.Prob.Measure.Moments
public import QLStatement.Base.Data.Enum
public import QLStatement.Base.Tie.Text.Chance
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import QLStatement.Base.Model.Complexity
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import QLStatement.Base.Tie.Run.Asking
public import QLStatement.Base.Tie.Party.Course
public import QLStatement.Base.Routines.Elimination
public import QLStatement.Base.Data.Polynomial
public import Mathlib.Algebra.Order.Floor.Div
public import QLStatement.Cited.MP13
import QL.Analysis.Asymp.Limits
import QL.Given.Interp.Course
import QL.Close.Party.Code
import QL.Data.ZModule.Smith
import QL.Cited.MP13.End
import QL.Close.Short.FP
import QL.Data.Algebra.Polynomial
import QL.P02.PartOne.End

/-! # The hypotheses of [MP13, Theorem 3.8] can hold -/

public section

namespace QL.MP13

open Filter Polynomial Real

/-- [MP13, Theorem 3.8]: `MP13.Setting` holds for `q = 2^n`, `m = n² + 1`, `β = √m`, `β_∞ = 1` and an oracle that
always succeeds, in the range where the bound of `MP13.Reduces` for the failure is small. -/
theorem _root_.QL.MP13.eventually_exists_setting : ∀ᶠ n : ℕ in atTop,
    ∃ 𝒪, MP13.Setting n (n * n + 1) (2 ^ n) √(n * n + 1 : ℕ) 1 1 1 n 𝒪 ∧
      (MP13.scale n (n * n + 1) 1 n : ℝ) ^ 40 * (2⁻¹ ^ n + 0.9 ^ n) ≤ 1 / 3 := by
  have gap : ∀ᶠ n : ℕ in atTop, (2 * n ^ 2 : ℝ) ≤ 2 ^ n := by asymp
  have rare : ∀ᶠ n : ℕ in atTop, (6 * 4 ^ 80 * n ^ 160 : ℝ) ≤ (10 / 9) ^ n := by asymp
  filter_upwards [eventually_ge_atTop 2, gap, rare] with n hn gap rare
  have two_le : (2 : ℝ) ≤ n := mod_cast hn
  have many : (2 ^ n) ^ n < (1 + 1) ^ (n * n + 1) := by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)
  obtain ⟨𝒪, wins⟩ :=
    P02.exists_sisOracle many (S := {z | √(∑ j, z j ^ 2 : ℤ) ≤ √(n * n + 1 : ℕ) ∧ ∀ j, (|z j| : ℝ) ≤ 1})
    (fun z _ small => ⟨by simpa using P02.sqrt_sum_sq_le small, fun j => mod_cast small j⟩) (uniformLaw _)
  refine ⟨𝒪, ⟨by omega, by positivity, ?_, one_pos, by simpa using wins.ge, ?_⟩, ?_⟩
  · calc n * √(n * n + 1 : ℕ) ^ 1 ≤ n * (2 * n : ℝ) := by
          gcongr
          rw [pow_one, sqrt_le_iff]
          push_cast
          exact ⟨by positivity, by nlinarith⟩
      _ ≤ _ := by push_cast; linarith
  · have one : ((2 ^ n).divisors.filter (· ≤ ⌊(1 : ℝ)⌋₊)).card ≤ 1 :=
      Finset.card_le_one_iff_subset_singleton.2 ⟨1, fun d hd => by
        have := Nat.pos_of_mem_divisors (Finset.mem_filter.1 hd).1
        simp_all
        omega⟩
    gcongr
    exact_mod_cast one
  · have scale_le : (MP13.scale n (n * n + 1) 1 n : ℝ) ≤ (4 * n ^ 2) ^ 2 := by
      rw [MP13.scale]
      push_cast
      gcongr
      nlinarith
    calc _ ≤ ((4 * n ^ 2 : ℝ) ^ 2) ^ 40 * (0.9 ^ n + 0.9 ^ n) := by gcongr; norm_num
      _ = 6 * 4 ^ 80 * n ^ 160 * 0.9 ^ n / 3 := by ring
      _ ≤ (10 / 9) ^ n * 0.9 ^ n / 3 := by gcongr
      _ = 1 / 3 := by rw [← mul_pow]; norm_num

end QL.MP13

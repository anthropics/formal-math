/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import QL.Tactic.Small

/-! # Series and suprema of extended nonnegative reals -/

public section

open scoped ENNReal

variable {α : Type*}

/-- Monotone convergence for series. -/
theorem ENNReal.tsum_iSup_of_monotone {g : ℕ → α → ℝ≥0∞} (hg : Monotone g) : ∑' a, ⨆ n, g n a = ⨆ n, ∑' a, g n a := by
  simp only [ENNReal.tsum_eq_iSup_sum]
  rw [iSup_comm]
  exact iSup_congr fun s => ENNReal.finsetSum_iSup_of_monotone fun a _ _ le => hg le a

theorem ENNReal.tsum_iSup_mul {g : ℕ → α → ℝ≥0∞} (hg : Monotone g) (f : α → ℝ≥0∞) :
    ∑' a, f a * ⨆ n, g n a = ⨆ n, ∑' a, f a * g n a := by
  simp only [ENNReal.mul_iSup]
  exact tsum_iSup_of_monotone fun _ _ le a => mul_le_mul_right (hg le a) _

theorem ENNReal.tsum_iSup_le {B : α → Type*} [∀ a, Nonempty (B a)] (g : ∀ a, B a → ℝ≥0∞) :
    ∑' a, ⨆ b, g a b ≤ ⨆ s : ∀ a, B a, ∑' a, g a (s a) := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => le_trans ?_ (iSup_mono fun s => ENNReal.sum_le_tsum T)
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_insert ha]
    refine (add_le_add_right ih _).trans (ENNReal.iSup_add_iSup_le fun b s => le_iSup_of_le (Function.update s a b) ?_)
    rw [Finset.sum_insert ha, Function.update_self]
    exact add_le_add_right (Finset.sum_le_sum fun c hc => by rw [Function.update_of_ne (by rintro rfl; exact ha hc)]) _

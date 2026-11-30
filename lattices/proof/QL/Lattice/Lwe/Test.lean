/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Lwe.Basic
import QL.Prob.Test.Solvers
import QL.Gauss.Int.Floor
import QL.Prob.Uniform.Residues
import Mathlib.Analysis.Real.Pi.Bounds
public import QLStatement.Base.Model.Unreadable

/-! # A test for LWE samples with small errors -/

public section

namespace QL.Common

open Matrix Real

variable {n m q T : ℕ} {α : ℝ}

/-- The samples `(A, b)` for which `b - A s` has entries of size at most `T` for some `s`. -/
@[expose] def Explained (n m q T : ℕ) : Set (Samples (ZMod q) (ZMod q) m n) :=
  {x | ∃ s, ∀ i, ∃ z ∈ Finset.Icc (-T : ℤ) T, x.2 i = (x.1 *ᵥ s) i + z}

variable [NeZero q]

theorem pr_uniformLaw_explained : (uniformLaw _).prob (Explained n m q T) ≤ q ^ n * ((2 * T + 1) / q) ^ m := by
  rw [uniformLaw_samples]
  refine PMF.pr_bind_le_of_forall fun A _ => ?_
  have each (s) : (uniformLaw (Fin m → ZMod q)).prob {b | ∀ i, ∃ z ∈ Finset.Icc (-T : ℤ) T, b i = (A *ᵥ s) i + z} ≤
      ((2 * T + 1) / q) ^ m := by
    rw [← PMF.pi_uniform, ← Fin.prod_const]
    exact (PMF.pr_pi_forall _ _).trans_le
      (Finset.prod_le_prod₀ (fun _ _ => PMF.pr_nonneg ..) fun i _ => pr_uniformLaw_near ..)
  rw [PMF.pr_map]
  exact (PMF.pr_le_sum_of_subset _ fun _ => id).trans ((Finset.sum_le_sum fun s _ => each s).trans_eq (by simp))

theorem le_pr_lweInteger_explained {χ : PMF ℤ} {δ : ℝ} (tail : χ.prob {z | T < |z|} ≤ δ) :
    1 - m * δ ≤ (lweInteger n m q χ).prob (Explained n m q T) := by
  have long := PMF.pr_pi_exists_le_card_mul (μ := fun _ : Fin m => χ) fun _ => tail
  rw [Fintype.card_fin] at long
  refine PMF.le_pr_bind_of_forall fun s _ => PMF.le_pr_bind_of_forall fun A _ => ?_
  rw [errors, iid, ← PMF.map_pi, PMF.pr_map, PMF.pr_map]
  refine (sub_le_sub_left long 1).trans ((PMF.pr_compl ..).ge.trans (PMF.pr_mono _ fun e short => ?_))
  exact ⟨s, fun i => ⟨e i, Finset.mem_Icc.2 (abs_le.1 (not_lt.1 fun far => short ⟨i, far⟩)), rfl⟩⟩

/-- For small errors and many samples there is a test with advantage `1/2`: it accepts if `b - A s` has entries of size
at most `q/8` for some `s`. -/
theorem explained_gap_lweInteger (hq : 8 ≤ q) (hm : 4 * q ^ n ≤ 2 ^ m) {χ : PMF ℤ} {δ : ℝ}
    (tail : χ.prob {z | (q / 8 : ℕ) < |z|} ≤ δ) (small : m * δ ≤ 1 / 4) :
    1 / 2 ≤ (lweInteger n m q χ).prob (Explained n m q (q / 8)) - (uniformLaw _).prob (Explained n m q (q / 8)) := by
  have rare : (q : ℝ) ^ n * ((2 * (q / 8 : ℕ) + 1) / q) ^ m ≤ 1 / 4 := by
    have half : (2 * (q / 8 : ℕ) + 1 : ℝ) / q ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (Nat.cast_pos.2 (NeZero.pos q)) two_pos]
      exact_mod_cast (by omega : (2 * (q / 8) + 1) * 2 ≤ 1 * q)
    grw [half]
    rw [_root_.one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) four_pos, one_mul, mul_comm]
    exact_mod_cast hm
  linarith [le_pr_lweInteger_explained (n := n) (m := m) (q := q) tail,
    pr_uniformLaw_explained (n := n) (m := m) (q := q) (T := q / 8)]

/-- The same for small noise rates. -/
theorem explained_gap_lweRounded (hq : 8 ≤ q) (hm : 4 * q ^ n ≤ 2 ^ m) (hα : 0 < α)
    (small : 100 * α ^ 2 * log (8 * m) ≤ 1) :
    1 / 2 ≤ (lweRounded n m q α).prob (Explained n m q (q / 8)) - (uniformLaw _).prob (Explained n m q (q / 8)) := by
  have q_pos : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have m_pos : 0 < m := Nat.pos_of_ne_zero fun e => by
    simpa [e] using (Nat.le_mul_of_pos_right 4 (pow_pos (NeZero.pos q) n)).trans hm
  have radius : 1 / (16 * α) * (α * q) + 1 / 2 ≤ (q / 8 : ℕ) + 1 := by
    have : (q : ℝ) ≤ 16 * (q / 8 : ℕ) := mod_cast (by omega : q ≤ 16 * (q / 8))
    rw [show 1 / (16 * α) * (α * q) = q / 16 by field]
    linarith
  have far (z : ℤ) (h : (q / 8 : ℕ) < |z|) : 1 / (16 * α) * (α * q) + 1 / 2 ≤ |(z : ℝ)| :=
    radius.trans (by rw [← Int.cast_abs, ← Int.cast_natCast]; exact_mod_cast h)
  refine explained_gap_lweInteger hq hm
    ((PMF.pr_mono _ far).trans (floorLaw_half_tail (mul_pos hα q_pos) (by positivity))) ?_
  have log_le : log (8 * m) ≤ π * (1 / (16 * α)) ^ 2 := by
    rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]
    linarith [pi_gt_three]
  grw [neg_mul, ← log_le]
  rw [exp_neg, exp_log (by positivity)]
  exact le_of_eq (by field)

theorem exists_test_lweRounded (hq : 8 ≤ q) (hm : 4 * q ^ n ≤ 2 ^ m) (hα : 0 < α)
    (small : 100 * α ^ 2 * log (8 * m) ≤ 1) :
    ∃ f : _ → Bool, 1 / 2 ≤ RandomFunction.signedAdvantage (fun x => .pure (some (f x))) (lweRounded n m q α)
    (uniformLaw _) :=
  ⟨_, (explained_gap_lweRounded hq hm hα small).trans_eq (RandomFunction.adv_decide_mem ..).symm⟩

end QL.Common

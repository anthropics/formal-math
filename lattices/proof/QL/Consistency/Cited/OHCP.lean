/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Sublattices
public import QLStatement.Base.Tie.Run.Letters
public import QLStatement.Base.Tie.Text.Expected
public import QLStatement.Cited.Followed
public import QLStatement.Base.Routines.MV13.Voronoi
public import QLStatement.Base.Lattice.Haar
public import QLStatement.Cited.Text.Lattice.ALNS20
public import QLStatement.Base.Tie.Guest.Called
public import QLStatement.Base.Lattice.Codes
public import Mathlib.Data.Nat.Nth
public import Mathlib.Algebra.Order.Floor.Div
public import PaperDetails.Common.Norms
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import QL.Prob.Laws.Conv
import QL.Comb.Average
import QL.Crypto.Lwe.Norm
import QL.Prob.Uniform.Matrix
import QL.Close.Party.Code
import Mathlib.NumberTheory.Bertrand
import QL.Close.Short.FP
public import QLStatement.Base.Lattice.Gauss.Operator
public import QLStatement.Base.Tie.Guest.Passage
import QL.Num.Logs.Basic
import QL.Prob.Pmf.Bits
public import QL.Algo.Field.Center.Basic

/-! # The oracle hidden center problem has instances -/

public section

namespace QL

open Real Filter

/-- The oracle hidden center problem: for every center of norm `ϱ` there is an oracle, with `p(t) = 1 - t/κ` cut to
`[0, 1]`. -/
theorem Consistency.exists_hidden {k κ : ℕ} (hκ : 1 ≤ κ) (c : EuclideanSpace ℝ (Fin k)) :
    ∃ O p, OHCP.Hidden κ ‖c‖ O c p 0 0 := by
  have one_le : (1 : ℝ) ≤ κ := mod_cast hκ
  let p (t : ℝ) : ℝ := Set.projIcc 0 1 zero_le_one (1 - (t - log ‖c‖) / κ)
  have mem (t) : p t ∈ Set.Icc 0 1 := Subtype.prop _
  refine ⟨fun q => .bernoulliReal (p (q.2 * OHCP.Delta k κ + log ‖toSpace q.1 - c‖)), p,
    mul_le_of_le_one_left (norm_nonneg c) (exp_le_one_iff.2 (by linarith)), le_rfl, mem,
    fun z i _ _ => PMF.pr_bernoulliReal (mem _), by simp, le_rfl, by simpa [p] using inv_le_one_of_one_le₀ one_le,
    fun t ht => ?_, fun t t' => ?_⟩
  · have := add_one_le_exp (-t / κ)
    have := exp_pos (-t / κ)
    rw [sub_zero, abs_of_nonneg (mem _).1]
    simp only [p, Set.coe_projIcc, add_sub_cancel_right, max_le_iff, min_le_iff, neg_div] at *
    exact ⟨by linarith, .inr (by linarith)⟩
  · refine (Set.abs_projIcc_sub_projIcc ..).trans ?_
    rw [add_sub_cancel_right, add_sub_cancel_right, sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_sub_comm,
      Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) one_le).trans (le_mul_of_one_le_left (abs_nonneg _) one_le)

/-- The hypotheses of [PRS17, Proposition 4.4], with a center of norm `1`. -/
theorem OHCP.exists_hidden {n κ : ℕ} (hn : 1 ≤ n) (hκ : 1 ≤ κ) :
    ∃ (𝒪 : Common.RandomFunction ((Fin n → ℚ) × ℕ) fun _ => Bool) (c : EuclideanSpace ℝ (Fin n)) (p : ℝ → ℝ),
      OHCP.Hidden κ √(1 : ℚ) 𝒪.test c p 0 0 := by
  obtain ⟨O, p, hidden⟩ := Consistency.exists_hidden hκ (.single (⟨0, hn⟩ : Fin n) 1)
  have same : Common.RandomFunction.test (fun x => (O x).map some) = O := funext fun x =>
    (PMF.map_comp ..).trans (PMF.map_id _)
  exact ⟨fun x => (O x).map some, .single ⟨0, hn⟩ 1, p, by simpa [same] using hidden⟩

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Two.Given
import QL.Prob.Pmf.Mean

/-! # Executions that do not end have no bound for the expected number of calls -/

public section

namespace QL.Consistency

open Alg Sampler
open scoped ENNReal

/-- A lower bound for the value at the output is a lower bound for the expected value. -/
private theorem le_expected {S : Interface} {L : ∀ q, Set (PMF (S.Answer q))} {α : Type} (t : Alg S α) {f : α → ℝ≥0∞}
    {x : ℝ≥0∞} (h : ∀ a, x ≤ f a) : x ≤ t.expected L f := by
  unfold Alg.expected
  induction t generalizing x with
  | pure a => exact h a
  | note => exact h ()
  | ask q =>
    refine le_iInf fun ⟨μ, mem⟩ => le_add_left (le_iSup₂_of_le μ mem ?_)
    exact (μ.tsum_mul_const x).ge.trans (ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h a) _)
  | bind t k ih ih' => exact ih fun a => ih' a h
  | loop b s ih =>
    refine le_iInf₂ fun X covers => le_trans ?_ (iInf_le X s)
    have round (s) : 1 + min (⨅ s, X s) x ≤ X s := le_trans (add_le_add_right (ih s (by
      rintro (s' | a)
      exacts [min_le_of_left_le (iInf_le X s'), min_le_of_right_le (h a)])) 1) (covers s)
    by_contra! small
    have grows : 1 + ⨅ s, X s ≤ ⨅ s, X s := le_iInf fun s => min_eq_left small.le ▸ round s
    exact (ENNReal.lt_add_right small.ne_top one_ne_zero).not_ge ((add_comm ..).trans_le grows)

/-- CONSISTENCY of `Alg.expected`: an algorithm that does not halt has no bound. -/
theorem expected_stuck {S : Interface} {α : Type} (L f) : (stuck : Alg S α).expected L f = ⊤ :=
  top_unique (le_iInf₂ fun _ round => top_le_iff.2 (by_contra fun finite =>
    (ENNReal.lt_add_right finite one_ne_zero).not_ge ((add_comm ..).trans_le (round ()))))

/-- CONSISTENCY of `Sampler.given`: if the bound `T` cuts the output of `𝒜₀` in a positive dimension, the expected
number of calls is infinite. So `Stopping.expected_le` says that this does not occur. -/
theorem expected_prep_eq_top {e₀ e T} {k : GramKey} (pos : k.1 ≠ 0) (cut : T ≤ auxWords e₀ T k) (L f) :
    ((given e₀ e T).prep k).expected L f = ⊤ := by
  simp only [given, pos, ite_false, cut.not_gt, decide_false]
  refine eq_top_iff.2 (le_iInf₂ fun X covers => ?_)
  have again : 1 + X () ≤ X () := le_trans (add_le_add_right (le_expected (.ask _) fun o => ?_) 1) (covers ())
  · by_contra finite
    exact (ENNReal.lt_add_right (fun e => finite e.ge) one_ne_zero).not_ge ((add_comm ..).trans_le again)
  · cases o <;> exact le_expected (spend T).inr fun _ => le_rfl

end QL.Consistency

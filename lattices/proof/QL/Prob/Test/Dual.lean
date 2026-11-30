/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.TwoSteps

/-! # A test that runs a solver -/

public section

namespace PMF

/-- The dual distinguisher: a solver `K` is run on the first part `a` of the input, and its answer `w` is used to test
the second part. If a solution separates the laws `β a` and `β' a` by `c` and other answers do no harm, the
advantage is `c` times the probability of a solution. -/
theorem mul_ex_le_pr_sub_pr {A B W γ : Type} (μ : PMF A) (K : A → PMF W) (T : A → B → W → PMF γ) (β β' : A → PMF B)
    {S : Set γ} {good : A → W → Prop} {c : ℝ}
    (hit : ∀ a w, good a w → c ≤ ((β a).bind (T a · w)).prob S - ((β' a).bind (T a · w)).prob S)
    (miss : ∀ a w, ¬good a w → ((β' a).bind (T a · w)).prob S ≤ ((β a).bind (T a · w)).prob S) :
    c * (μ.expectation fun a => (K a).prob {w | good a w}) ≤
      ((μ.bind fun a => (β a).map (a, ·)).bind fun y => (K y.1).bind (T y.1 y.2)).prob S -
        ((μ.bind fun a => (β' a).map (a, ·)).bind fun y => (K y.1).bind (T y.1 y.2)).prob S := by
  have solver_first (β : A → PMF B) :
      ((μ.bind fun a => (β a).map (a, ·)).bind fun y => (K y.1).bind (T y.1 y.2)).prob S =
      μ.expectation fun a => (K a).expectation fun w => ((β a).bind (T a · w)).prob S := by
    simp only [← pr_bind, bind_bind, bind_map, Function.comp_def]
    exact congrArg (fun k => (μ.bind k).prob S) (funext fun a => bind_comm ..)
  rw [solver_first, solver_first, ← HasEx.ex_sub, ← ex_const_mul]
  refine ex_le_ex fun a _ => ?_
  have := ex_le_ex_add_mul_pr (μ := K a) (S := {w | good a w}) (c := -c) (fun w _ h => by linarith [hit a w h])
    fun w _ => miss a w
  linarith

end PMF

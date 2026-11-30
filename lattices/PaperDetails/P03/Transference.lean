/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.GramSchmidt
public import Mathlib.Probability.Distributions.Uniform
public import PaperDefs.P03
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Paper 3, Section 15: algorithms as in Definition 15.2. -/

@[expose] public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open QL.Common Matrix Real

/-- Definition 15.2: the task of an algorithm in the ranks up to `N` (the paper's `n̄`), with factors `g`,
`g'` and bounds `A`, `H`. Given a basis and `T = 2^t` with `∑ max (log ‖b̃ᵢ‖ - t, 0) ≤ A` and `log max ‖b̃ᵢ‖ - t ≤ H`,
find `n` linearly independent lattice vectors of norm at most `g T`, or a nonzero dual vector of norm at most
`g'/T`. -/
def Transference (g g' : ℝ) (A H : EReal) (N : ℕ) :
    Search (Σ n, RatMatrix n n × ℚ) fun x => (Fin x.1 → RatVector x.1) ⊕ RatVector x.1 :=
  .all (fun n => 1 ≤ n ∧ n ≤ N) fun n => {
    IsInstance := fun x : RatMatrix n n × ℚ => let b (j : Fin n) := toSpace (x.1.col j)
      HasIndependentColumns x.1 ∧ 0 < x.2 ∧ (∑ i, max (logb 2 ‖gramSchmidt ℝ b i‖ - logb 2 x.2) 0 : ℝ) ≤ A ∧
        (logb 2 (maxGramSchmidtNorm b) - logb 2 x.2 : ℝ) ≤ H
    IsSolution :=
      fun x => Sum.elim (fun v : Fin n → RatVector n => AreIndependentLatticeVectors x.1 v ∧
        ∀ i, ‖toSpace (v i)‖ ≤ g * x.2)
      (ShortDual x.1 (g' / x.2)) }

end QL.P03

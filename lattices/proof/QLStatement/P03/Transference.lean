/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.GramSchmidt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import QLStatement.Base.Lattice.Problems

/-! TRUSTED. Paper 3, Section 15: profiles and algorithms as in Definition 15.2. -/

public section

namespace QL.P03

open QL.Common Real Matrix
open Euclid (dual)

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ}

/-- P03 Definition 15.1: the profile `p_i = lg ‖b̃_i‖`. -/
@[expose] noncomputable def profile (b : Fin k → F) (i : Fin k) : ℝ := logb 2 ‖InnerProductSpace.gramSchmidt ℝ b i‖

/-- The number `A_B(t)` of Definition 15.1. -/
@[expose] noncomputable def area (b : Fin k → F) (t : ℝ) : ℝ := ∑ i, max (profile b i - t) 0

/-- The number `H_B(t)` of Definition 15.1. -/
@[expose] noncomputable def height (b : Fin k → F) (t : ℝ) : ℝ := logb 2 (maxGramSchmidtNorm b) - t

end

/-- The inputs `(B, 2^t)` of an algorithm as in Definition 15.2, in any rank. -/
abbrev TransQ : Type := Σ n, RatMatrix n n × ℚ

/-- Its outputs: `n` vectors, or one vector. -/
abbrev TransA (x : TransQ) : Type := (Fin x.1 → RatVector x.1) ⊕ RatVector x.1

/-- P03 Definition 15.2: the task of an algorithm in rank `n` with factors `g, g'` and bounds `A, H`. The number
`T = 2^t` is rational. -/
@[expose] def Transfer (g g' : ℝ) (A H : EReal) (n : ℕ) :
    Search (RatMatrix n n × ℚ) fun _ => (Fin n → RatVector n) ⊕ RatVector n where
  IsInstance x := HasIndependentColumns x.1 ∧ 0 < x.2 ∧ area (fun j => toSpace (x.1.col j)) (logb 2 x.2) ≤ A ∧
    height (fun j => toSpace (x.1.col j)) (logb 2 x.2) ≤ H
  IsSolution x := Sum.elim (fun v => AreIndependentLatticeVectors x.1 v ∧ ∀ i, ‖toSpace (v i)‖ ≤ g * x.2)
    fun y => toSpace y ∈ dual (latticeOf x.1) ∧ y ≠ 0 ∧ ‖toSpace y‖ ≤ g' / x.2

/-- The same in every rank from `1` to `nb`. An algorithm as in Definition 15.2 is an oracle that solves it with
probability `1/2`. -/
@[expose] def TransferUpTo (g g' : ℝ) (A H : EReal) (nb : ℕ) : Search TransQ TransA :=
  .all (fun n => 1 ≤ n ∧ n ≤ nb) (Transfer g g' A H)

/-- No assumption. P03, after Definition 15.2: there is such an algorithm if `g g' ≥ nb`. -/
@[expose]
def TransferExists : Prop := ∀ (g g' : ℝ) (A H : EReal) (nb : ℕ), 0 < g → nb ≤ g * g' → (TransferUpTo g g' A H nb).Total

end QL.P03

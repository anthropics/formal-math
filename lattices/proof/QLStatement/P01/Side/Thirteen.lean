/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Calls
public import QLStatement.P01.Forms.WithOracle
public import QLStatement.P01.Text.Two.Dense

/-! TRUSTED. Example 13.3 of paper 1: the algorithm of Theorem B (c) on a lattice of rank two over `ℤ`. Nothing is
assumed. -/

public section

namespace QL.Text.CvpExample

open Euclid ModuleLattices Alg

/-- The basis `(1, 0)`, `(0, 100)`. -/
@[expose] noncomputable def basis : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[0, 100]]

/-- `M = ℤ (1, 0) + ℤ (0, 100)` -/
@[expose] noncomputable def lat : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := ℤ ∙ !₂[1, 0] ⊔ ℤ ∙ !₂[0, 100]

/-- The data that give `M`, with `ζ = -1`. -/
@[expose] def given : Given 2 := ⟨!![1, 0; 0, 10000], -1⟩

/-- The coordinates of `t = (0.5, 3)`. -/
@[expose] def target : Fin 2 → ℚ := ![1 / 2, 3 / 100]

/-- `M₁ = ℤ (1, 0)` -/
@[expose] noncomputable def first : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := ℤ ∙ !₂[1, 0]

/-- An execution of the algorithm of Corollary 9.9 returns «failure» or the canonical filtration; the samples are
arbitrary. -/
@[expose] def answers : AllowedAnswers Both :=
  AllowedAnswers.add (S := trySig)
    (fun x o => filtrationProblem.IsInstance x → ∀ Y ∈ o, filtrationProblem.IsSolution x Y) ⊤

/-- Example 13.3: its assertions, for all methods for the numbers `ϱ_i`, `ς` and `τ`. -/
structure Spec [denseTask.Method] [halfGapTask.Method] : Prop where
  realizes : given.Realizes basis lat (.neg ℝ)
  target_eq : rationalPoint basis target = !₂[0.5, 3]
  filtration : IsCanonicalList lat [⊥, first, lat]
  alpha_one : normalizedDet first = 1
  alpha_two : normalizedDet (quotientLattice first lat) = 100
  far : ∀ x ∈ lat, normalizedDet first / 2 < ‖!₂[0.5, 3] - x‖
  quotient : quotientLattice first lat = ℤ ∙ !₂[0, 100]
  image : (linearSpan first)ᗮ.starProjection !₂[0.5, 3] = !₂[0, 3]
  near : ‖(!₂[0, 3] - 0 : EuclideanSpace ℝ (Fin 2))‖ ≤ normalizedDet (quotientLattice first lat) / 2
  /-- `i_* = 1`, for the results `D` of Step 1 -/
  index : (overTerms 1 given (cvpLevel 1 given target) fun D => .pure (some D)).Sure answers
    fun o => ∀ D ∈ o, starIdx D = 1
  output : (cvp 1 given target).Sure answers fun o =>
    ∀ y ∈ o, y.2 = 3 ^ 2 ∧ ∃ a : ℤ, latticePoint basis y.1 = !₂[(a : ℝ), 0] ∧ |(a : ℝ) - 0.5| ≤ Phi 2
  Phi_lt : Phi 2 < 11.3

end QL.Text.CvpExample

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Stages.Count
public import QLStatement.P01.Text.Five.Copy

/-! # The circuits of Lemma A.11 and of Section 34 contain no copy of a named circuit -/

public section

namespace QL

open Staged ByBits

variable {a : ℕ}

private theorem count_amplify {A : Type} {U R S : Staged A A} (hU : U.count a = 0) (hR : R.count a = 0)
    (hS : S.count a = 0) (t : ℕ) : (amplify U R S t).count a = 0 := by
  induction t <;> simp [amplify, *]

private theorem count_rotation [Means] (q : ℕ) (θ : ℚ) : (rotation q θ).count a = 0 := by
  simp [rotation, rotateBy, twisted, count_rounds_eq_zero]

private theorem count_selective [Means] {A : Type} [Enc A] (q : ℕ) (P : A → Prop) [DecidablePred P] :
    (selective q P).count a = 0 := by
  simp [selective, phaseShift, shiftBy, twisted, count_rounds_eq_zero]

private theorem count_superpose {m K w d : ℕ} (k : ℕ) :
    (Klein.superpose (m := m) (K := K) (w := w) (d := d) k).count a = 0 := by
  simpa [Klein.superpose] using count_each_eq_zero fun _ => rfl

theorem count_superposition [Means] {m : ℕ} (aSq ε : ℚ) (K w : ℕ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) :
    (superposition aSq ε K w G sSq).count a = 0 := by
  rw [superposition, count_through]
  refine count_rounds_eq_zero fun _ => ?_
  simp [Klein.coordinate, Klein.procedure, computing, count_superpose, Klein.replace, Klein.spread, qubitByQubit,
    count_rotation, count_rounds_eq_zero]

theorem count_fineSuperposition [Means] {m : ℕ} (aSq ε : ℚ) (K w : ℕ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) :
    (fineSuperposition aSq ε K w G sSq).count a = 0 := by
  rw [fineSuperposition, count_through]
  refine count_amplify (count_rounds_eq_zero fun _ => ?_) (count_selective ..) (count_selective ..) _
  simp [Fine.coordinate, Klein.coordinate, Klein.procedure, computing, Fine.fill, Fine.raise, count_superpose,
    Klein.replace, qubitByQubit, count_rotation, count_rounds_eq_zero]

namespace Pair.Input

variable {ι A : Type} [Fintype ι] [Enumeration ι] {r ν : ℕ} (D : Input ι r)

theorem count_prep [Means] [Enc ι] [Sines] (β d ν : ℕ) (aSq R₁Sq ε : ℚ) : (D.prep β d ν aSq R₁Sq ε).count a = 0 := by
  simp [prep, afterBases, classStagesBy, subtracting, computing, count_each_eq_zero, count_fineSuperposition]

theorem count_move [Enc ι] (b : Bases ι r) (X : Matrix ι ι ℚ) : (D.move (ν := ν) (A := A) b X).count a = 0 := by
  simp [move, computing]

end Pair.Input

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Gates
import QL.P01.Four.Given
import QL.Papers.P01.Second
import QL.Named.Library.Circuits

/-! # Paper 1, Theorem 37.13: the applications of `Prep` -/

namespace QL.P01

/-- The program that writes the circuit, with its constant; it is the same for all gates `V`. -/
def boxedSecondWriter (table : BinaryTree) : Tape.Source × ℕ from @Four.stabilizer_open table

private theorem opensSecond {𝒢 : GateSet} {l : ℕ} {V : Matrix.unitaryGroup (BitVec l) ℂ} {table : BinaryTree}
    (words : 𝒢.Boxed V table) :
    Four.StabilizerOpenAt 𝒢 V (boxedSecondWriter table).1.det (boxedSecondWriter table).2 := by named

theorem theorem_37_13_applications : Theorem_37_13_applications :=
  theorem_37_13_applications_of fun _ elementary =>
    have ⟨_, words⟩ := elementary.exists_worded
    have ⟨_, boxed⟩ := words.exists_boxed
    ⟨_, _, fun l V => opensSecond (boxed l V)⟩

end QL.P01

#named

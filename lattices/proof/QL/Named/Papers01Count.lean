/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Gates
import QL.P01.StabGiven
import QL.Papers.P01.Stabilizers
import QL.Named.Library.Circuits

/-! # Paper 1, Theorem 32.16: the applications of `Prep` -/

namespace QL.P01

open Stab

/-- The program for the circuit of Theorem 32.16 with `Prep` as one further gate, with its constant. -/
def boxedSieveWriter (table : BinaryTree) : Tape.Source × ℕ from @stabilizer_open table

private theorem opensSieve {𝒢 : GateSet} {l : ℕ} {V : Matrix.unitaryGroup (BitVec l) ℂ} {table : BinaryTree}
    (words : 𝒢.Boxed V table) : StabilizerOpenAt 𝒢 V (boxedSieveWriter table).1.det (boxedSieveWriter table).2 := by
  named

theorem theorem_32_16_applications : Theorem_32_16_applications :=
  theorem_32_16_applications_of fun _ elementary =>
    have ⟨_, words⟩ := elementary.exists_worded
    have ⟨_, boxed⟩ := words.exists_boxed
    ⟨_, _, fun l V => opensSieve (boxed l V)⟩

end QL.P01

#named

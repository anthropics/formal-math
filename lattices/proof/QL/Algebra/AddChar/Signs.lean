/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Registers.Qubits
public import QLStatement.Base.Math.Perp
import QL.Algebra.AddChar.Basic
public import QL.Tactic.Small
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # The sign character of the field with two elements -/

public section

namespace QL.F2

variable {κ : Type} [Fintype κ]

@[simp] theorem sgn_one : sgn 1 = -1 := rfl

variable [DecidableEq κ]

/-- The orthogonality relation for the characters `w ↦ (-1)^⟨ξ,w⟩` of `W`. -/
theorem sum_sgn (W : Submodule (ZMod 2) (κ → ZMod 2)) [DecidablePred (· ∈ W)] (ξ : κ → ZMod 2)
    [Decidable (ξ ∈ W.perp)] : ∑ w with w ∈ W, sgn (ξ ⬝ᵥ w) = if ξ ∈ W.perp then (Nat.card W : ℤ) else 0 :=
  AddChar.sum_dotProduct (by decide) W ξ

theorem sum_sgn_univ (w : κ → ZMod 2) :
    ∑ ξ : κ → ZMod 2, sgn (ξ ⬝ᵥ w) = if w = 0 then 2 ^ Fintype.card κ else 0 := by
  classical
  simpa [dotProduct_comm _ w, Submodule.perp, dotProduct_eq_zero_iff] using sum_sgn ⊤ w

theorem mem_orth {D : ℕ} {ι : Type} {y : ι → Fin D → ZMod 2} {z : Fin D → ZMod 2} : z ∈ orth y ↔ ∀ i, y i ⬝ᵥ z = 0 :=
  funext_iff

end QL.F2

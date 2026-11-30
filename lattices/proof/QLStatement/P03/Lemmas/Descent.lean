/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Text.Two.Transfer

/-! TRUSTED. Paper 3: the two kinds of outputs of Algorithm 15.4. -/

public section

namespace QL.P03

open P02 Euclid

variable {n : ℕ}

/-- `B` is a basis of the lattice with the basis `Θ`, with `lg ‖B̃‖ ≤ a`. -/
structure Fits (Θ B : List (QVec n)) (a : ℝ) : Prop where
  basis : IsBasis (fam B) (latL Θ)
  gs : maxGramSchmidtNorm (fam B) ≤ 2 ^ a

/-- (Linearly independent vectors), (Basis and dual vector); `b' i` bounds the dual vector. -/
@[expose] def Descended (Θ : List (QVec n)) (a₀ : ℝ) (K : ℕ) (b' : ℕ → ℝ) : DescOut n → Prop :=
  Sum.elim (fun v => IsFull (latL Θ) (fam v) ∧ ∀ x ∈ v, ‖toSpace x‖ ≤ 2 ^ a₀) fun (i, B, y) =>
    1 ≤ i ∧ i ≤ K ∧ Fits Θ B (a₀ + i) ∧ toSpace y ∈ dual (latL Θ) ∧ y ≠ 0 ∧ ‖toSpace y‖ ≤ b' i

end QL.P03

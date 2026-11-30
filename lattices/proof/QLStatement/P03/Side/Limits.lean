/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Limits

/-! TRUSTED; no machine here. Paper 3, Sections 5, 8 and 13: the objects of the running text. -/

public section

namespace QL.P03

open P02 Euclid Real MeasureTheory
open scoped InnerProductSpace

/-- The numbers within `1/8` of `0` modulo `1`. -/
@[expose] def nearInt : Set ℝ := {t | |t - round t| ≤ 1 / 8}

/-- The indicator function of the points whose coordinates are within `1/8` of `0` modulo `1`. -/
@[expose] noncomputable def boxAcc {n : ℕ} : Vec (Fin n) → ℝ := {z | ∀ i, z i ∈ nearInt}.indicator 1

variable {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  {L : Submodule ℤ V} {L' : Submodule ℤ V'}

/-- The acceptance function `(1 + cos 2π ⟪d, z⟫) / 2` of the dual attack. -/
@[expose] noncomputable def cosAcc (d z : V) : ℝ := 1 / 2 * (1 + cos (2 * π * ⟪d, z⟫_ℝ))

/-- The homomorphism of tori that a linear map with `A L ⊆ L'` induces. -/
@[expose] def torusMap (A : V →ₗ[ℝ] V') (h : ∀ y ∈ L, A y ∈ L') : Torus L →+ Torus L' :=
  QuotientAddGroup.map _ _ A.toAddMonoidHom h

end QL.P03

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tasks.Gram
public import QLStatement.Base.Tasks.Linear

/-! TRUSTED; no machine here. Paper 1: integral lattices in coordinates. A lattice `Λ` with basis `(e_i)` is `ι → ℤ`
with the Gram matrix `G` of its form `b`, and `Λ_ℚ` is `ι → ℚ`; so `b(x, y) = (ratM G).bilin x y` and
`‖x‖² = quad (ratM G) x`. An element `y` of `Λ♯` is given by the integers `b(y, e_i)`; in these coordinates the form is
`G⁻¹`. -/

public section

namespace QL

variable {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ)

/-- `‖y‖²` for an element of `Λ♯`. -/
@[expose] noncomputable def dualSq [DecidableEq ι] (y : ι → ℤ) : ℚ := quad (ratM G)⁻¹ (ratV y)

/-- The rows of `W` are a full-rank set `(χ_i)` in `Λ♯` with `‖χ_i‖² ≤ R` (`Matrix.PosDef.linearIndependent_ofDual`,
`Matrix.PosDef.bilin_ofDual`). -/
structure IsShortDual [DecidableEq ι] (W : Matrix ι ι ℤ) (R : ℚ) : Prop where
  det_ne : W.det ≠ 0
  short : ∀ i, dualSq G (W i) ≤ R

variable {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ)

/-- `z ∈ t + Λ` with `‖z‖ < 1/2`. -/
@[expose] def Decoder.IsError (t z : Fin m → ℚ) : Prop := (∃ y : Fin m → ℤ, z = t + ratV y) ∧ quad (ratM G) z < 1 / 4

/-- The points `z ∈ t + Λ` with `‖z‖ ≤ ϱ`; the set `𝓔_τ(t)` of Propositions 27.1 and 38.1 is the case `ϱ = 1 - τ`. -/
@[expose] def Decoder.errors (ϱ : ℚ) (t : Fin m → ℚ) : Set (Fin m → ℚ) :=
  {z | (∃ y : Fin m → ℤ, z = t + ratV y) ∧ quad (ratM G) z ≤ ϱ ^ 2}

/-- The points `v ∈ Λ` with `‖v - t‖ ≤ ϱ`. -/
@[expose] def Ball.within (ϱ : ℚ) (t : Fin m → ℚ) : Set (Fin m → ℤ) := {v | quad (ratM G) (ratV v - t) ≤ ϱ ^ 2}

end QL

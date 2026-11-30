/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Unitary
public import PaperDefs.Common.Circuits
public import Mathlib.Analysis.Complex.Norm

/-! # States that hide a subgroup; distances of states (paper 1) -/

@[expose] public section

namespace QL

open Matrix

/-- The inner product `⟨φ, ψ⟩`, linear in `ψ`. -/
def Ket.braket {A : Type} [Fintype A] (φ ψ : A → ℂ) : ℂ := star φ ⬝ᵥ ψ

namespace Sieve

open Ket

/-- Definition 4.1: a unitary representation of `Γ` on the states of the register `Y`, by its matrices. -/
structure Representation (Γ Y : Type) [Group Γ] [Fintype Y] [DecidableEq Y] where
  /-- the operator `Δ(g)` -/
  act : Γ → Matrix Y Y ℂ
  act_one : act 1 = 1
  act_mul : ∀ g h, act (g * h) = act g * act h
  unitary : ∀ g, IsUnitary (act g)

variable {Γ Y : Type} [Group Γ] [Fintype Y] [DecidableEq Y]

/-- Definition 3.1: `⟨Φ, Δ(g) Φ⟩` is `1` for `g ∈ K` and `0` for all other `g`; so `Φ` is a unit vector. -/
structure Hides (Δ : Representation Γ Y) (K : Subgroup Γ) (Φ : Y → ℂ) : Prop where
  one : ∀ g ∈ K, braket Φ (Δ.act g *ᵥ Φ) = 1
  zero : ∀ g ∉ K, braket Φ (Δ.act g *ᵥ Φ) = 0

end Sieve

/-- The Euclidean norm of a vector of amplitudes. -/
noncomputable def stateNorm {A : Type} [Fintype A] (ψ : A → ℂ) : ℝ := √(∑ x, ‖ψ x‖ ^ 2)

/-- The distance of two such vectors. No global phase is removed, though Convention A.9 would allow one. -/
noncomputable def stateDistance {A : Type} [Fintype A] (φ ψ : A → ℂ) : ℝ := stateNorm (φ - ψ)

end QL

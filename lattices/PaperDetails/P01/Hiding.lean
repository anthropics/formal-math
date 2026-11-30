/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import PaperDetails.P01.ClassState
public import PaperDetails.P01.Circuits
public import PaperDetails.P01.GateSets
public import PaperDetails.P01.Lifting

/-! # Paper 1, Sections 2 to 4: the atoms of `𝔅(J)`, and states that hide `H`

The projections `𝔅(J)`, the subgroup `H` and the class state itself are in `PaperDetails/P01/ClassState`. -/

@[expose] public section

namespace QL.P01

open Crypto Matrix Real

section ClassState

variable {r : ℕ} (G : Square r)

/-- Definition 2.2: the atoms of `𝔅(J)`. -/
def atoms : Set (Square r) := {p ∈ projections G | p ≠ 0 ∧ ∀ p' ∈ projections G, p * p' = p' → p' = 0 ∨ p' = p}

end ClassState

section Generators

open Common Sieve F2

/-- The members of `L` generate the subgroup `H` of the finite group `Γ`. -/
def GenerateHidden {r k : ℕ} {G : Square r} (L : Fin r → Gamma G k) : Prop :=
  (∀ l, L l ∈ hiddenSubgroup G k) ∧
    ∀ S : Set (Gamma G k), 1 ∈ S → (∀ l, L l ∈ S) → (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) → hiddenSubgroup G k ⊆ S

/-- Definitions 3.1 and 4.1 for `Γ`, given by its product: `Δ` is a unitary representation, and `Θ` hides `H`, that is,
`⟨Θ, Δ(g) Θ⟩` is `1` on `H` and `0` elsewhere. This is `Sieve.Hides`, written out since `Γ` is a group only by Lemma
2.5. -/
structure HidesInRegister {r k : ℕ} {G : Square r} {Y : Type} [Fintype Y] [DecidableEq Y]
    (Δ : Gamma G k → Matrix Y Y ℂ) (Θ : Y → ℂ) : Prop where
  neutral : Δ 1 = 1
  multiplicative : ∀ x y, Δ (x * y) = Δ x * Δ y
  unitary : ∀ x, (Δ x)ᴴ * Δ x = 1
  one : ∀ x ∈ hiddenSubgroup G k, star Θ ⬝ᵥ Δ x *ᵥ Θ = 1
  zero : ∀ x ∉ hiddenSubgroup G k, star Θ ⬝ᵥ Δ x *ᵥ Θ = 0

/-- The given circuits: `Prep` is the one gate `V`, on the qubits of the further data and of the register; it has no
ancillas (`+ 0`). -/
def givenWithGate {𝒢 : GateSet} {n dataBits qubits ancillas : ℕ} (V : unitaryGroup (BitVec (dataBits + qubits + 0)) ℂ)
    (gates : List (Placed (dataBits + n + qubits + ancillas) 𝒢.Gate)) : GivenCircuits n (𝒢.adjoin V).Gate :=
  ⟨dataBits, qubits, ancillas, [⟨⟨0, Nat.succ_pos _⟩, id, fun _ _ => id⟩], gates.map (GateSet.old V)⟩

/-- With the further data `x`, the second circuit carries out the controlled action `Δ` of `Γ`, and `Prep` maps `|0⟩` to
within `ε₁` of a state that hides `H`, as the class state does (Theorem 3.5). -/
def PreparesHidingState {r k : ℕ} {gate : Type} [Gates gate] [Gates.Matrices gate] (D : GivenCircuits (r * r * k) gate)
    (G : Square r) (x : Fin D.dataQubits → Bool)
    (Δ : Gamma G k → Matrix (Fin D.registerQubits → Bool) (Fin D.registerQubits → Bool) ℂ) (ε₁ : ℝ) : Prop :=
  IsGramMatrix G ∧ D.Applies x Gamma.bits Δ ∧ ∃ Θ, HidesInRegister Δ Θ ∧ stateDistance (D.state x) Θ ≤ ε₁

end Generators

end QL.P01

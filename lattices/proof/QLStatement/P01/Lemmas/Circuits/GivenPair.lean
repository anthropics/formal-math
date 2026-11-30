/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.One.Layer
public import QLStatement.Base.Tie.Circuit.Swaps

/-! TRUSTED; no machine here. Paper 1: `Prep` and the circuit for the controlled action of `U`, given as data
(Theorems 4.11 and 32.16). -/

public section

namespace QL.Sieve

open Crypto Matrix Staged Common

/-- `Prep`, on a register of `m` qubits, and the circuit for the controlled action on this register, with `w` ancillas.
Both read further objects from `a` qubits; the second also reads a string of `n` bits. The register consists of all
qubits on which `Prep` acts: for a smaller one take `U ⊗ 1` and `Ψ ⊗ |0⟩` (`Circuits.Printed.source`). The gates are
those of `G`. `P01.GivenCircuits` has the same data under longer names (`toCircuits`, `hide_iff`). -/
structure Circuits (n : ℕ) (G : Type := Gate) [Gates G] : Type where
  (a m w : ℕ)
  prepGates : List (Placed (a + m + 0) G)
  actGates : List (Placed (a + n + m + w) G)

namespace Circuits

variable {n : ℕ} {G Γ : Type} [Gates G] (D : Circuits n G) (x : Fin D.a → Bool) (code : Γ → Fin n → Bool)

/-- `Prep` -/
@[expose, reducible] def prepCircuit : QuantumCircuit G := ⟨D.a, D.m, 0, D.prepGates.map .inl⟩

/-- The circuit for the controlled action. -/
@[expose, reducible] def actCircuit : QuantumCircuit G := ⟨D.a + n, D.m, D.w, D.actGates.map .inl⟩

instance [Enc G] : Enc (Circuits n G) := ⟨fun D => enc (D.prepCircuit, D.actCircuit)⟩

/-- The input registers are used only as controls. -/
@[expose] def WF : Prop := D.prepCircuit.WellFormed ∧ D.actCircuit.WellFormed

variable [Gates.Matrices G]

/-- `Prep`, gate by gate. -/
@[expose] noncomputable def prepare : Staged Unit (Fin D.m → Bool) :=
  map (fun _ => D.prepCircuit.clear) ⨾ D.prepCircuit.staged x ⨾ map Prod.fst

/-- The same, beside the ancillas. -/
@[expose] noncomputable def prep : Staged Unit D.actCircuit.Work := D.prepare x ⨾ map (·, fun _ => false)

/-- The action, gate by gate; `g` is read as `code g`. -/
@[expose]
noncomputable def action : Stab.Action Γ D.actCircuit.Work := fun g => D.actCircuit.staged (Fin.append x (code g))

/-- The second circuit applies `U g` to the register, and the ancillas begin and end in `|0⟩`; `Prep |0⟩` is within `ε₁`
of a state that hides `H`. -/
structure Source [Group Γ] (U : Representation Γ (Fin D.m → Bool)) (H : Subgroup Γ) (ε₁ : ℝ) : Prop where
  acts : ∀ g y z y', (D.action x code g).mat (y, z) (y', fun _ => false) =
    if z = fun _ => false then U.act g y y' else 0
  near : ∃ Ψ, Hides U H Ψ ∧ stateDistance ((D.prepare x).mat · ()) Ψ ≤ ε₁

end Circuits

end QL.Sieve

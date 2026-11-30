/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import PaperDetails.Common.Calls
public import PaperDetails.Common.Implementations
public import PaperDetails.Common.Closeness
public import QL.Quantum.Ops.Placed
public import QL.Quantum.Ops.Poly

/-! # Gates as data: bounds for their names, qubits as numbers -/

public section

namespace QL

open Crypto Common QL.BinaryTree

/-- The numbers of qubits of the gates and the lengths of their names have a known bound. -/
class Gates.Bounded (G : Type) [Gates G] [Enc G] : Prop where
  exists_bound : ∃ k, PBd.Constant k ∧ ∀ g : G, Gates.arity g ≤ k ∧ leafCount g ≤ k

variable {G : Type} [Gates G] [Enc G]

/-- A gate with its qubits as numbers. -/
@[expose] def Placed.numbered {n : ℕ} (g : Placed n G) : BinaryTree × List ℕ := ((enc g).hd, .ofFn fun j => g.qubit j)

theorem Placed.enc_numbered {n : ℕ} (g : Placed n G) : enc g.numbered = enc g := by
  change _ ⫶ enc (List.ofFn _) = _ ⫶ enc (List.ofFn _)
  simp only [enc_eq_list, List.map_ofFn]; rfl

theorem Placed.enc_numbered_step {n : ℕ} (s : Placed n G ⊕ Fin n) : enc (s.map numbered Fin.val) = enc s := by
  cases s
  exacts [congrArg (BinaryTree.nil ⫶ ·) (enc_numbered _), rfl]

/-! ## Templates and circuits are determined by their codes -/

variable [Enc.Injective G]

instance {n : ℕ} : Enc.Injective (Placed n G) :=
  ⟨fun ⟨g, q, _⟩ ⟨g', q', _⟩ h => by
    obtain ⟨rfl, same⟩ := Prod.mk.inj (Enc.Injective.inj (α := G × List (Fin n)) h)
    cases List.ofFn_injective same
    rfl⟩

instance {w r : ℕ} : Enc.Injective (Template.Step w r G) := ⟨fun a b h => by
  cases a <;> cases b <;> injection h with h₁ h₂ <;> cases Enc.Injective.inj (α := ℕ) h₁ <;>
    cases Enc.Injective.inj h₂ <;> rfl⟩

instance : Enc.Injective (Template G) := ⟨fun ⟨w, r, l⟩ ⟨w', r', l'⟩ h => by
  injection h with h₁ h
  injection h with h₂ h
  cases List.replicate_left_injective () (Enc.Injective.inj h₁)
  cases List.replicate_left_injective () (Enc.Injective.inj h₂)
  cases Enc.Injective.inj h
  rfl⟩

instance : Enc.Injective (QuantumCircuit G) := ⟨fun ⟨a, o, w, l⟩ ⟨a', o', w', l'⟩ h => by
  injection h with h₁ h
  injection h with h₂ h
  injection h with h₃ h
  cases List.replicate_left_injective () (Enc.Injective.inj h₁)
  cases List.replicate_left_injective () (Enc.Injective.inj h₂)
  cases List.replicate_left_injective () (Enc.Injective.inj h₃)
  cases Enc.Injective.inj h
  rfl⟩

end QL

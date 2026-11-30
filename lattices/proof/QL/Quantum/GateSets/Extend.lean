/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.GateSets.Words.Machine
public import QLStatement.Base.Model.Access

/-! # Larger sets of gates

A circuit over a set of gates is a circuit over every larger set. -/

public section

namespace QL

/-- The gates of `G` are gates of `G'`, with the same qubits, controls and matrices. -/
structure Gates.Inclusion (G G' : Type) [Gates G] [Gates G'] [Matrices G] [Matrices G'] : Type where
  gate : G → G'
  arity : ∀ g, arity (gate g) = arity g
  control : ∀ g j, control (gate g) j = control g (j.cast (arity g))
  mat : ∀ g x y, Matrices.mat (gate g) x y = Matrices.mat g (x.cast (arity g)) (y.cast (arity g))

section Inclusion

variable {w : ℕ} {G G' : Type} [Gates G] [Gates G'] [Gates.Matrices G] [Gates.Matrices G'] (ι : Gates.Inclusion G G')

namespace Placed

variable (p : Placed w G)

/-- The same gate on the same qubits, as a gate of the larger set. -/
@[expose]
def over : Placed w G' := ⟨ι.gate p.gate, p.qubit ∘ Fin.cast (ι.arity _), p.distinct.comp (Fin.cast_injective _)⟩

@[simp] theorem op_over : (p.over ι).operator = p.operator := op_cast _ (ι.mat _) p.distinct

@[simp] theorem target_over : Common.target (p.over ι) = Common.target p := by
  ext q
  simp only [Common.mem_target, over, ι.control]
  exact (finCongr (ι.arity p.gate)).exists_congr fun _ => .rfl

end Placed

namespace Common.QuantumCircuit

variable (C : QuantumCircuit G)

/-- The same circuit, over the larger set of gates. -/
@[expose, reducible] def over : QuantumCircuit G' :=
  ⟨C.inputQubits, C.outputQubits, C.otherQubits, C.steps.map (Sum.map (·.over ι) id)⟩

@[simp] theorem wf_over : (C.over ι).WellFormed ↔ C.WellFormed := by
  have input : (∀ g, .inl g ∈ (C.over ι).steps → ∀ q ∈ target g, C.inputQubits ≤ q) ↔
      ∀ g, .inl g ∈ C.steps → ∀ q ∈ target g, C.inputQubits ≤ q := by
    simp
  have measured {n : ℕ} (s s' : Placed n G ⊕ Fin n) :
      (∀ q g, s.map (·.over ι) id = .inr q → s'.map (·.over ι) id = .inl g → q ∉ target g) ↔
        ∀ q g, s = .inr q → s' = .inl g → q ∉ target g := by
    cases s <;> cases s' <;> simp
  exact ⟨fun h => ⟨input.1 h.input, (List.pairwise_map.1 h.measured).imp (measured ..).1⟩,
    fun h => ⟨input.2 h.input, List.pairwise_map.2 (h.measured.imp (measured ..).2)⟩⟩

private theorem branches_map_over (l : List (Placed w G ⊕ Fin w)) (ψ : BitVec w → ℂ) :
    branches (l.map (Sum.map (·.over ι) id)) ψ = branches l ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons s l ih => cases s <;> simp [branches, ih]

@[simp] theorem law_over : (C.over ι).law = C.law := by
  have prob_eq : (C.over ι).prob = C.prob := by
    funext x y
    simp only [prob, branches_map_over]
    rfl
  funext x
  simp only [law, prob_eq]

end Common.QuantumCircuit

end Inclusion

/-- A circuit over the gates of the machine is a circuit over the standard set `machine`. -/
@[expose] noncomputable def GateSet.toMachine : Gates.Inclusion Crypto.Gate machine.Gate where
  gate g := (match g with | .x => 0 | .h => 1 | .s => 2 | .t => 3 | .cnot => 4 | .ccx => 5 : Fin 8)
  arity g := by cases g <;> rfl
  control g j := by
    have keeps γ j := (control_iff_keeps γ j).symm
    refine Bool.eq_iff_iff.2 ((@decide_eq_true_iff _ (_)).trans ?_)
    cases g
    exacts [keeps .x j, keeps .h j, keeps .s j, keeps .t j, keeps .cnot j, keeps .ccx j]
  mat g := by cases g <;> exact fun _ _ => rfl

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Model.Quantum

/-! TRUSTED. A circuit without the qubits outside its registers on which no gate acts. -/

public section

namespace QL.Common.QuantumCircuit

open Crypto

variable {G : Type} [Gates G]

/-- The qubits on which the gates act. -/
@[expose] def touched (C : QuantumCircuit G) : List ℕ := C.gates.flatMap fun g => List.ofFn fun j => (g.qubit j : ℕ)

/-- The further qubits on which some gate acts, numbered among the further qubits. -/
@[expose] def used (C : QuantumCircuit G) : List ℕ :=
  (List.range C.otherQubits).filter fun j => C.inputQubits + C.outputQubits + j ∈ C.touched

/-- The number of further qubits on which some gate acts. -/
@[expose] def usedCount (C : QuantumCircuit G) : ℕ := C.used.length

/-- The new number of a qubit that is kept. -/
@[expose]
def renumber (C : QuantumCircuit G) (q : ℕ) : ℕ := if q < C.inputQubits + C.outputQubits then q
  else C.inputQubits + C.outputQubits + C.used.idxOf (q - (C.inputQubits + C.outputQubits))

variable {C : QuantumCircuit G}

theorem mem_used {g} (hg : g ∈ C.gates) (j) (h : ¬(g.qubit j : ℕ) < C.inputQubits + C.outputQubits) :
    (g.qubit j : ℕ) - (C.inputQubits + C.outputQubits) ∈ C.used := by
  have := (g.qubit j).2
  refine List.mem_filter.2 ⟨List.mem_range.2 (by omega), decide_eq_true ?_⟩
  rw [Nat.add_sub_cancel' (not_lt.1 h)]
  exact List.mem_flatMap.2 ⟨g, hg, List.mem_ofFn.2 ⟨j, rfl⟩⟩

theorem renumber_lt {g} (hg : g ∈ C.gates) (j) :
    C.renumber (g.qubit j) < C.inputQubits + C.outputQubits + C.usedCount := by
  unfold renumber; split
  · omega
  · exact Nat.add_lt_add_left (List.idxOf_lt_length_iff.2 (mem_used hg j ‹_›)) _

theorem renumber_injective {g} (hg : g ∈ C.gates) : Function.Injective fun j => C.renumber (g.qubit j) :=
  fun j k e => by
  refine g.distinct (Fin.ext ?_)
  simp only [renumber] at e
  split_ifs at e with h h' h'
  · exact e
  · omega
  · omega
  · have := (List.idxOf_inj (mem_used hg j h)).1 (Nat.add_left_cancel e); omega

/-- The gate on the qubits that are kept. -/
@[expose] def trimGate (g : {g // g ∈ C.gates}) : Placed (C.inputQubits + C.outputQubits + C.usedCount) G :=
  ⟨g.1.gate, fun j => ⟨C.renumber (g.1.qubit j), renumber_lt g.2 j⟩,
    fun _ _ e => renumber_injective g.2 (congrArg Fin.val e)⟩

/-- The gates, on the qubits that are kept. -/
@[expose] def trimSteps (C : QuantumCircuit G) :
    List (Placed (C.inputQubits + C.outputQubits + C.usedCount) G ⊕
      Fin (C.inputQubits + C.outputQubits + C.usedCount)) :=
  C.gates.attach.map fun g => .inl (trimGate g)

/-- The circuit without its measurements and without the further qubits on which no gate acts. -/
@[expose, reducible] def trim (C : QuantumCircuit G) : QuantumCircuit G :=
  ⟨C.inputQubits, C.outputQubits, C.usedCount, C.trimSteps⟩

end QL.Common.QuantumCircuit

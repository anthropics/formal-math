/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Composition.TwoRequests
public import QL.Quantum.Closings.Oracles

/-! # Programs and templates with given circuits: the oracles exist and the notions say something -/

public section

namespace QL

open Crypto Common

/-! ## The oracles exist -/

namespace Common.QuantumCircuit

variable {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] {C D : QuantumCircuit G}

variable [Spelling G] (hC : C.WellFormed) (hD : D.WellFormed) (E : HEnv) [Spelling.Sound G E]

include hC hD E in
/-- CONSISTENCY: the oracles of which `CallingTwo` speaks exist. -/
theorem total_servingTwo [mode : HMode] [Phase] [Hosts G] (allow : mode.allow) : (P03.servingTwo C D).Total :=
  ⟨fun R => ⟨_, law_jobTwo_mem hC hD E allow R⟩⟩

end Common.QuantumCircuit

/-! ## Two subroutines -/

namespace Common.QuantumCircuit

open Function

variable {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] {C D : QuantumCircuit G} [Spelling G] [HMode] [Phase]
  [Hosts G] {E : HEnv} [Spelling.Sound G E] (hC : C.WellFormed) (hD : D.WellFormed)

/-- CONSISTENCY of `pairBox`: a call of the first subroutine does what `C` does. -/
theorem alike_callFirst :
    ((HUnit.callFirst C.inputQubits C.outputQubits D.inputQubits D.outputQubits).box (mode := HMode.all.both)
      (ph := .all)
    HUnit.wf_callFirst (pairBox hC hD E)).Alike (C.box hC C.blank E) :=
  (HUnit.box_callFirst hC.left hD.right (.empty E)).symm ▸
    (HUnit.alike_spreadOn (hC.unit 0 0) (Fin.castAdd_injective ..) injective_id (β := .empty E) rfl).of_emb
      (emb_unit hC)

/-- CONSISTENCY of `pairBox`: a call of the second subroutine does what `D` does. -/
theorem alike_callSecond :
    ((HUnit.callSecond C.inputQubits C.outputQubits D.inputQubits D.outputQubits).box (mode := HMode.all.both)
      (ph := .all)
    (HUnit.wf_callSecond trivial) (pairBox hC hD E)).Alike (D.box hD D.blank E) :=
  (HUnit.box_callSecond (mode' := .all) trivial hC.left hD.right (.empty E)).symm ▸
    (HUnit.alike_spreadOn (hD.unit 0 0) (Fin.natAdd_injective ..) injective_id (β := .empty E) rfl).of_emb
      (emb_unit hD)

end Common.QuantumCircuit

/-- CONSISTENCY: the circuit that is written out has room for all copies of both circuits. -/
theorem P03.Marked.Copied.le_length {G : Type} [Gates G] {C D : Common.QuantumCircuit G} [Gates.Matrices G]
    {M : Marked G} {U : Common.QuantumCircuit G} (h : M.Copied C D U) :
    M.calls false * C.gates.length + M.calls true * D.gates.length ≤ U.gates.length := by
  obtain ⟨inv, cell, Z, -, -, -, -, written⟩ := h
  have copy k : (C.beside D k).gates.length = bif k then D.gates.length else C.gates.length := by
    rw [QuantumCircuit.gates_beside]
    cases k <;> exact List.length_map _
  rw [← List.length_map (as := U.gates) (listed Fin.val), written, calls, calls]
  induction M.steps with
  | nil => simp
  | cons s l ih =>
    rw [List.flatMap_cons, List.length_append, List.countP_cons, List.countP_cons, add_mul, add_mul,
      add_add_add_comm, add_comm (List.length _)]
    refine add_le_add ih ?_
    obtain ⟨_ | ⟨_ | _⟩ | _ | _, _ | _⟩ := s <;> simp [copy]

/-! ## The notions for programs -/

section
variable {G G' α γ : Type} [Gates G] [Gates.Matrices G] [Gates G'] [Gates.Matrices G'] [Enc G'] [Enc α] [Enc γ] {x : α}

/-- CONSISTENCY. `p` is at most a probability, so at most `1`. -/
theorem Common.QRunner.Finds.le_one {R : QRunner} {u : ℕ} {good : γ → Prop} {p : ℝ} (h : R.Finds u x good p) : p ≤ 1 :=
  QuantumTime.le_one h

/-- CONSISTENCY. The notion is not vacuous: it fails for the property `⊥`, which no law has. -/
theorem Common.BitwiseOracleProgram.not_coherent_bot [Enc.Injective G'] {P : BitwiseOracleProgram} {u : ℝ} {w : ℕ}
    {C : QuantumCircuit G} {Q N} : ¬P.Coherent (γ := γ) u x w C G' Q N ⊥ :=
  fun h => P.not_runs_bot u _ h.runs

end

namespace Expand

variable {G α γ : Type} [Gates G] [Gates.Matrices G] [Enc G] [Enc α] [Enc γ] {P P₀ : PolyOracleProgram} {e N Q : ℕ}
  {Z : Glue G} {width : Crypto.LenExpr} {ξ : α} {D : Common.QuantumCircuit G} {σ : Crypto.QState D.otherQubits}
  {E : List (Template G) → Prop}

private theorem not_relays_bot {ρ ω κ u told W input input' size spent time} :
    ¬P.Relays (γ := γ) ρ ω P₀ Z D σ κ u told W input input' size spent time E ⊥ := fun h =>
  have ⟨K, hK⟩ := h.1.oracle
  have ⟨_, no, _⟩ := h.1.output K hK
  no

/-- CONSISTENCY: there are words that give the input and an oracle that runs circuits. -/
theorem not_unrolls_bot : ¬P.Unrolls (γ := γ) e Z width P₀ ξ D σ N E ⊥ := fun h =>
  have ⟨input, given⟩ := exists_gives (x := ξ) (Nat.le_mul_of_pos_left _ (by decide))
  not_relays_bot (h _ input given)

@[inherit_doc not_unrolls_bot]
theorem not_unrollsPerCall_bot : ¬P.UnrollsPerCall (γ := γ) e Z width P₀ ξ D σ N Q E ⊥ := fun h =>
  have ⟨input, given⟩ := exists_gives (x := ξ) (Nat.le_mul_of_pos_left _ (by decide))
  not_relays_bot (h _ input given)

end Expand

/-- CONSISTENCY of `runFrom`: on no qubits it is `Prog.run`. -/
theorem runFrom_empty {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} {O : Oracle ar} {R : QOracle ar}
    {P : Prog Ω Ξ} {ps : List ℕ} {T m : ℕ} {input : List Word} :
    runFrom ar O R P ⟨0, .basis 0⟩ ps T input m = P.run ar O R ps T input m := rfl

/-- CONSISTENCY of `spelt`: the code of a tree, with any further bits, spells the tree. -/
theorem BinaryTree.spelt_ser (t : BinaryTree) (l : List Bool) : spelt (t.prefixCode ++ l) = t :=
  BinaryTree.eq_of_prefixCode (fun i hi => (spelt_spec _ i hi).symm) fun _ hi => List.getD_append _ _ _ _ hi

end QL

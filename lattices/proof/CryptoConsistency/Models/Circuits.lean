/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Circuits
public import Crypto.Quantum.Kraus
import CryptoConsistency.Strings.Input
import Crypto.Words.Memory
public import Crypto.Util.Omega

/-! # Facts on placed gates, circuits and descriptions

The amplitudes of `ConsistencyDefs/Circuits` are the library's `Ket`. -/

namespace Crypto.Complexity

open Matrix Quantum

variable {m N : ℕ}

/-! ## Placed gates -/

/-- A gate and the numbers of its wires. -/
public abbrev RawGate : Type := Gate × List ℕ

namespace Placed

/-- The gate without the proofs on its wires. -/
@[expose] public def raw (p : Placed m) : RawGate := (p.gate, List.ofFn fun j => (p.wires j : ℕ))

/-- The same gate with its wires renamed by `e`. -/
@[expose] public def move (p : Placed m) (e : Fin m → Fin N) (he : e.Injective) : Placed N :=
  ⟨p.gate, e ∘ p.wires, he.comp p.inj⟩

/-- CNOT with control `a` and target `b`. -/
@[expose] public def cnot (a b : Fin m) (h : a ≠ b) : Placed m :=
  ⟨.cnot, ![a, b], by simp [Function.Injective, Fin.forall_fin_succ, h, h.symm]⟩

/-- The gate applied to a state. -/
@[expose] public noncomputable def apply (p : Placed m) (ψ : Ket m) : Ket m := p.unitary *ᵥ ψ

/-- The map on basis states of a gate that permutes them (the identity for H, S, T). -/
@[expose] public def perm (p : Placed m) : BitVec m → BitVec m := gateMap p.gate p.wires

variable (p : Placed m) (ψ : Ket m)

theorem unitary_isometry : p.unitaryᴴ * p.unitary = 1 := onQubits_unitary p.inj (gate_mat_unitary p.gate)

/-- The amplitudes after a gate, as a sum over the values of its wires. -/
public theorem apply_apply (y : BitVec m) :
    p.apply ψ y = ∑ v, p.gate.mat (pick p.wires y) v * ψ (setBits p.wires v y) :=
  onQubits_mul_apply p.inj _ (Matrix.of fun y (_ : Unit) => ψ y) y ()

/-- On density operators a placed gate is the gate step of the machine. -/
public theorem proj_apply : proj (p.apply ψ) = (onQubits p.gate.mat p.wires).conj (proj ψ) := (conj_proj ..).symm

/-- The map on basis states is an involution. -/
public theorem perm_perm (y : BitVec m) : p.perm (p.perm y) = y := by
  obtain ⟨g, q, hq⟩ := p
  cases g <;> first | rfl | exact gateMap_gateMap (by simp) q hq y

/-- A gate that permutes basis states permutes amplitudes. -/
public theorem apply_of_permutes (hp : p.gate = .x ∨ p.gate = .cnot ∨ p.gate = .ccx) :
    p.apply ψ = fun y => ψ (p.perm y) := by
  rw [apply, unitary, onQubits_gateMap hp p.inj, classicalU_mulVec (π := gateMap p.gate p.wires) p.perm_perm]; rfl

end Placed

namespace QCirc

/-! ## Lists of gates -/

/-- The first gate is applied first. -/
public theorem operator_cons_mulVec (p : Placed m) (ps : List (Placed m)) (ψ : Ket m) :
    operator (p :: ps) *ᵥ ψ = operator ps *ᵥ p.apply ψ :=
  (mulVec_mulVec ..).symm

/-- The operator of a list of gates is an isometry. -/
public theorem operator_isometry (ps : List (Placed m)) : (operator ps)ᴴ * operator ps = 1 := by
  induction ps with
  | nil => simp [operator]
  | cons p ps ih => exact mul_isometry ih p.unitary_isometry

/-! ## Input and output -/

variable (C : QCirc) (x : List Bool)

/-- The final state has norm 1. -/
public theorem nsq_final : nsq (C.final x) = 1 :=
  (nsq_mulVec_of_isometry _ (operator_isometry _) _).trans (nsq_pi_single _)

/-- An output of one bit is read on wire 0. -/
public theorem prob_eq (b : Bool) : C.prob x b = ∑ z with z.getLsbD 0 = b, ‖C.final x z‖ ^ 2 := by
  simp only [outProb, BitVec.setWidth_one, BitVec.ofBool_eq_iff_eq]

/-- Wire 0 reads one bit or the other. -/
public theorem prob_not (b : Bool) : C.prob x (!b) = 1 - C.prob x b := by
  have total : ∑ b, C.prob x b = 1 := by
    simp only [prob_eq]
    exact (Finset.sum_fiberwise ..).trans (C.nsq_final x)
  rw [Fintype.sum_bool] at total
  cases b
  exacts [eq_sub_of_add_eq total, eq_sub_of_add_eq' total]

/-! ## Descriptions -/

/-- The words of a list of gates. -/
@[expose] public def rawWords (gs : List RawGate) : List Word := gs.flatMap fun g => gateWords g.1 g.2

/-- A description, by the raw gates. -/
public theorem words_eq : C.words = unary C.width ++ (rawWords (C.gates.map Placed.raw) ++ [0]) := by
  rw [words, rawWords, List.flatMap_map, List.append_assoc]; rfl

/-- A number in unary takes one word more than its value. -/
@[simp] public theorem length_unary (i : ℕ) : (unary i).length = i + 1 := by simp [unary]

/-- A description is longer than the circuit is large. -/
public theorem size_lt_length_words : C.size < C.words.length := by
  have := List.length_nsmul_le_sum (C.gates.map fun p => (gateWords p.raw.1 p.raw.2).length) 1
    (List.forall_mem_map.2 fun _ _ => Nat.succ_pos _)
  simp only [words, size, List.length_append, length_unary, List.length_flatMap, Placed.raw, List.length_map,
    smul_eq_mul] at *
  omega

/-- A description has 64 bits a word. -/
public theorem length_descBits : C.descBits.length = 64 * C.words.length := length_bitList _

/-- So it has more bits than the circuit is large. -/
public theorem size_le_length_descBits : C.size ≤ C.descBits.length := by
  have := C.size_lt_length_words
  rw [length_descBits]; omega

/-- Bit `i` of a description is bit `i % 64` of its word `i / 64`. -/
public theorem descBits_getElem (i : ℕ) (hi : i < C.descBits.length) :
    C.descBits[i] = (C.words[i / 64]'(by rw [length_descBits] at hi; omega)).getLsbD (i % 64) := by
  rw [length_descBits] at hi
  simp [descBits, getLsbD_wordsBits, -BitVec.getLsbD_eq_getElem, wordBits, hi, show i / 64 < C.words.length by omega]

end QCirc

end Crypto.Complexity

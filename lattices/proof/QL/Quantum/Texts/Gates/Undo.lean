/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import QL.Quantum.Texts.Gates.Kit

/-! # The inverse of a word over the gates of the machine -/

public section

namespace QL

open Crypto Crypto.Quantum Matrix Ket Common

variable {n : ℕ}

/-- S is undone by three S gates, T by seven T gates; the other gates of the machine are their own inverses. -/
@[expose] def Placed.undo (p : Placed n) : List (Placed n) :=
  if p.gate = .s then .replicate 3 p else if p.gate = .t then .replicate 7 p else [p]

/-- The gates are undone in the reverse order. -/
@[expose] def Placed.undoAll (l : List (Placed n)) : List (Placed n) := l.reverse.flatMap undo

open GateSet in
private theorem Placed.circuitOp_undo (p : Placed n) : circuitOperator p.undo = p.operatorᴴ := by
  have inverse (i : Fin 8) {q : Fin (machine.arity i) → Fin n} (hq : q.Injective) :
      circuitOperator (List.flatMap GateSet.native
        [⟨machineInv i, _, hq.comp (Fin.cast_injective (machine_adjoint i).1)⟩]) = (onQubits (machine.mat i) q)ᴴ := by
    rw [circuitOp_native, circuitOperator, circuitOperator, Matrix.one_mul, onQubits_conjTranspose]
    exact Placed.op_cast (G := machine.Gate) _ (machine_adjoint i).2 hq
  obtain ⟨g, q, hq⟩ := p
  cases g
  exacts [inverse 0 hq, inverse 1 hq, inverse 2 hq, inverse 3 hq, inverse 4 hq, inverse 5 hq]

theorem Placed.circuitOp_undoAll (l : List (Placed n)) : circuitOperator (undoAll l) = (circuitOperator l)ᴴ := by
  induction l with
  | nil => exact conjTranspose_one.symm
  | cons p l ih =>
    rw [undoAll, List.reverse_cons, List.flatMap_append, circuitOp_append, ← undoAll, ih, List.flatMap_singleton,
      circuitOp_undo, circuitOperator, conjTranspose_mul]

/-- `U` or `V` on the second qubit, as the first one holds `0` or `1`. -/
private def either (U V : Matrix (BitVec 1) (BitVec 1) ℂ) : Matrix (BitVec 2) (BitVec 2) ℂ := .of fun x y =>
  if x[0] = y[0] then (if x[0] then V else U) (x.extractLsb' 1 1) (y.extractLsb' 1 1) else 0

private theorem two_qubits (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by decide +revert

private theorem either_mul (U V U' V' : Matrix (BitVec 1) (BitVec 1) ℂ) :
    either U V * either U' V' = either (U * U') (V * V') := by
  have all : (Finset.univ : Finset (BitVec 2)) = {0#2, 1#2, 2#2, 3#2} := by decide
  ext x y
  obtain rfl | rfl | rfl | rfl := two_qubits x <;> obtain rfl | rfl | rfl | rfl := two_qubits y <;>
    simp +decide [either, mul_apply, all, sum_bv1]

private theorem onQubits_second (U : Matrix (BitVec 1) (BitVec 1) ℂ) :
    onQubits U (fun _ => (1 : Fin 2)) = either U U := by
  have read (x : BitVec 2) : pick (fun _ : Fin 1 => (1 : Fin 2)) x = x.extractLsb' 1 1 := by decide +revert
  have agree (x y : BitVec 2) : AgreeOff (fun _ : Fin 1 => (1 : Fin 2)) x y ↔ x[0] = y[0] := by decide +revert
  ext x y
  simp only [onQubits, either, of_apply, read, agree, ite_self]

/-- `H = S H T X T⁻¹ H S⁻¹`. -/
private theorem turned_not : let A := Crypto.Gate.s.mat * Crypto.Gate.h.mat * Crypto.Gate.t.mat
    A * Crypto.Gate.x.mat * Aᴴ = Crypto.Gate.h.mat := by
  have root : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have inverse : (√2 : ℂ)⁻¹ = (√2 / 2 : ℝ) := by
    rw [← Complex.ofReal_inv, inv_eq_of_mul_eq_one_right (by linarith : √2 * (√2 / 2) = 1)]
  have half : √2 / 2 * (√2 / 2) = 1 / 2 := by linarith
  simp only [Crypto.Gate.mat, inverse]
  generalize √2 / 2 = r at half
  change (_ : Matrix (BitVec 1) (BitVec 1) ℂ) = _
  ext x y
  obtain rfl | rfl := x.eq_zero_or_eq_one <;> obtain rfl | rfl := y.eq_zero_or_eq_one <;>
    simp +decide [mul_apply, Crypto.Gate.numQubits, sum_bv1, classicalU, Complex.ext_iff] <;> grind

/-- PAPER. The text after P01 Definition A.8: the inverses of the six gates of the machine and the controlled Hadamard
gate are products of a bounded number of these six gates. -/
theorem GateSet.exists_machine_words : (∀ (n : ℕ) (p : Placed n), ∃ C : List (Placed n), C.length ≤ 7 ∧
    circuitOperator C = p.operatorᴴ) ∧ ∃ C : List (Placed 2),
      C.length ≤ 15 ∧ circuitOperator C = GateSet.controlledHadamard := by
  have short {n} (p : Placed n) : p.undo.length ≤ 7 := by
    unfold Placed.undo
    split_ifs <;> simp
  refine ⟨fun _ p => ⟨_, short p, p.circuitOp_undo⟩, ?_⟩
  have hq : Function.Injective fun _ : Fin 1 => (1 : Fin 2) := Function.injective_of_subsingleton _
  let turn : List (Placed 2) := [⟨.t, _, hq⟩, ⟨.h, _, hq⟩, ⟨.s, _, hq⟩]
  refine ⟨Placed.undoAll turn ++ ⟨.cnot, id, Function.injective_id⟩ :: turn, le_rfl, ?_⟩
  let A := Crypto.Gate.s.mat * Crypto.Gate.h.mat * Crypto.Gate.t.mat
  have turns : circuitOperator turn = either A A := by
    rw [← onQubits_second, onQubits_mul hq, onQubits_mul hq]
    exact congrArg (· * _ * _) (Matrix.one_mul _)
  have back : (either A A)ᴴ = either Aᴴ Aᴴ := by rw [← onQubits_second, onQubits_conjTranspose, onQubits_second]
  have flip : Placed.operator (⟨.cnot, id, Function.injective_id⟩ : Placed 2) = either 1 Crypto.Gate.x.mat := by
    refine (onQubits_id (n := 2) _).trans (Matrix.ext fun x y => ?_)
    obtain rfl | rfl | rfl | rfl := two_qubits x <;> obtain rfl | rfl | rfl | rfl := two_qubits y <;>
      simp +decide [either, Crypto.Gate.mat, classicalU, one_apply]
  have unitary : A * 1 * Aᴴ = 1 := by
    have each (g : Crypto.Gate) : IsUnitary g.mat := (Gates.Lawful.unitary g).1
    rw [Matrix.mul_one]
    exact mul_eq_one_comm.1 (((each .s).mul (each .h)).mul (each .t))
  rw [circuitOp_append, Placed.circuitOp_undoAll, circuitOperator, turns, back, flip, either_mul, either_mul, unitary,
    turned_not]
  ext x y
  obtain rfl | rfl | rfl | rfl := two_qubits x <;> obtain rfl | rfl | rfl | rfl := two_qubits y <;>
    simp +decide [either, GateSet.controlledHadamard, one_apply]

theorem Poly.placed_undoAll {Γ : Ctx} {n : Γ.ι → ℕ} {l : ∀ i, List (Placed (n i))} (h : Poly Γ l) :
    Poly Γ fun i => Placed.undoAll (l i) := by
  have gate : Poly (Γ.all fun i => Placed (n i)) fun p => p.2.1.gate := Poly.var.placed_gate
  exact h.list_reverse.list_flatMap (.ofAll ((gate.eq (.const _)).ite' (.list_replicate (.un_const 3) .var)
    ((gate.eq (.const _)).ite' (.list_replicate (.un_const 7) .var) (Poly.var.cons .nil))))

end QL

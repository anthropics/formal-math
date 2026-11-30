/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Bits
public import PaperDefs.Common.Circuits
public import QLStatement.Base.Model.Lawful
public import QL.Ket.Operator.Sequence
import QL.Data.Basic.Enc
public import PaperDetails.Common.Gates
public import PaperDetails.Common.Tree

/-! # The operator of a circuit -/

public section

namespace QL

open Crypto Matrix

@[simp] theorem Gates.arity_gate (g : Crypto.Gate) : Gates.arity g = g.numQubits := rfl

theorem Gates.arity_gate_le (g : Crypto.Gate) : Gates.arity g ≤ 3 := g.numQubits_le

@[simp] theorem Gates.mat_gate (g : Crypto.Gate) : Gates.Matrices.mat g = g.mat := rfl

instance Gates.lawfulMachine : Gates.Lawful Crypto.Gate where
  unitary g := Matrix.mem_unitaryGroup_iff'.2 (gate_mat_unitary g)
  keeps g := by
    cases g <;> simp +contextual [Gates.control, Crypto.Gate.mat, classicalU] <;> decide

instance (𝒢 : GateSet) : Enc.Injective 𝒢.Gate := inferInstanceAs (Enc.Injective (Fin 𝒢.card))

instance (𝒢 : GateSet) : Gates.Lawful 𝒢.Gate := ⟨𝒢.unitary, fun _ _ x y h => @of_decide_eq_true _ (_) h x y⟩

variable {n : ℕ} {G : Type} [Gates G]

theorem Common.mem_target {g : Placed n G} {q} : q ∈ target g ↔ ∃ j, Gates.control g.gate j = false ∧ g.qubit j = q :=
  .rfl

variable {q₁ : Fin 1 → Fin n} {q₂ : Fin 2 → Fin n} {q₃ : Fin 3 → Fin n} {h₁ : q₁.Injective} {h₂ : q₂.Injective}
  {h₃ : q₃.Injective}

@[simp] theorem Common.target_x : target (⟨.x, q₁, h₁⟩ : Placed n) = {q₁ 0} := by
  ext; simp [mem_target, Gates.control, eq_comm]

@[simp] theorem Common.target_h : target (⟨.h, q₁, h₁⟩ : Placed n) = {q₁ 0} := by
  ext; simp [mem_target, Gates.control, eq_comm]

@[simp] theorem Common.target_s : target (⟨.s, q₁, h₁⟩ : Placed n) = ∅ := by
  ext; simp [mem_target, Gates.control]

@[simp] theorem Common.target_t : target (⟨.t, q₁, h₁⟩ : Placed n) = ∅ := by
  ext; simp [mem_target, Gates.control]

@[simp] theorem Common.target_cnot : target (⟨.cnot, q₂, h₂⟩ : Placed n) = {q₂ 1} := by
  ext; simp [mem_target, Gates.control, Fin.exists_fin_succ, eq_comm]

@[simp] theorem Common.target_ccx : target (⟨.ccx, q₃, h₃⟩ : Placed n) = {q₃ 2} := by
  ext; simp [mem_target, Gates.control, Fin.exists_fin_succ, eq_comm]

theorem Common.target_comp {m : ℕ} (g : Placed n G) {e : Fin n → Fin m} (he : e.Injective) :
    target ⟨g.gate, e ∘ g.qubit, he.comp g.distinct⟩ = e '' target g := Set.image_comp e g.qubit _

variable [Gates.Matrices G]

theorem circuitOp_eq (l : List (Placed n G)) : circuitOperator l = wordProd Placed.operator l := by
  induction l <;> simp [circuitOperator, wordProd, *]

theorem circuitOp_append (l l' : List (Placed n G)) :
    circuitOperator (l ++ l') = circuitOperator l' * circuitOperator l := by simp [circuitOp_eq, wordProd]

theorem circuitOp_words {X : Type} (f : X → List (Placed n G)) (l : List X) :
    circuitOperator (l.flatMap f) = wordProd (fun x => circuitOperator (f x)) l := by
  simp only [circuitOp_eq, wordProd_flatMap]

theorem circuitOp_replicate (m : ℕ) (p : Placed n G) : circuitOperator (.replicate m p) = p.operator ^ m := by
  simp [circuitOp_eq, wordProd]

theorem foldl_op_mulVec (l : List (Placed n G)) (ψ : BitVec n → ℂ) :
    l.foldl (fun ψ g => g.operator *ᵥ ψ) ψ = circuitOperator l *ᵥ ψ := circuitOp_eq l ▸ foldl_mulVec ..

theorem onQubits_wordProd {X : Type} {m : ℕ} {e : Fin n → Fin m} (he : e.Injective)
    (U : X → Matrix (BitVec n) (BitVec n) ℂ) (l : List X) :
    onQubits (wordProd U l) e = wordProd (fun x => onQubits (U x) e) l :=
  map_wordProd U (F := (onQubits · e)) (onQubits_one e) (onQubits_mul he) l

theorem circuitOp_move {m : ℕ} {e : Fin n → Fin m} (he : e.Injective) (l : List (Placed n G)) :
    circuitOperator (l.map (·.move he)) = onQubits (circuitOperator l) e := by
  rw [circuitOp_eq, circuitOp_eq, onQubits_wordProd he, wordProd, List.map_map]
  exact congrArg (·.reverse.prod) (List.map_congr_left fun _ _ => (onQubits_onQubits he _).symm)

variable [Gates.Lawful G]

theorem Placed.isUnitary (g : Placed n G) : Ket.IsUnitary g.operator :=
  onQubits_unitary g.distinct (Gates.Lawful.unitary _).1

theorem circuitOp_isUnitary (l : List (Placed n G)) : Ket.IsUnitary (circuitOperator l) :=
  circuitOp_eq l ▸ .wordProd fun g _ => g.isUnitary

/-- A gate keeps the contents of the qubits that are not its targets. -/
theorem Placed.getElem_eq_of_op_ne_zero (g : Placed n G) {x y : BitVec n} (h : g.operator x y ≠ 0) {q : Fin n}
    (hq : q ∉ Common.target g) : x[q] = y[q] := by
  rw [operator, onQubits, of_apply] at h
  obtain ⟨agree, entry⟩ : AgreeOff g.qubit x y ∧ Gates.Matrices.mat g.gate (pick g.qubit x) (pick g.qubit y) ≠ 0 := by
    simpa using h
  by_cases used : ∃ j, g.qubit j = q
  · obtain ⟨j, rfl⟩ := used
    have control : Gates.control g.gate j := by simpa using fun e => hq ⟨j, e, rfl⟩
    exact (getElem_pick ..).symm.trans ((Gates.Lawful.keeps g.gate j _ _ control entry).trans (getElem_pick ..))
  · exact agree q fun j e => used ⟨j, e⟩

/-- A circuit keeps the contents of the qubits that are targets of none of its gates. -/
theorem getElem_eq_of_circuitOp_ne_zero {l : List (Placed n G)} {q : Fin n} (hq : ∀ g ∈ l, q ∉ Common.target g)
    {x y : BitVec n} (h : circuitOperator l x y ≠ 0) : x[q] = y[q] := by
  induction l generalizing y with
  | nil => exact congrArg (·[q]) (by_contra fun ne => h (one_apply_ne ne))
  | cons g l ih =>
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((mul_apply ..).symm.trans_ne h)
    exact (ih (fun g hg => hq g (.tail _ hg)) (left_ne_zero_of_mul hz)).trans
      (g.getElem_eq_of_op_ne_zero (right_ne_zero_of_mul hz) (hq g (.head _)))

end QL

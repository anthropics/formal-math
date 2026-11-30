/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Quantum.Lens
import QL.Quantum.Listing.Written.Counted
import QL.Quantum.Listing.Written.Gates
import Batteries.Data.BitVec.Lemmas
public import QLStatement.P01.Qubits
public import QLStatement.P01.Circuits.PartOne

/-! # The input enters a circuit only as a string that is added before and after it -/

public section

namespace QL.Consistency

open Crypto Matrix

variable {w k : ℕ} {G : Type} [Gates G] [Gates.Matrices G]

private theorem onQubits_not (j : Fin w) : onQubits Gate.x.mat (fun _ => j) = funMatrix (· ^^^ .twoPow w j) :=
  Quantum.onQubits_gateMap (g := .x) (.inl rfl) (Function.injective_of_subsingleton _)

private theorem circuitOp_nots (F : InputCircuit k G) {l : List (Fin F.n)} (nodup : l.Nodup) :
    circuitOperator (l.flatMap F.not) = funMatrix (· ^^^ .ofFnLE (Function.extend F.cell (· ∈ l) fun _ => false)) := by
  induction l with
  | nil =>
    have zero : BitVec.ofFnLE (Function.extend F.cell (· ∈ []) fun _ => false) = 0 := by
      ext j hj
      simp [BitVec.getElem_ofFnLE]
    rw [zero]
    simp [circuitOperator, funMatrix_id]
  | cons i l ih =>
    obtain ⟨new, nodup⟩ := List.nodup_cons.1 nodup
    simp only [List.flatMap_cons, circuitOp_append, ih nodup, (F.negates i).2, onQubits_not, funMatrix_mul,
      BitVec.xor_assoc]
    refine congrArg (fun mask => funMatrix (· ^^^ mask)) (BitVec.eq_of_getElem_eq fun j hj => ?_)
    simp only [BitVec.getElem_xor, BitVec.getElem_twoPow, BitVec.getElem_ofFnLE]
    by_cases cell : ∃ a, F.cell a = ⟨j, hj⟩
    · obtain ⟨a, same⟩ := cell
      have place : j = F.cell i ↔ a = i := by rw [← F.cell.injective.eq_iff, same, Fin.ext_iff]
      simp only [← same, F.cell.injective.extend_apply, place]
      grind
    · simp [Function.extend_apply' _ _ _ cell, show j ≠ F.cell i from fun same => cell ⟨i, Fin.ext same.symm⟩]

/-- The NOT gates write and erase the state `start`, on which the core carries out the printed circuit. -/
theorem circuitOp_gates (F : InputCircuit k G) (x : List Bool) : circuitOperator (F.gates x) =
    funMatrix (· ^^^ F.start x) * circuitOperator F.core * funMatrix (· ^^^ F.start x) := by
  have write := circuitOp_nots F ((List.nodup_finRange F.n).filter fun i : Fin F.n => x.getD i false)
  simp only [List.mem_filter, List.mem_finRange, true_and, Bool.decide_eq_true] at write
  simp only [InputCircuit.gates, circuitOp_append, write, InputCircuit.start]

/-- Outside the listed circuit there are at most two gates for each bit of the input: no stage of a printed circuit can
be hidden there. -/
theorem length_gates_le (F : InputCircuit k G) (x : List Bool) : (F.gates x).length ≤ F.core.length + 2 * F.n := by
  have write (l : List (Fin F.n)) : (l.flatMap F.not).length = l.length := by
    simp [List.length_flatMap, fun i => (F.negates i).1]
  have ones := (List.length_filter_le (fun i : Fin F.n => x.getD i false) _).trans_eq List.length_finRange
  simp only [InputCircuit.gates, List.length_append, write]
  omega

/-- The state that the circuit of Construction B.1 prepares lies on words that do not depend on the input; where the
other registers are as at the start, only `y` is left. -/
theorem state_of_carriesSteps [Means] {𝒢 : GateSet} {m : ℕ} {F : InputCircuit (wordBits * k * m) 𝒢.Gate} {X : Type}
    {input s} {A : X → Type} [∀ x, Enc (A x)] {v : ∀ x, A x} {R} (h : F.CarriesSteps input s v R) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (V : ∀ _, _ → Staged W W) (z : W) (out : ∀ _, _ → W → _)
      (rest : BinaryTree → W → BitVec F.qubits), PurifiesOn V z out R ∧ ∀ x, ∃ T : Finset _,
      let ψ t := (Regev.regevOn (s x) (V x) z (out x) (v x)).mat t ()
      (∀ t, ψ t ≠ 0 → t ∈ T) ∧
        circuitOperator (F.gates (input x)) *ᵥ Pi.single 0 1 = ∑ t ∈ T, ψ t • Pi.single (rest (enc t.1) t.2) 1 ∧
        ∀ t ∈ T, t.1.1 = 0 → t.2 = z →
          ∃ y : BitVec (wordBits * k * m), List.ofFn (registerValue y) = .ofFn t.1.2.val ∧
            rest (enc t.1) t.2 = 0#F.a ++ y := by
  obtain ⟨W, _, _, V, z, out, final, rest, pur, carries, ends⟩ := h
  refine ⟨W, _, _, V, z, out, rest, pur, fun x => ?_⟩
  obtain ⟨T, place, supp, placed, run⟩ := carries.2.exists_sum (run := fun g ψ => Placed.operator g *ᵥ ψ)
    (fun _ => (mulVecLin _).isLinear) (x := x) (a := ()) rfl
  choose parts joined using fun t => (Crypto.BitVec.append_bijective F.a _).2 (place t)
  have ends t (ht : t ∈ T) := ends x t (parts t).1 (parts t).2 ((placed t ht).trans (congrArg _ (joined t).symm))
  refine ⟨T, supp, ?_, fun t ht registers work => ⟨_, (ends t ht).1, (ends t ht).2.2 registers work⟩⟩
  rw [foldl_op_mulVec] at run
  rw [circuitOp_gates, ← mulVec_mulVec, ← mulVec_mulVec, funMatrix_mulVec_single, BitVec.ofNat_eq_ofNat,
    BitVec.zero_xor, run, mulVec_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [mulVec_smul, funMatrix_mulVec_single, ← (ends t ht).2.1, ← joined t]

open IntLat Sampler in
/-- A call with `DrawWithin` is answered by a circuit of Proposition 7.3 on at most `Q` qubits. -/
theorem qubits_le_of_drawWithin [Means] [Elimination] {𝒢 : GateSet} {P P' : Prog Empty Empty} {C : ℕ}
    (h : SamplesCircuit 𝒢 P C P') : ∃ F : SamplerFamily 𝒢 Unit drawSize, ∀ Q q, DrawWithin C Q q →
      ∃ T, WritesSampler 𝒢 P C P' F IsDraw (·.decoding) q (leafCount q) () T ∧
        (F q.m (leafCount q) ((), q.ε)).qubits ≤ Q :=
  h.imp fun _ written _ q ⟨pos, draw, le⟩ =>
    have writes := written q _ pos draw le_rfl
    ⟨_, writes, writes.2.2.1.trans le⟩

end QL.Consistency

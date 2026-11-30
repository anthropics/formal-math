/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Model.Quantum
import Batteries.Data.BitVec.Lemmas
public import QL.Tactic.Small

/-! # Classical advice can be written into a circuit -/

public section

namespace QL.Common.QuantumCircuit

open Crypto Matrix

private theorem getElem_foldl {w : ℕ} {l : List (Fin w)} (hl : l.Nodup) (h : BitVec w) (j : Fin w) :
    (l.foldl (fun h i => h ^^^ .twoPow w i) h)[j] = (h[j] ^^ decide (j ∈ l)) := by
  induction l generalizing h with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldl_cons, ih hl.2]
    by_cases e : j = i
    · simp [e, hl.1]
    · simp [e, Fin.val_ne_of_ne e]

section
variable {G : Type} [Gates G] (C : QuantumCircuit G) (s : BitVec C.otherQubits)

/-- Classical advice: the advice qubits hold the bit string `s`. -/
@[expose] def classicalAdvice : C.Advice := ⟨Pi.single s 1, by simp [Pi.single_apply, apply_ite]⟩

variable (g : G) (one : Gates.arity g = 1)

/-- The gate `g` on the `i`-th advice qubit. -/
@[expose] def gateAt (i : Fin C.otherQubits) : Placed (C.inputQubits + C.outputQubits + C.otherQubits) G :=
  ⟨g, fun _ => .natAdd _ i, fun _ _ _ => Fin.ext (by omega)⟩

/-- The circuit that first writes `s`, when `g` is the NOT gate. -/
@[expose] def wired : QuantumCircuit G :=
  ⟨C.inputQubits, C.outputQubits, C.otherQubits,
    ((List.finRange C.otherQubits).filter (s[·])).map (.inl <| C.gateAt g one ·) ++ C.steps⟩

variable [Gates.Matrices G] {g one} (not : ∀ x y, Gates.Matrices.mat g x y = Gate.x.mat (x.cast one) (y.cast one))

include not

private theorem op_gateAt (i : Fin C.otherQubits) :
    (C.gateAt g one i).operator = onQubits Gate.x.mat fun _ => .natAdd _ i := by
  have same {k} (one : k = 1) {U : Matrix (BitVec k) (BitVec k) ℂ} (not : ∀ x y, U x y = Gate.x.mat (x.cast one)
      (y.cast one)) (q : Fin (C.inputQubits + C.outputQubits + C.otherQubits)) : onQubits U (fun _ => q) =
        onQubits Gate.x.mat fun _ => q := by
    subst one
    exact congrArg (onQubits · _) (Matrix.ext not)
  exact same one not _

private theorem gateAt_single (i : Fin C.otherQubits) (x : List Bool) (h : BitVec C.otherQubits) :
    (C.gateAt g one i).operator *ᵥ Pi.single (C.join x [] h) 1 = Pi.single (C.join x [] (h ^^^ .twoPow _ i)) 1 := by
  rw [C.op_gateAt not]
  have e : C.join x [] (h ^^^ .twoPow _ i) = C.join x [] h ^^^ .twoPow _ (C.inputQubits + C.outputQubits + i) := by
    ext j hj
    simp only [join, BitVec.getElem_ofFnLE, BitVec.getElem_xor, BitVec.getElem_twoPow, BitVec.getLsbD_xor,
      BitVec.getLsbD_twoPow]
    grind
  rw [e, mulVec_single_one]
  ext u
  simp only [col_apply, Gate.mat, onQubits, classicalU, of_apply, Pi.single_apply]
  refine (ite_and ..).symm.trans (if_congr ⟨fun ⟨h₁, h₂⟩ => ?_, ?_⟩ rfl rfl)
  · ext j hj
    have := h₁ ⟨j, hj⟩
    have := congrArg (·[0]) h₂
    simp [pick, BitVec.getElem_ofFnLE, Fin.ext_iff] at *
    grind
  · rintro rfl
    refine ⟨fun j hj => ?_, ?_⟩
    · have := Fin.val_ne_of_ne (hj 0).symm
      simp_all
    · ext j hj
      obtain rfl := Nat.lt_one_iff.1 hj
      simp [pick, BitVec.getElem_ofFnLE]

private theorem branches_gateAt (l : List (Fin C.otherQubits)) (r) (x : List Bool) (h : BitVec C.otherQubits) :
    branches (l.map (.inl <| C.gateAt g one ·) ++ r) (Pi.single (C.join x [] h) 1) =
      branches r (Pi.single (C.join x [] (l.foldl (fun h i => h ^^^ .twoPow _ i) h)) 1) := by
  induction l generalizing h with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.cons_append, branches, C.gateAt_single not, ih, List.foldl_cons]

/-- Classical advice can be written into the circuit by NOT gates. -/
theorem wired_spec (h : C.WellFormed) : (C.wired s g one).WellFormed ∧ (C.wired s g one).size ≤ C.size + C.otherQubits ∧
    ∀ x, (C.wired s g one).law x = C.lawFrom (C.classicalAdvice s) x := by
  refine ⟨⟨fun g hg q hq => ?_, List.pairwise_append.2 ⟨?_, h.measured, ?_⟩⟩, ?_, fun x => ?_⟩
  · rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨i, -, ⟨⟩⟩ := List.mem_map.1 hg
      obtain ⟨_, -, rfl⟩ := hq
      exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    · exact h.input g hg q hq
  · exact List.pairwise_map.2 (List.pairwise_of_forall nofun)
  · exact List.forall_mem_map.2 fun _ _ _ _ => nofun
  · have := List.length_filter_le (s[·]) (List.finRange C.otherQubits)
    simp only [size, wired, List.length_append, List.length_map, List.length_finRange] at this ⊢
    omega
  · have e : ((List.finRange C.otherQubits).filter (s[·])).foldl (fun h i => h ^^^ .twoPow _ i) 0 = s := by
      ext j hj
      simpa using getElem_foldl ((List.nodup_finRange _).filter (s[·])) 0 ⟨j, hj⟩
    have single : ∑ h, Pi.single (C.join (.ofFn x) [] h) (Pi.single (M := fun _ => ℂ) s 1 h) =
        Pi.single (M := fun _ => ℂ) (C.join (.ofFn x) [] s) 1 := by
      rw [Finset.sum_eq_single s (fun _ _ ne => by simp [ne]) (by simp), Pi.single_eq_same]
    have : (C.wired s g one).prob x = C.probFrom (C.classicalAdvice s) x := funext fun y =>
      congrArg (fun l => (List.map _ l).sum) ((C.branches_gateAt not ..).trans (congrArg _ (e.symm ▸ single.symm)))
    unfold law
    rw [this]
    rfl

end

/-- PAPER. P02 Section 19.1; P03, for every set of gates of that section: the NOT gate `g` on the advice qubits `i` with
`s_i = 1` writes the classical advice `s` into the circuit, and the result, without quantum advice, has the law of the
circuit with the advice `|s⟩`. -/
theorem _root_.QL.GateSet.Standard.wired {𝒢 : GateSet} (standard : 𝒢.Standard) :
    ∃ g : 𝒢.Gate, Gates.HasMatrix g Gate.x.mat ∧
      ∀ (C : QuantumCircuit 𝒢.Gate) (s : BitVec C.otherQubits) (φ : C.Advice), C.WellFormed →
      φ.1 = Pi.single s 1 → ∃ l : List (Placed (C.inputQubits + C.outputQubits + C.otherQubits) 𝒢.Gate),
        l.map (fun p => (p.gate, List.ofFn p.qubit)) =
          ((List.finRange C.otherQubits).filter (s[·])).map (fun i => (g, [Fin.natAdd _ i])) ∧
        let D : QuantumCircuit 𝒢.Gate := ⟨C.inputQubits, C.outputQubits, C.otherQubits, l.map .inl ++ C.steps⟩
        D.WellFormed ∧ D.size ≤ C.size + C.otherQubits ∧ ∀ x, D.law x = C.lawFrom φ x := by
  obtain ⟨g, one, not⟩ := standard.basic .x (by simp)
  refine ⟨g, ⟨one, not⟩, fun C s φ h classical => ?_⟩
  obtain rfl : φ = C.classicalAdvice s := Subtype.ext classical
  have single : Gates.arity g = 1 := one
  refine ⟨((List.finRange C.otherQubits).filter (s[·])).map (C.gateAt g one), ?_, ?_⟩ <;> rw [List.map_map]
  · exact List.map_congr_left fun i _ => by simp [gateAt, List.ofFn_const, single]
  · exact C.wired_spec s not h

end QL.Common.QuantumCircuit

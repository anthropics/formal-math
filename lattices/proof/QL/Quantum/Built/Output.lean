/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.OneCircuit.Written
public import QL.Quantum.GateSets.Templates.Letters
public import QLStatement.Base.Tie.Given.Copies
import QL.Quantum.Built.Party.Device
import Batteries.Data.BitVec.Lemmas
public import QL.Ket.Operator.Embeds

/-! # The output of a circuit may lie on any qubits

In papers 2 and 3 (Sections 19.1 and 2.1) the output register is any fixed list of qubits; in `QuantumCircuit` it
is apart from the input and the advice. One CNOT gate for each output bit brings a circuit into this form. -/

public section

namespace QL.Consistency

open Crypto Matrix Common Density Deferred

variable {G : Type} [Gates G] [Gates.Matrices G] {n n' a w m : ℕ}

/-- The state `ρ`, its basis states renamed by `f`. -/
private noncomputable def renamed (f : BitVec n → BitVec n') (ρ : Crypto.QState n) : Crypto.QState n' :=
  funMatrix f * ρ * (funMatrix f)ᴴ

private theorem renamed_apply {f : BitVec n → BitVec n'} (inj : f.Injective) (ρ : Crypto.QState n) (u v) :
    renamed f ρ (f u) (f v) = ρ u v := by
  simp [renamed, mul_apply, funMatrix_apply, inj.eq_iff, apply_ite star]

private theorem renamed_single (f : BitVec n → BitVec n') (u v c) :
    renamed f (single u v c) = single (f u) (f v) c := by
  rw [renamed, Ket.funMatrix_mul_mul_conjTranspose, Finset.sum_eq_single u (fun _ _ ne => by simp [ne.symm]) (by simp),
    Finset.sum_eq_single v (fun _ _ ne => by simp [ne.symm]) (by simp), single_apply_same]

/-- The steps act on the qubits `e` as on the qubits alone. -/
private theorem evolve_move {e : Fin n → Fin n'} (he : e.Injective) (l : List (Placed n G ⊕ Fin n))
    (ρ : Crypto.QState n) :
    Common.QuantumCircuit.evolve (l.map (Sum.map (·.move he) e)) (renamed (setBits e · 0) ρ) =
      renamed (setBits e · 0) (Common.QuantumCircuit.evolve l ρ) := by
  induction l generalizing ρ with
  | nil => rfl
  | cons s l ih =>
    refine .trans (congrArg (Common.QuantumCircuit.evolve (l.map _)) ?_) (ih _)
    rcases s with g | q
    · have passes : Ket.Embeds (setBits e · 0) (g.move he).operator g.operator :=
        (congrArg (· * _) (onQubits_onQubits he _).symm).trans (onQubits_mul_setBits he g.operator 0)
      exact passes.conj ρ
    · have measured b : (renamed (setBits e · 0) ρ).measured (e q) b = renamed (setBits e · 0) (ρ.measured q b) := by
        ext u v
        simp only [renamed, Ket.funMatrix_mul_mul_conjTranspose, QState.measured, of_apply, Matrix.sum_apply,
          single_apply, Finset.ite_sum_zero]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases at_uv : setBits e x 0 = u ∧ setBits e y 0 = v
        · obtain ⟨rfl, rfl⟩ := at_uv
          simp [getElem_setBits_at he _ _ q rfl]
        · simp only [ite_eq_right at_uv, ite_self]
      simp only [Sum.map_inr, Sum.elim_inr, Density.Step.act, measured]
      simp only [renamed, Matrix.mul_add, Matrix.add_mul]

/-- Gates conjugate the state by their operator. -/
private theorem evolve_gates (l : List (Placed n G)) (ρ : Crypto.QState n) :
    Common.QuantumCircuit.evolve (l.map .inl) ρ = circuitOperator l * ρ * (circuitOperator l)ᴴ := by
  induction l generalizing ρ with
  | nil => simp [Common.QuantumCircuit.evolve, Density.StepList.act, circuitOperator]
  | cons g l ih => exact (ih _).trans (by simp [circuitOperator, Density.Step.act, QState.conj, Matrix.mul_assoc])

/-- The CNOT gate from `i` to `j`. -/
@[expose] def cnot [Cnot G] (i j : Fin n) (h : i ≠ j) : Placed n G :=
  ⟨Cnot.gate, ![i, j] ∘ Fin.cast Cnot.two, .comp
    (fun a b e => by fin_cases a <;> fin_cases b <;> simp_all [eq_comm]) (Fin.cast_injective _)⟩

/-- The number of a qubit after `m` output qubits have been put behind the input register. -/
@[expose] def past (m : ℕ) (i : Fin (a + 0 + w)) : Fin (a + m + w) := ⟨if i < a then i else i + m, by split <;> omega⟩

theorem past_injective : (past (a := a) (w := w) m).Injective := fun i j e => by
  simp only [past, Fin.ext_iff] at e ⊢
  split_ifs at e <;> omega

/-- The new output qubits. -/
@[expose] def slot (w : ℕ) (k : Fin m) : Fin (a + m + w) := ⟨a + k, by omega⟩

theorem past_ne_slot (i : Fin (a + 0 + w)) (k : Fin m) : past m i ≠ slot w k := fun e => by
  simp only [past, slot, Fin.ext_iff] at e
  split_ifs at e <;> omega

variable [Cnot G] (l : List (Placed (a + 0 + w) G ⊕ Fin (a + 0 + w))) (out : Fin m → Fin (a + 0 + w))

/-- The steps `l`, then the qubits `out` are copied to a new output register. -/
@[expose, reducible] def copied : Common.QuantumCircuit G :=
  ⟨a, m, w, l.map (Sum.map (·.move past_injective) (past m)) ++
  (List.finRange m).map fun k => .inl (cnot (past m (out k)) (slot w k) (past_ne_slot _ _))⟩

theorem size_copied : (copied l out).size = (⟨a, 0, w, l⟩ : Common.QuantumCircuit G).size + 2 * m := by
  simp [Common.QuantumCircuit.size]
  omega

private theorem target_cnot (tight : Tight G) {i j : Fin n} (h : i ≠ j) : target (cnot (G := G) i j h) ⊆ {j} := by
  rintro _ ⟨k, changes, rfl⟩
  obtain ⟨k, rfl⟩ := (finCongr (Cnot.two (G := G)).symm).surjective k
  fin_cases k
  · refine absurd (changes.symm.trans (tight _ _ fun x y ne => ?_)) Bool.false_ne_true
    exact Gates.Lawful.keeps Gate.cnot (0 : Fin 2) _ _ rfl (((Cnot.is (G := G)).2 x y).symm.trans_ne ne)
  · rfl

variable {l} in
theorem wf_copied (tight : Tight G) (h : (⟨a, 0, w, l⟩ : Common.QuantumCircuit G).WellFormed) :
    (copied l out).WellFormed := by
  have moved := h.relabel (past_injective (m := m)) fun q le => by simp only [past] at le ⊢; split <;> omega
  refine ⟨fun g hg q hq => (List.mem_append.1 hg).elim (moved.input g · q hq) fun hg => ?_, List.pairwise_append.2
    ⟨moved.measured, List.pairwise_map.2 (List.pairwise_of_forall fun _ _ _ _ => nofun), ?_⟩⟩
  · obtain ⟨k, -, ⟨⟩⟩ := List.mem_map.1 hg
    exact target_cnot tight _ hq ▸ Nat.le_add_right ..
  · rintro _ hs _ hs' q g rfl rfl hq
    obtain ⟨_ | p, -, ⟨⟩⟩ := List.mem_map.1 hs
    obtain ⟨k, -, ⟨⟩⟩ := List.mem_map.1 hs'
    exact past_ne_slot p k (target_cnot tight _ hq)

/-- The basis state `z` with the bits of the qubits `out` in the new register. -/
private def shown (z : BitVec (a + 0 + w)) : BitVec (a + m + w) :=
  xored ((List.finRange m).map (slot w)) ((List.finRange m).map fun k => z[out k]) (setBits (past m) z 0)

private theorem shown_past (z) (i) : (shown out z)[past m i] = z[i] := by
  rw [shown, getElem_xored_of_notMem (by simpa using fun k => (past_ne_slot i k).symm)]
  exact getElem_setBits_at past_injective z 0 i rfl

private theorem shown_slot (z) (k) : (shown out z)[slot (a := a) w k] = z[out k] := by
  have nodup : ((List.finRange m).map (slot (a := a) w)).Nodup :=
    (List.nodup_finRange m).map fun k k' e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  have blank : (setBits (past m) z 0)[(slot (a := a) w k).1] = false :=
    (getElem_setBits_off _ _ _ _ fun i e => past_ne_slot i k (Fin.ext e)).trans (by simp)
  have added := getElem_xored_of_nodup nodup ((List.finRange m).map fun k => z[out k]) (setBits (past m) z 0) (j := k)
    (by simp)
  simp only [Fin.getElem_fin, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta, blank] at added
  exact added.trans (by simp)

private theorem copies_mul : circuitOperator ((List.finRange m).map fun k =>
      cnot (G := G) (past m (out k)) (slot w k) (past_ne_slot _ _)) * funMatrix (setBits (past m) · 0) =
    funMatrix (shown out) := by
  have listed :
      ((List.finRange m).map fun k => cnot (G := G) (past m (out k)) (slot w k) (past_ne_slot _ _)).map .gate =
      Density.StepList.cnots ((List.finRange m).map (past m ∘ out)) ((List.finRange m).map (slot w)) := by
    simp [Density.StepList.cnots, List.zip_map', List.filterMap_map, Function.comp_def, past_ne_slot, Step.cnot, cnot]
  rw [← Density.StepList.matrix_gates, listed, Density.StepList.matrix_copy
      (by simpa using fun k k' => (past_ne_slot _ k').symm),
    funMatrix_mul]
  simp only [List.map_map, Function.comp_def, Fin.getElem_fin, getElem_setBits_at past_injective _ _ _ rfl]
  rfl

private theorem evolve_copied (ρ) :
    Common.QuantumCircuit.evolve (copied l out).steps (renamed (setBits (past m) · 0) ρ) =
    renamed (shown out) (Common.QuantumCircuit.evolve l ρ) := by
  rw [Common.QuantumCircuit.evolve, List.map_append, Density.StepList.act, List.foldl_append, ← Density.StepList.act,
    ← Density.StepList.act, ← Common.QuantumCircuit.evolve, ← Common.QuantumCircuit.evolve, evolve_move,
    ← Function.comp_def Sum.inl, ← List.map_map, evolve_gates]
  simp only [renamed, ← copies_mul (G := G), conjTranspose_mul, Matrix.mul_assoc]

/-- At the start the new qubits are blank. -/
private theorem join_copied (x : List Bool) (h : BitVec w) : (copied l out).join x [] h =
    setBits (past m) ((⟨a, 0, w, l⟩ : Common.QuantumCircuit G).join x [] h) 0 := by
  refine (eq_setBits_iff past_injective ..).2 ⟨fun i hi => ?_, BitVec.eq_of_getElem_eq fun i hi => ?_⟩
  · dsimp only at i hi ⊢
    have low : ¬i.1 < a := fun lt => hi ⟨i, by omega⟩ (Fin.ext (by simp [past, lt]))
    have high : i.1 < a + m := not_le.1 fun le => hi ⟨i - m, by omega⟩ (Fin.ext (by simp only [past]; split <;> omega))
    simp [Common.QuantumCircuit.join, BitVec.getElem_ofFnLE, low, high]
  · rw [getElem_pick', Common.QuantumCircuit.join, Common.QuantumCircuit.join, BitVec.getElem_ofFnLE,
      BitVec.getElem_ofFnLE]
    by_cases lt : i < a
    · simp [past, lt]
    · simp [past, lt, show ¬i + m < a by omega, Nat.add_sub_add_right]

/-- Without further steps, the input register is copied to the output register. -/
theorem copied_ket (x : Fin a → Bool) : let C := copied (G := G) (a := a) (m := a) (w := 0) [] (Fin.cast rfl)
    circuitOperator C.gates *ᵥ Ket.ket (C.join (.ofFn x) [] 0) = Ket.ket (C.join (.ofFn x) (.ofFn x) 0) := by
  intro C
  let out : Fin a → Fin (a + 0 + 0) := Fin.cast rfl
  let z := (⟨a, 0, 0, []⟩ : Common.QuantumCircuit G).join (.ofFn x) [] 0
  have bit (k : Fin a) : z[out k] = x k := by simp [z, out, Common.QuantumCircuit.join, BitVec.getElem_ofFnLE]
  have gates : C.gates = (List.finRange a).map fun k => cnot (past a (out k)) (slot 0 k) (past_ne_slot _ _) := by
    simp [C, out, Common.QuantumCircuit.gates, List.filterMap_map, Function.comp_def]
  have result : shown out z = C.join (.ofFn x) (.ofFn x) 0 := by
    refine BitVec.eq_of_getElem_eq fun i hi => ?_
    by_cases lt : i < a
    · have kept := (shown_past out z (out ⟨i, lt⟩)).trans (bit ⟨i, lt⟩)
      simpa [C, out, past, lt, Common.QuantumCircuit.join, BitVec.getElem_ofFnLE] using kept
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 lt)
      have low : k < a := by omega
      have copy := (shown_slot out z ⟨k, low⟩).trans (bit ⟨k, low⟩)
      simpa [C, slot, low, Common.QuantumCircuit.join, BitVec.getElem_ofFnLE] using copy
  rw [join_copied, ← result, Ket.ket, Ket.ket, ← funMatrix_mulVec_single (setBits (past a) · 0),
    ← funMatrix_mulVec_single (shown out), mulVec_mulVec, gates, copies_mul]

/-- The output of the new circuit has the law of the outcomes of the qubits `out` at the end of `l`, for every input and
every state of the other qubits (by `Common.QuantumCircuit.lawWithState_state` also for advice that is a unit
vector). -/
theorem probM_copied (σ : (copied l out).State) (x : Fin a → Bool) (y : Fin m → Bool) :
    let C : Common.QuantumCircuit G := ⟨a, 0, w, l⟩
    (copied l out).probWithState σ x y = ∑ z with ∀ k, z[out k] = y k, (Common.QuantumCircuit.evolve l
      (∑ h, ∑ h', single (C.join (.ofFn x) [] h) (C.join (.ofFn x) [] h') (σ.1 h h')) z z).re := by
  intro C
  have inj : (shown out).Injective := fun z z' e =>
    BitVec.eq_of_getElem_eq fun i hi => (shown_past out z ⟨i, hi⟩).symm.trans (e ▸ shown_past out z' ⟨i, hi⟩)
  have start : ∑ h, ∑ h', single ((copied l out).join (.ofFn x) [] h) ((copied l out).join (.ofFn x) [] h')
      (σ.1 h h') = renamed (setBits (past m) · 0)
        (∑ h, ∑ h', single (C.join (.ofFn x) [] h) (C.join (.ofFn x) [] h') (σ.1 h h')) := by
    simp only [join_copied, ← renamed_single (setBits (past m) · 0)]
    simp only [renamed, Matrix.mul_sum, Matrix.sum_mul, C]
  rw [Common.QuantumCircuit.probWithState, start, evolve_copied, Finset.sum_filter]
  generalize Common.QuantumCircuit.evolve l _ = ρ
  rw [sum_join (C := copied l out) y fun u => (renamed (shown out) ρ u u).re]
  refine (Fintype.sum_of_injective _ inj _ _ (fun u hu => ?_) fun z => ?_).symm
  · have off (z) : shown out z ≠ u := fun e => hu ⟨z, e⟩
    simp [renamed, Ket.funMatrix_mul_mul_conjTranspose, Matrix.sum_apply, off]
  · rw [renamed_apply inj]
    have register (k : Fin m) : (shown out z).getLsbD (a + k) = z[out k] :=
      (BitVec.getLsbD_eq_getElem (slot w k).2).trans (shown_slot out z k)
    simp only [register]

/-- A set of gates that contains the CNOT gate can be used in `copied`, and its controls are as `wf_copied` asks. -/
theorem cnot_of_has {𝒢 : GateSet} (h : 𝒢.Has Gate.cnot.mat) : Nonempty (Cnot 𝒢.Gate) ∧ Tight 𝒢.Gate :=
  have ⟨g, two, mat⟩ := h
  ⟨⟨⟨g, two, mat⟩⟩, fun _ _ keeps => @decide_eq_true _ (_) keeps⟩

end QL.Consistency

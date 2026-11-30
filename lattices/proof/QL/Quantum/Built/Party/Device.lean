/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Copies.Template
public import QL.Quantum.Texts.Gates.Kit
public import QL.Quantum.Texts.Gates.Assemble
import Batteries.Data.BitVec.Lemmas
public import QL.Quantum.Built.Party.Enact
public import QL.Quantum.Texts.Close.Mixture

/-! # A circuit with measurements and advice as a given circuit: its unitary implementation `Device.called`, over the
gates and their inverses, has its output law -/

public section

namespace QL

open Crypto Quantum Matrix Ket

variable {G H : Type} [Gates G] [Gates.Matrices G] {n w : ℕ}

/-! ## The gates and their inverses -/

/-- The gates of `G` and, with the mark `true`, their inverses. -/
@[expose] def Gates.Signed (G : Type) : Type := G × Bool

namespace Gates.Signed

/-- The matrix of the gate or of its inverse. -/
@[expose] noncomputable def mat (g : Signed G) : Matrix (BitVec (Gates.arity g.1)) (BitVec (Gates.arity g.1)) ℂ :=
  bif g.2 then (Gates.Matrices.mat g.1)ᴴ else Gates.Matrices.mat g.1

open Classical in
/-- A qubit is a control of a gate if the gate does not change its content. -/
noncomputable instance : Gates (Signed G) :=
  ⟨fun g => Gates.arity g.1, fun g j => decide (∀ x y, g.mat x y ≠ 0 → x[j] = y[j])⟩

noncomputable instance : Gates.Matrices (Signed G) := ⟨mat⟩

open Classical in
instance [Gates.Lawful G] : Gates.Lawful (Signed G) where
  unitary
    | (g, false) => Gates.Lawful.unitary g
    | (g, true) => Unitary.star_mem (Gates.Lawful.unitary g)
  keeps _ _ x y control := of_decide_eq_true control x y

end Gates.Signed

namespace Density

open Gates (Signed)

/-- A step that is not a measurement as a gate. -/
@[expose] def Step.signed : Step w G → Placed w (Signed G) ⊕ Fin w
  | .gate g => .inl ⟨(g.gate, false), g.qubit, g.distinct⟩
  | .inverse g => .inl ⟨(g.gate, true), g.qubit, g.distinct⟩
  | .measure i => .inr i

private theorem circuitOp_signed (C : StepList w G) :
    circuitOperator ((C.map Step.signed).filterMap Sum.getLeft?) = C.matrix := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    rw [StepList.matrix_cons, ← ih]
    cases g
    exacts [rfl, congrArg _ (onQubits_conjTranspose ..).symm, (Matrix.mul_one _).symm]

/-- The step changes none of the qubits `S`. -/
private def Step.Spares (S : Set (Fin w)) (s : Step w G) : Prop := ∀ g, s.signed = .inl g → Disjoint (Common.target g) S

private theorem Step.spares_along {S : Set (Fin w)} {e : Fin n ↪ Fin w} (off : ∀ j, e j ∉ S) (s : Step n G) :
    (s.along e).Spares S := by
  intro g hg
  cases s <;> cases hg <;> exact Set.disjoint_left.2 fun _ ⟨_, _, e⟩ => e ▸ off _

private theorem Step.spares_cnot [Cnot G] {S : Set (Fin w)} {i j : Fin w} (h : i ≠ j) (off : j ∉ S) :
    (Step.cnot i j h : Step w G).Spares S := by
  rintro _ ⟨⟩
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨k, changes, rfl⟩
  obtain ⟨k, rfl⟩ := (finCongr (Cnot.two (G := G)).symm).surjective k
  fin_cases k
  · classical
    refine absurd (fun x y ne => ?_) (of_decide_eq_false changes)
    simpa using Gates.Lawful.keeps Gate.cnot (0 : Fin 2) _ _ rfl (((Cnot.is (G := G)).2 x y).symm.trans_ne ne)
  · exact off

private theorem StepList.spares_cnots [Cnot G] {S : Set (Fin w)} (l : List (Fin w)) {l' : List (Fin w)}
    (off : ∀ j ∈ l', j ∉ S) : ∀ s ∈ cnots (G := G) l l', s.Spares S := by
  simp only [cnots, List.mem_filterMap]
  rintro s ⟨p, hp, e⟩
  split at e <;> cases e
  exact Step.spares_cnot _ (off _ (List.of_mem_zip hp).2)

/-! ## The circuit on chosen qubits -/

theorem join_eq_setBits {G : Type} [Gates G] (C : Common.QuantumCircuit G) (x y : List Bool)
    (u : BitVec C.otherQubits) :
    C.join x y u = setBits (Fin.natAdd (C.inputQubits + C.outputQubits)) u (C.join x y 0) := by
  refine (eq_setBits_iff (Fin.natAdd_injective ..) ..).2 ⟨fun i hi => ?_, BitVec.eq_of_getElem_eq fun j hj => ?_⟩
  · have low : i.1 < C.inputQubits + C.outputQubits :=
      not_le.1 fun le => hi ⟨i - (C.inputQubits + C.outputQubits), by omega⟩ (Fin.ext (Nat.add_sub_cancel' le))
    simp [Common.QuantumCircuit.join, BitVec.getElem_ofFnLE, low]
  · simp [Common.QuantumCircuit.join, BitVec.getElem_ofFnLE, getElem_pick',
      show ¬C.inputQubits + C.outputQubits + j < C.inputQubits by omega, BitVec.getLsbD_eq_getElem hj]

namespace Device

variable [Cnot G] (D : Device G)

omit [Gates.Matrices G] [Cnot G] in
theorem a_le_width : D.adviceQubits ≤ D.width := (Nat.le_add_right ..).trans (Nat.le_add_right ..)

/-- The qubits outside `e` hold `z`: the input `x` on `ins`, zeros on `outs`. Then `outs` shows the output law. -/
theorem yields_coherent [Gates.Lawful G] [Fintype H] {φ : H → BitVec D.adviceQubits → ℂ} (unit : ∑ h, nsq (φ h) = 1)
    {e : Fin D.width ↪ Fin w} {ins outs : List (Fin w)} (hi : ∀ j, e j ∉ ins) (ho : ∀ j, e j ∉ outs)
    (nodup : outs.Nodup) (length : outs.length = D.output.length) {z : BitVec w} (blank : ∀ j ∈ outs, z[j] = false)
    {x : List Bool} (input : ∀ k < D.input.length, (ins.map (z[·])).getD k false = x.getD k false) :
    Yields (fun h => (D.coherent e ins outs).matrix *ᵥ funMatrix (fun u => setBits e (u.setWidth _) z) *ᵥ φ h)
      (fun y => outs.map (y[·])) (D.law (mixed φ) x) := by
  let at' (l : List (Fin (D.adviceQubits + D.zeroQubits))) := l.map fun j => e (j.castAdd _)
  have off {l} {l' : List (Fin w)} (h : ∀ j, e j ∉ l') : ∀ i ∈ at' l, i ∉ l' := List.forall_mem_map.2 fun _ _ => h _
  have rest {l : List (Fin w)} (h : ∀ j, e j ∉ l) (u) : ∀ i ∈ l, (setBits e u z)[i] = z[i] := fun i hi =>
    (agreeOff_setBits e u z i fun j same => h j (same ▸ hi)).symm
  have written (u : BitVec D.adviceQubits) : xored (at' D.input) (ins.map ((setBits e (u.setWidth _) z)[·]))
      (setBits e (u.setWidth _) z) = setBits e ((xored D.input x (u.setWidth _)).setWidth _) z := by
    rw [List.map_congr_left (rest hi _), xored_congr (y' := x) (by simpa [at'] using input),
      setWidth_eq_setBits (Nat.le_add_right ..) (xored ..), ← xored_setBits (Fin.castLE_injective _),
      ← setWidth_eq_setBits, setWidth_setWidth (Nat.le_add_right ..), ← xored_setBits e.injective, List.map_map]
    rfl
  have copied (u) : outs.map ((xored outs ((at' D.output).map ((setBits e u z)[·])) (setBits e u z))[·]) =
      D.output.map fun j => u[j.1] := List.ext_getElem (by simpa) fun k hk hk' => by
    have hk : k < outs.length := by simpa using hk
    rw [List.getElem_map, getElem_xored_of_nodup nodup, rest ho u _ (List.getElem_mem hk),
      blank _ (List.getElem_mem hk)]
    simp [at', length ▸ hk, getElem_setBits_at e.injective u z _ rfl]
  refine .of_eq ((Yields.funMatrix (involutive_copy (off ho)).injective).2 ((Yields.funMatrix
    (Function.LeftInverse.injective (pick_setBits e.injective · z))).2
      ((D.yields_defer unit x).congr fun _ u _ => (copied u).symm))) fun h => ?_
  simp only [coherent, StepList.matrix_append, StepList.matrix_along, ← mulVec_mulVec]
  rw [StepList.matrix_copy (off ho), StepList.matrix_copy fun i h h' => off hi i h' h,
    mulVec_mulVec (M := funMatrix (setBits e · z)), ← onQubits_mul_setBits e.injective, ← mulVec_mulVec]
  simp only [mulVec_mulVec (v := φ h), funMatrix_mul, written]

/-! ## The device as a given circuit -/

/-- The unitary implementation of `D`, with its input and output registers, as a given circuit. -/
@[expose, reducible] noncomputable def boxed : Common.QuantumCircuit (Signed G) :=
  ⟨D.input.length, D.output.length, D.width, D.called.map Step.signed⟩

theorem speltAs_boxed : D.boxed.SpeltAs D.called where
  pure := D.pure_coherent _ _ _
  matrix := (circuitOp_signed _).symm
  wf.measured := List.pairwise_map.2 (List.pairwise_of_forall_mem_list fun s hs _ _ q _ measured => by
    have := D.pure_coherent _ _ _ s hs
    cases s <;> cases measured
    exact this.elim)
  wf.input g hg q hq := by
    obtain ⟨s, hs, e⟩ := List.mem_map.1 hg
    have off (j : Fin D.width) : j.natAdd (D.input.length + D.output.length) ∉ {q | q.1 < D.input.length} := by
      simp
      omega
    have spares : ∀ s ∈ D.called, s.Spares {q | q.1 < D.input.length} := by
      refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨?_, ?_⟩, ?_⟩
      · exact StepList.spares_cnots _ (List.forall_mem_map.2 fun _ _ => off _)
      · exact List.forall_mem_map.2 fun s _ => s.spares_along off
      · exact StepList.spares_cnots _ fun j hj => (le_of_mem_wires hj).not_gt
    exact not_lt.1 (Set.disjoint_left.1 (spares s hs g e) hq)

variable [Gates.Lawful G] {σ : Crypto.QState D.adviceQubits} (hσ : IsState σ) (le : D.adviceQubits ≤ D.width)

/-- With `σ` on the first of its further qubits, the given circuit has the output law of `D`. -/
theorem law_boxed (x : List Bool) :
    (D.boxed.lawWithState (D.boxed.padded hσ le) fun i => x.getD i false).map List.ofFn = D.law σ x := by
  obtain ⟨φ, rfl⟩ := exists_mixed hσ.1
  have unit : ∑ h, nsq (φ h) = 1 := mod_cast trace_mixed.symm.trans hσ.2
  let join := D.boxed.join (.ofFn fun i : Fin D.input.length => x.getD i false)
    (.ofFn fun _ : Fin D.output.length => false)
  have off {s k} (h : s + k ≤ D.input.length + D.output.length) (j : Fin D.width) :
      Fin.natAddEmb (D.input.length + D.output.length) j ∉ wires _ s k :=
    fun mem => (h.trans (Nat.le_add_right ..)).not_gt (lt_of_mem_wires mem)
  have boxed := (D.speltAs_boxed.wf.yields_lawM (σ := D.boxed.padded hσ le) (mixed_mulVec _).symm
    fun i => x.getD i false).map List.ofFn
  have blank : ∀ j ∈ wires _ D.input.length D.output.length, (join 0)[j] = false := fun j hj => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
    simp [join, Common.QuantumCircuit.join, BitVec.getElem_ofFnLE, getElem_wires]
  have input : ∀ k < D.input.length, ((wires _ 0 D.input.length).map ((join 0)[·])).getD k false = x.getD k false :=
    fun k hk => by
      rw [List.getD_eq_getElem _ _ (by simp [wires]; omega)]
      simp [join, Common.QuantumCircuit.join, BitVec.getElem_ofFnLE, getElem_wires, hk]
  have device := D.yields_coherent unit (off (by omega)) (off le_rfl) nodup_wires
    (length_wires (Nat.le_add_right ..)) blank input
  refine boxed.unique (.of_eq (device.congr fun _ y _ => ?_) fun h => ?_)
  · exact List.ext_getElem (by simp) fun k _ _ => by simp [getElem_wires, Hole.wires]
  · rw [← D.speltAs_boxed.matrix, mulVec_mulVec (v := φ h), funMatrix_mul]
    exact congrArg (fun f => D.called.matrix *ᵥ funMatrix f *ᵥ φ h) (funext fun u => join_eq_setBits ..)

/-- The given circuit with the advice `σ`, as a box. -/
noncomputable abbrev box (E : HEnv := .trivial) : HBox D.input.length D.output.length :=
  D.boxed.boxM D.speltAs_boxed.wf (D.boxed.padded hσ D.a_le_width) E

variable {I O : Type} [Enc I] (E : HEnv)

theorem answer_box (rd : List Bool → Option O) : (D.box hσ E).answer (I := I) rd = D.ask σ rd := funext fun y => by
  rw [HBox.answer, Common.QuantumCircuit.law_boxM (E := E), ask, ← D.law_boxed hσ D.a_le_width, PMF.map_comp]
  rfl

end Device

end Density

/-- A set with a kit has a known CNOT gate. -/
theorem Gates.Kitted.exists_cnot [Gates.Lawful G] [Enc G] [Gates.Kitted G] :
    ∃ _ : Density.Cnot G, Density.Cnot.Poly G :=
  have ⟨_, _⟩ := Gates.Kitted.exists_letters (G := G)
  ⟨_, inferInstance⟩

end QL

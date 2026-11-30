/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Words.Wires
public import Crypto.Quantum.Lens
public import QL.Tactic.Small
import Crypto.Quantum.Gate
import QL.Comb.List.Basic

/-! # Lists of NOT, controlled-NOT and Toffoli gates -/

public section

namespace QL

variable {ι κ : Type}

/-- The controls and the target of a NOT, controlled-NOT or Toffoli gate. -/
abbrev RGate (ι : Type) : Type := List ι × ι

/-- At most two controls, and the wires are distinct. -/
@[expose] def RGate.Valid (g : RGate ι) : Prop := g.1.length ≤ 2 ∧ g.1.Nodup ∧ g.2 ∉ g.1

/-- The target is flipped if all controls are one. -/
@[expose]
def RGate.act [DecidableEq ι] (g : RGate ι) (y : ι → Bool) : ι → Bool := Function.update y g.2 (y g.2 ^^ g.1.all y)

theorem RGate.all_act [DecidableEq ι] {g : RGate ι} {c : List ι} {y : ι → Bool} (h : g.2 ∉ c) :
    c.all (g.act y) = c.all y :=
  List.all_congr_mem fun _ hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) ..

/-- Lists of such gates, the first gate first. -/
abbrev Toff (ι : Type) : Type := List (RGate ι)

namespace Toff

/-- All gates are valid. -/
@[expose] def WF (l : Toff ι) : Prop := ∀ g ∈ l, g.Valid

/-- The circuit on other wires. -/
@[expose] def on (l : Toff ι) (e : ι → κ) : Toff κ := l.map fun g => (g.1.map e, e g.2)

/-- What the gates do to the bits on the wires. -/
@[expose] def run [DecidableEq ι] (l : Toff ι) (y : ι → Bool) : ι → Bool := l.foldl (fun y g => g.act y) y

variable {g : RGate ι} {l l' : Toff ι} {y y' : ι → Bool}

theorem on_append (e : ι → κ) : on (l ++ l') e = l.on e ++ l'.on e := List.map_append

theorem WF.of_on {e : ι → κ} (h : (l.on e).WF) : l.WF := fun g hg =>
  have ⟨few, nodup, free⟩ := h _ (List.mem_map_of_mem hg)
  ⟨by simpa using few, nodup.of_map _, mt List.mem_map_of_mem free⟩

theorem WF.on {e : ι → κ} (h : l.WF) (inj : e.Injective) : (l.on e).WF := List.forall_mem_map.2 fun g hg =>
  have ⟨few, nodup, free⟩ := h g hg
  ⟨by simpa, nodup.map inj, by simpa [inj.eq_iff]⟩

/-- The circuit on the wires with the property `p`, which are all that it names. -/
@[expose] def within {p : ι → Prop} (l : Toff ι) (h : ∀ g ∈ l, ∀ a ∈ g.2 :: g.1, p a) : Toff (Subtype p) :=
  l.pmap (fun g h => (g.1.attachWith p fun a ha => h a (.tail _ ha), ⟨g.2, h _ (.head _)⟩)) h

@[simp] theorem on_within {p : ι → Prop} {h} : (l.within (p := p) h).on (·.1) = l := by
  simp [within, on, List.map_pmap]

theorem WF.within {p : ι → Prop} (wf : l.WF) {h} : (l.within (p := p) h).WF := .of_on (by rwa [on_within])

variable [DecidableEq ι]

@[simp] theorem run_nil : run [] y = y := rfl

@[simp] theorem run_cons : run (g :: l) y = run l (g.act y) := rfl

@[simp] theorem run_append : run (l ++ l') y = run l' (run l y) := List.foldl_append

theorem run_of_ne {j} (h : ∀ g ∈ l, g.2 ≠ j) : run l y j = y j := by
  induction l generalizing y with
  | nil => rfl
  | cons g l ih => exact (ih fun g hg => h g (.tail _ hg)).trans (Function.update_of_ne (h g (.head _)).symm ..)

theorem run_congr {S : ι → Prop} (h : ∀ g ∈ l, ∀ c ∈ g.1, S c) (hy : ∀ j, S j → y j = y' j) :
    ∀ j, S j → run l y j = run l y' j := by
  induction l generalizing y y' with
  | nil => exact hy
  | cons g l ih =>
    refine ih (fun g hg => h g (.tail _ hg)) fun j hj => ?_
    have controls : g.1.all y = g.1.all y' := List.all_congr_mem fun c hc => hy c (h g (.head _) c hc)
    obtain rfl | ne := eq_or_ne j g.2
    · simp [RGate.act, controls, hy _ hj]
    · simp [RGate.act, ne, hy _ hj]

theorem run_on [DecidableEq κ] {e : ι → κ} (inj : e.Injective) (v : κ → Bool) : run (l.on e) v ∘ e = run l (v ∘ e) := by
  induction l generalizing v with
  | nil => rfl
  | cons g l ih =>
    refine (ih _).trans (congrArg (run l) ?_)
    simp only [RGate.act, List.all_map, Function.update_comp_eq_of_injective _ inj]
    rfl

theorem WF.run_reverse_run (h : l.WF) : run l.reverse (run l y) = y := by
  induction l generalizing y with
  | nil => rfl
  | cons g l ih =>
    rw [List.reverse_cons, run_append, run_cons, run_cons, run_nil, ih fun g hg => h g (.tail _ hg), RGate.act,
      RGate.all_act (h g (.head _)).2.2]
    simp [RGate.act]

end Toff

/-! ## The gates on numbered qubits of the machine -/

open Crypto Quantum

/-- The NOT gate with `n` controls. -/
@[expose] def flipGate : ℕ → Crypto.Gate
  | 0 => .x
  | 1 => .cnot
  | _ => .ccx

theorem flipGate_mem (n : ℕ) : flipGate n ∈ [.x, .cnot, .ccx] := by unfold flipGate; split <;> simp

/-- The gate is valid and acts on qubits below `N`. -/
@[expose] def RGate.Fits (N : ℕ) (g : RGate ℕ) : Prop := g.Valid ∧ ∀ x ∈ g.1 ++ [g.2], x < N

/-- The qubits of the gate; the target comes last. -/
@[expose] def RGate.wire (g : RGate ℕ) (j : Fin (flipGate g.1.length).numQubits) : ℕ := (g.1 ++ [g.2]).getD j 0

/-- The gate of the machine permutes the basis states as `g` acts on bits. -/
theorem RGate.Fits.acts {N : ℕ} {g : RGate ℕ} (h : g.Fits N) : List.ofFn g.wire = g.1 ++ [g.2] ∧ g.wire.Injective ∧
    ∃ (lt : ∀ j, g.wire j < N) (π : BitVec N → BitVec N),
      onQubits (flipGate g.1.length).mat (fun j => ⟨g.wire j, lt j⟩) = funMatrix π ∧
        ∀ z, (π z).getLsbD = g.act z.getLsbD := by
  obtain ⟨⟨len, nodup, fresh⟩, lt⟩ := h
  have wires : List.ofFn g.wire = g.1 ++ [g.2] := by
    obtain ⟨_ | ⟨c, _ | ⟨d, _ | _⟩⟩, t⟩ := g <;> first | rfl | simp at len
  have inj := List.nodup_ofFn.1 (wires ▸ List.nodup_append_comm.1 (List.nodup_cons.2 ⟨fresh, nodup⟩))
  refine ⟨wires, inj, fun j => lt _ (wires ▸ List.mem_ofFn.2 ⟨j, rfl⟩), _,
    onQubits_gateMap (by simpa using flipGate_mem _) fun _ _ e => inj (congrArg Fin.val e), fun z => funext fun j => ?_⟩
  obtain ⟨_ | ⟨c, _ | ⟨d, _ | _⟩⟩, t⟩ := g
  case cons.cons.cons => simp at len
  all_goals
    refine (getLsbD_flipIf ..).trans ?_
    by_cases e : j = t <;> simp [wire, act, e, ← BitVec.getLsbD_eq_getElem]

end QL

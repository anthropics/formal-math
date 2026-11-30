/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Ops.Calls.Poly
public import QL.Run.Texts.Ask
public import QL.Quantum.Ops.Calls.Basic
public import QL.Quantum.GateSets.Spelling

/-! # The gates of a set of gates as gates of templates, and back -/

public section

namespace QL

open Crypto Quantum Matrix Common

variable {n a o : ℕ} {ρ : Type} {G : Type} [Gates G] [Spelling G]

/-- A gate of `G` as gates of a template. -/
@[expose] def Placed.hgates (p : Placed n G) : List (HGate (Fin n) ρ) := p.gates.map .gate

/-- An elementary gate of a template as a gate of `G`. -/
@[expose] def HGate.placed (g : HGate (Fin n) ρ) (G : Type := Crypto.Gate) [Gates G] [Spelling G] : List (Placed n G) :=
  match g with
  | .gate γ => γ.placed G
  | _ => []

/-- The mode allows the gates of `G`, and `G` has the phase gate if the mode allows it. -/
class Hosts (G : Type) [Gates G] [Spelling G] [mode : HMode] [ph : Phase] : Prop where
  gates {n : ℕ} (p : Placed n G) : p.gates.WF (al := .both mode.ext)
  phase : ph.allow → Spelling.hasT G

theorem Hosts.wf [mode : HMode] [Phase] [Hosts G] {p : Placed n G} {g : HGate (Fin n) ρ} (h : g ∈ p.hgates) :
    g.WF a o :=
  have ⟨γ, mem, e⟩ := List.mem_map.1 h; e ▸ gates p γ mem

/-- The gate acts on the visible wires only and is not foreign. -/
@[expose] def HGate.Visible {ι : Type} : HGate ι ρ → Prop
  | .gate γ => γ.foreign? = none
  | _ => False

theorem HGate.hgates_placed [HMode] [Phase] {g : HGate (Fin n) ρ} (h : g.WF a o) (he : g.Elem) (hv : g.Visible) :
    g.placed.flatMap Placed.hgates = [g] := by
  cases g <;> first | exact hv.elim | skip
  exact List.map_flatMap.symm.trans (congrArg (List.map HGate.gate) (Gate.WF.gatesOf_native h he hv))

instance [HMode] : Hosts Crypto.Gate := ⟨fun p _ h => (Elem.mem_gatesOf p h fun _ => trivial).1, id⟩

theorem HGate.flag_of_regs {ι : Type} {g : HGate ι ρ} (h : g.regs = []) : g.flag = none := by
  revert h; cases g <;> simp [HGate.regs, HGate.flag]

namespace Placed

variable (p : Placed n G)

theorem cost_hgates : ((p.hgates (ρ := ρ)).map HGate.cost).sum ≤ 2 :=
  (congrArg List.sum List.map_map).trans_le (Spelling.cost_gates p)

theorem length_hgates : (p.hgates (ρ := ρ)).length ≤ 2 := by
  simpa [HCirc.cost] using (HCirc.length_unroll_le (C := .of p.hgates)).trans
    (by simpa [HCirc.cost] using p.cost_hgates)

theorem mem_hgates {g : HGate (Fin n) ρ} (h : g ∈ p.hgates) :
    g.Elem ∧ g.regs = [] ∧ ∀ i ∈ g.targets, i ∈ target p := by
  obtain ⟨γ, mem, rfl⟩ := List.mem_map.1 h
  exact ⟨(Spelling.mem_gates mem).1, rfl, (Spelling.mem_gates mem).2⟩

theorem map_hgates {m : ℕ} {e : Fin n → Fin m} (he : e.Injective) :
    (p.hgates (ρ := ρ)).map (HGate.map e id) = Placed.hgates ⟨p.gate, e ∘ p.qubit, he.comp p.distinct⟩ :=
  by rw [hgates, hgates, gates, gates, ← Spelling.gates_on p he, Circ.on, List.map_map, List.map_map]; rfl

theorem of_mem_hgates [HMode] [Phase] [Hosts G] {g : HGate (Fin n) ρ} (h : g ∈ p.hgates) :
    g.WF a o ∧ g.Elem ∧ g.flag = none ∧ ∀ i ∈ g.targets, i ∈ target p :=
  have ⟨elem, regs, targets⟩ := p.mem_hgates h
  ⟨Hosts.wf h, elem, HGate.flag_of_regs regs, targets⟩

variable [Gates.Matrices G] {E : HEnv} [Spelling.Sound G E] [DecidableEq ρ]

theorem act_flatMap (l : List (Placed n G)) (β : HBox a o) (ψ : HAmp (Fin n) ρ β.W) (y : BitVec n)
    (h : ρ → β.W) (env : β.env = E := by rfl) :
    (HCirc.of (l.flatMap hgates)).act β ψ ((y[·]), h) = (circuitOperator l *ᵥ fun z : BitVec n => ψ ((z[·]), h)) y := by
  subst env
  exact (congrArg (fun l => (HCirc.of l).act β ψ _) List.map_flatMap.symm).trans
    ((HCirc.act_gates ..).trans (act_flatMap_gates ..))

/-- The gates act as the gate of `G`. -/
theorem act_hgates (β : HBox a o) (ψ : HAmp (Fin n) ρ β.W) (y : BitVec n) (h : ρ → β.W) (env : β.env = E := by rfl) :
    (HCirc.of p.hgates).act β ψ ((y[·]), h) = (p.operator *ᵥ fun z : BitVec n => ψ ((z[·]), h)) y := by
  simpa [circuitOperator] using act_flatMap [p] β ψ y h env

end Placed

namespace HGate

variable {g : HGate (Fin n) ρ}

theorem length_placed : (g.placed G).length ≤ 1 := by
  cases g <;> first | exact Spelling.length_placed _ | exact Nat.zero_le _

theorem exists_placed_eq (ne : g.placed G ≠ []) : ∃ p, g.placed G = [p] :=
  List.length_eq_one_iff.1 (length_placed.antisymm (List.length_pos_iff.2 ne))

theorem target_placed {p} (h : p ∈ g.placed G) : ∀ i ∈ target p, i ∈ g.targets := by
  cases g <;> first | exact Spelling.target_placed h | cases h

variable [Gates.Matrices G] {E : HEnv} [Spelling.Sound G E] [HMode] [Phase] [DecidableEq ρ] (h : g.WF a o) (he : g.Elem)
  (hr : g.regs = []) {a' o' : ℕ} {β : HBox a' o'}
include h he hr

theorem act_placed_of (phase : ∀ i, g = .gate (.t i) → Spelling.hasT G) (env : β.env = E) :
    (HCirc.of ((g.placed G).flatMap Placed.hgates)).act β = g.act β := by
  subst env
  cases g <;> cases hr
  refine LinearMap.ext fun ψ => funext fun p => (congrArg (fun l => (HCirc.of l).act β ψ _)
    List.map_flatMap.symm).trans ((HCirc.act_gates ..).trans ?_)
  exact congrFun (LinearMap.congr_fun (Spelling.Sound.placed h he fun i e => phase i (congrArg _ e)) _) _

theorem act_placed [Hosts G] (env : β.env = E) : (HCirc.of ((g.placed G).flatMap Placed.hgates)).act β = g.act β :=
  act_placed_of h he hr (fun _ e => Hosts.phase (e ▸ h :)) env

end HGate

namespace Poly

variable {Γ : Ctx} {n : Γ.ι → ℕ} {ρ : Γ.ι → Type} [∀ i, Enc (ρ i)] [Enc G] [Spelling.Polys G]

theorem placed_hgates {p : ∀ i, Placed (n i) G} (h : Poly Γ p) : Poly Γ fun i => (p i).hgates (ρ := ρ i) :=
  h.placed_gates.list_map (HGate.poly_gate var)

theorem hgate_placed {g : ∀ i, HGate (Fin (n i)) (ρ i)} (h : Poly Γ g) : Poly Γ fun i => (g i).placed G :=
  HGate.polySplit (F := fun _ g => g.placed G) h var.gate_placed nil nil nil

end Poly

end QL

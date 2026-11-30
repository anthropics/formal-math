/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Numbered
public import QL.Quantum.Ops.Finite
public import QL.Quantum.Ops.Words
import QL.Comb.List.Basic

/-! # The gates of a set of gates as gates of circuits, and back -/

public section

namespace QL

open Crypto Quantum Matrix Common

variable {n : ℕ}

/-- The gate `g` on the qubits `l`, if they fit. -/
@[expose] def Placed.on {G : Type} [Gates G] (g : G) (l : List (Fin n)) : List (Placed n G) :=
  if h : l.length = Gates.arity g ∧ l.Nodup then
    [⟨g, fun j => l.get (j.cast h.1.symm), (List.nodup_iff_injective_get.1 h.2).comp (Fin.cast_injective _)⟩] else []

theorem Placed.length_on {G : Type} [Gates G] {g : G} {l : List (Fin n)} : (Placed.on g l).length ≤ 1 := by
  unfold Placed.on; split <;> simp

theorem Placed.qubit_on {G : Type} [Gates G] {g : G} {l : List (Fin n)} {p q} (h : p ∈ Placed.on g l)
    (hq : q ∈ Set.range p.qubit) : q ∈ l := by
  unfold Placed.on at h
  split at h
  · obtain rfl := List.mem_singleton.1 h
    obtain ⟨j, rfl⟩ := hq
    exact List.get_mem ..
  · cases h

/-- An elementary gate as a gate of the machine. -/
@[expose] def Gate.native : Gate (Fin n) → List (Placed n)
  | .h i => Placed.on Crypto.Gate.h [i]
  | .t i => Placed.on Crypto.Gate.t [i]
  | .ccx cs i => Placed.on Crypto.Gate.x (cs ++ [i]) ++ Placed.on Crypto.Gate.cnot (cs ++ [i]) ++
      Placed.on Crypto.Gate.ccx (cs ++ [i])
  | _ => []

theorem Elem.mem_gatesOf {al : Allowed} {ph : Phase} (p : Placed n) {g : Gate (Fin n)} (h : g ∈ gatesOf p)
    (phase : p.gate = .s ∨ p.gate = .t → ph.allow) :
    g.WF (al := al) (ph := ph) ∧ g.Elem ∧ ∀ i ∈ g.targets, i ∈ target p := by
  obtain ⟨_ | _ | _ | _ | _ | _, q, hq⟩ := p <;>
    simp only [gatesOf, List.mem_cons, List.not_mem_nil, or_false, or_self] at h <;>
    subst h <;> simp_all [Gate.WF, Gate.targets, hq.eq_iff]

theorem Gate.WF.gatesOf_native {al : Allowed} {ph : Phase} {g : Gate (Fin n)} (h : g.WF (al := al) (ph := ph))
    (he : g.Elem) (own : g.foreign? = none) : g.native.flatMap Elem.gatesOf = [g] := by
  rcases g with _ | _ | _ | _ | ⟨_ | ⟨_, _ | ⟨_, _ | _⟩⟩, _⟩ <;>
    simp_all [native, Placed.on, foreign?, Elem.gatesOf, eq_comm]

theorem Gate.qubit_native {g : Gate (Fin n)} {p q} (h : p ∈ g.native) (hq : q ∈ Set.range p.qubit) : q ∈ g.wires := by
  cases g <;> simp only [native, List.mem_append (t := Placed.on ..), List.not_mem_nil] at h
  exacts [Placed.qubit_on h hq, Placed.qubit_on h hq, by rcases h with (h | h) | h <;> exact Placed.qubit_on h hq]

/-- How the gates of `G` are gates of circuits, and back; `hasT` says whether the phase gate can be written. -/
class Spelling (G : Type) [Gates G] : Type where
  hasT : Prop
  gates {n : ℕ} : Placed n G → Circ (Fin n)
  placed {n : ℕ} : Gate (Fin n) → List (Placed n G)
  cost_gates {n : ℕ} (p : Placed n G) : (gates p).cost ≤ 2
  mem_gates {n : ℕ} {p : Placed n G} {g : Gate (Fin n)} : g ∈ gates p → g.Elem ∧ ∀ i ∈ g.targets, i ∈ target p
  gates_on {n m : ℕ} (p : Placed n G) {e : Fin n → Fin m} (he : e.Injective) :
    (gates p).on e = gates ⟨p.gate, e ∘ p.qubit, he.comp p.distinct⟩
  length_placed {n : ℕ} (g : Gate (Fin n)) : (placed g).length ≤ 1
  target_placed {n : ℕ} {g : Gate (Fin n)} {p : Placed n G} : p ∈ placed g → ∀ i ∈ target p, i ∈ g.targets

instance : Spelling Crypto.Gate where
  hasT := True
  gates := Elem.gatesOf
  placed := Gate.native
  cost_gates p := by obtain ⟨_ | _ | _ | _ | _ | _, q, hq⟩ := p <;> simp [Elem.gatesOf, Circ.cost, Gate.cost]
  mem_gates h := (Elem.mem_gatesOf (al := .both ⊥) (ph := .all) _ h fun _ => trivial).2
  gates_on p := by obtain ⟨_ | _ | _ | _ | _ | _, q, hq⟩ := p <;> exact fun _ => rfl
  length_placed g := by
    rcases g with _ | _ | _ | _ | ⟨_ | ⟨_, _ | ⟨_, _ | _⟩⟩, _⟩ <;>
      simp [Gate.native, Placed.on, apply_dite List.length, Gate.numQubits]
    all_goals split <;> simp
  target_placed {_ g _} h := by
    rcases g with _ | _ | _ | _ | ⟨_ | ⟨_, _ | ⟨_, _ | _⟩⟩, _⟩ <;> simp [Gate.native, Placed.on, Gate.numQubits] at h
    all_goals obtain ⟨_, rfl⟩ := h; simp [Gate.targets]

section
variable {G : Type} [Gates G] [Spelling G]

/-- A gate of `G` as gates of a circuit. -/
@[expose] def Placed.gates (p : Placed n G) : Circ (Fin n) := Spelling.gates p

/-- An elementary gate as a gate of `G`. -/
@[expose] def Gate.placed (g : Gate (Fin n)) (G : Type := Crypto.Gate) [Gates G] [Spelling G] : List (Placed n G) :=
  Spelling.placed g

theorem Gate.placed_machine (g : Gate (Fin n)) : g.placed = g.native := rfl

/-- Among the foreign gates `E` both translations keep the action. -/
class Spelling.Sound (G : Type) [Gates G] [Gates.Matrices G] [Spelling G] (E : outParam HEnv) : Prop where
  gates {n : ℕ} (p : Placed n G) (ψ) (y : BitVec n) :
    p.gates.act (ex := E) ψ (y[·]) = (p.operator *ᵥ fun z : BitVec n => ψ (z[·])) y
  placed {n : ℕ} {al : Allowed} {ph : Phase} {g : Gate (Fin n)} : g.WF (al := al) (ph := ph) → g.Elem →
    (∀ i, g = .t i → hasT G) → Circ.act (ex := E) ((g.placed G).flatMap Placed.gates) = g.act (ex := E)

/-- Both translations take polynomial time. -/
class Spelling.Polys (G : Type) [Gates G] [Spelling G] [Enc G] : Prop where
  gates {Γ : Ctx} {n : Γ.ι → ℕ} {p : ∀ i, Placed (n i) G} : Poly Γ p → Poly Γ fun i => (p i).gates
  placed {Γ : Ctx} {n : Γ.ι → ℕ} {g : ∀ i, Gate (Fin (n i))} : Poly Γ g → Poly Γ fun i => (g i).placed G

theorem Placed.act_flatMap_gates [Gates.Matrices G] {E : HEnv} [Spelling.Sound G E] (l : List (Placed n G)) (ψ)
    (y : BitVec n) : Circ.act (ex := E) (l.flatMap gates) ψ (y[·]) =
      (circuitOperator l *ᵥ fun z : BitVec n => ψ (z[·])) y := by
  induction l generalizing ψ with
  | nil => rw [circuitOperator, Matrix.one_mulVec]; rfl
  | cons g l ih =>
    rw [List.flatMap_cons, Circ.act_append (ex := _), ih, circuitOperator, ← mulVec_mulVec]
    simp only [Spelling.Sound.gates g]

theorem Placed.gatesOp_gates [Gates.Matrices G] {E : HEnv} [Spelling.Sound G E] {l : List (Placed n G)} {al ph}
    (wf : Circ.WF (al := al) (ph := ph) (l.flatMap gates)) : @gatesOp E _ _ _ (l.flatMap gates) =
      (circuitOperator l).submatrix (bitsEquiv n).symm (bitsEquiv n).symm :=
  ext_iff_mulVec.2 fun ψ => funext ((bitsEquiv n).surjective.forall.2 fun y => by
    rw [wf.gatesOp_mulVec (ex := _), submatrix_mulVec_equiv, Function.comp_apply, Equiv.symm_apply_apply]
    exact act_flatMap_gates ..)

theorem Placed.gatesOp_one [Gates.Matrices G] {E : HEnv} [Spelling.Sound G E] {p : Placed n G} {al ph}
    (wf : p.gates.WF (al := al) (ph := ph)) :
    @gatesOp E _ _ _ p.gates = p.operator.submatrix (bitsEquiv n).symm (bitsEquiv n).symm := by
  simpa [circuitOperator] using gatesOp_gates (E := E) (l := [p])
    (List.forall_mem_flatMap.2 (List.forall_mem_singleton.2 wf))

/-- An elementary circuit is written over `G`, gate by gate. -/
theorem Circ.WF.act_spelt [Gates.Matrices G] {E : HEnv} [Spelling.Sound G E] {al ph} {l : Circ (Fin n)}
    (wf : l.WF (al := al) (ph := ph)) (elem : ∀ g ∈ l, g.Elem) (phase : ph.allow → Spelling.hasT G) :
    Circ.act (ex := E) ((l.flatMap (·.placed G)).flatMap Placed.gates) = l.act (ex := E) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    obtain ⟨first, rest⟩ := wf_cons.1 wf
    refine LinearMap.ext fun φ => ?_
    rw [List.flatMap_cons, List.flatMap_append, act_append (ex := _), ih rest fun g hg => elem g (.tail _ hg),
      act_cons (ex := _), Spelling.Sound.placed first (elem g (.head _)) fun _ e => phase (e ▸ first :)]

theorem Circ.WF.circuitOp_spelt [Gates.Matrices G] {E : HEnv} [Spelling.Sound G E] {al ph} {l : Circ (Fin n)}
    (wf : l.WF (al := al) (ph := ph)) (elem : ∀ g ∈ l, g.Elem) (phase : ph.allow → Spelling.hasT G) :
    circuitOperator (l.flatMap (·.placed G)) = (@gatesOp E _ _ _ l).submatrix (bitsEquiv n) (bitsEquiv n) :=
  ext_iff_mulVec.2 fun ψ => funext fun y => by
    rw [submatrix_mulVec_equiv, wf.gatesOp_mulVec (ex := _), ← wf.act_spelt (G := G) elem phase]
    refine .trans ?_ (Placed.act_flatMap_gates ..).symm
    exact congrArg (_ *ᵥ · <| y) (funext fun z => congrArg ψ ((bitsEquiv n).symm_apply_apply z).symm)

end

/-- Over the gates of the machine foreign gates are dropped. -/
instance : Spelling.Sound Crypto.Gate .trivial where
  gates p ψ y := by
    rw [Elem.onQubits_eq, submatrix_mulVec_equiv, Circ.WF.gatesOp_mulVec (Elem.wf_gatesOf p)]
    exact congrArg (Circ.act _ · _) (funext fun z => congrArg ψ ((bitsEquiv _).apply_symm_apply z).symm)
  placed {_ _ _ g} h he _ := by
    cases own : g.foreign?
    · exact congrArg Circ.act (h.gatesOf_native he own)
    · cases g <;> cases own
      refine LinearMap.ext fun ψ => funext fun y => .symm ?_
      rw [Gate.act_ext, show Extra.env = .trivial from rfl, HEnv.dir_trivial, one_mulVec, Gate.put_read h.2.2.1]
      rfl

namespace Poly

variable {Γ : Ctx} {n : Γ.ι → ℕ}

section
variable {G : Γ.ι → Type} [∀ i, Gates (G i)] [∀ i, Enc (G i)] {p : ∀ i, Placed (n i) (G i)} (h : Poly Γ p)
include h

theorem placed_gate : Poly Γ fun i => (p i).gate := PolyT.hd h

theorem placed_qubits : Poly Γ fun i => List.ofFn (p i).qubit := PolyT.tl h

end

theorem gatesOf {p : ∀ i, Placed (n i)} (h : Poly Γ p) : Poly Γ fun i => Elem.gatesOf (p i) := by
  have k : Poly Γ fun i => Gates.number (p i).gate := PolyT.hd h
  have l : Poly Γ fun i => List.ofFn (p i).qubit := PolyT.tl h
  have t := l.list_map (f := fun _ j => Gate.t j) var.gate_t
  refine ((k.eq (const 1)).ite' (l.list_map (f := fun _ j => Gate.h j) var.gate_h)
    ((k.eq (const 2)).ite' (t.list_append t) ((k.eq (const 3)).ite' t (l.list_getLast?.option_toList.list_map
      (f := fun i j => Gate.ccx (List.ofFn (p i).qubit).dropLast j) (by poly))))).congr fun i => ?_
  rcases p i with ⟨_ | _ | _ | _ | _ | _, q, _⟩ <;> simp [Elem.gatesOf, Gates.number]

theorem placed_on {G : Γ.ι → Type} [∀ i, Gates (G i)] [∀ i, Enc (G i)] {g : ∀ i, G i} {l : ∀ i, List (Fin (n i))}
    (hg : Poly Γ g) (arity : Poly Γ fun i => Gates.arity (g i)) (h : Poly Γ l) :
    Poly Γ fun i => Placed.on (g i) (l i) :=
  (((h.list_length.eq arity).and (R' := fun i => (l i).Nodup) h.list_nodup.weakenSub).ite'
    ((hg.mk h).cons nil) nil).of_enc fun i => by
    unfold Placed.on
    split_ifs with e
    · have : l i = List.ofFn fun j : Fin (Gates.arity (g i)) => (l i).get (j.cast e.1.symm) :=
        List.ext_getElem (by simp [e.1]) (by simp)
      exact congrArg (fun u => (_ ⫶ QL.enc u) ⫶ _) this
    · rfl

theorem gate_native {g : ∀ i, Gate (Fin (n i))} (h : Poly Γ g) : Poly Γ fun i => (g i).native := by
  have view {i} (g : Gate (Fin (n i))) : g.view.elim (fun j => Placed.on Crypto.Gate.h [j])
      (Sum.elim (fun j => Placed.on Crypto.Gate.t [j]) (Sum.elim (fun _ => []) (Sum.elim (fun _ => []) fun x =>
        Placed.on Crypto.Gate.x (x.1 ++ [x.2]) ++ Placed.on Crypto.Gate.cnot (x.1 ++ [x.2]) ++
          Placed.on Crypto.Gate.ccx (x.1 ++ [x.2])))) = g.native := by cases g <;> rfl
  exact .congr (by poly [placed_on]) fun i => view (g i)

instance : Spelling.Polys Crypto.Gate := ⟨gatesOf, gate_native⟩

variable {G : Type} [Gates G] [Spelling G] [Enc G] [Spelling.Polys G]

theorem placed_gates {p : ∀ i, Placed (n i) G} (h : Poly Γ p) : Poly Γ fun i => (p i).gates := Spelling.Polys.gates h

theorem gate_placed {g : ∀ i, Gate (Fin (n i))} (h : Poly Γ g) : Poly Γ fun i => (g i).placed G :=
  Spelling.Polys.placed h

end Poly

end QL

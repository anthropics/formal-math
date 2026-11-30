/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Reversible.Lower
public import QL.Quantum.GateSets.Spelling
import QL.Ket.Operator.Embeds
import Batteries.Data.BitVec.Lemmas
import QL.Comb.List.Blocks

/-! # A circuit as a list of gates of a set of gates -/

public section

namespace QL

open Crypto Matrix

variable {ι : Type} {w : ℕ}

/-- The circuit over `G` on the qubits `e i`, with the ancillas `A`. -/
@[expose] def Circ.placed (C : Circ ι) (e : ι → Fin w) (A : List (Fin w)) (G : Type := Crypto.Gate) [Gates G]
    [Spelling G] : List (Placed w G) := ((C.on e).flatMap (Gate.lower A)).flatMap (·.placed G)

/-- The bits `u` on the qubits `e i`, zeros elsewhere. -/
@[expose]
noncomputable def wordAt (e : ι → Fin w) (u : ι → Bool) : BitVec w := .ofFnLE (Function.extend e u fun _ => false)

theorem getElem_wordAt (e : ι → Fin w) (u : ι → Bool) (j : Fin w) :
    (wordAt e u)[j] = Function.extend e u (fun _ => false) j := by
  simp [wordAt, BitVec.getElem_ofFnLE]

theorem wordAt_injective {e : ι → Fin w} (he : e.Injective) : (wordAt e).Injective := fun u v h => funext fun i => by
  have := getElem_wordAt e u (e i)
  rwa [h, getElem_wordAt, he.extend_apply, he.extend_apply, eq_comm] at this

section
variable {G : Type} [Gates G] [Spelling G] {C : Circ ι} {e : ι → Fin w} {A : List (Fin w)}

theorem Circ.placed_eq : C.placed e A G = C.flatMap fun γ => placed [γ] e A G := by
  simp [placed, on, List.flatMap_map, List.flatMap_assoc]

theorem Circ.mem_placed {p} : p ∈ C.placed e A G ↔ ∃ γ ∈ C, ∃ g ∈ (γ.map e).lower A, p ∈ g.placed G := by
  simp only [placed, on, List.flatMap_map, List.flatMap_assoc, List.mem_flatMap]

theorem Circ.target_placed {p q} (h : p ∈ C.placed e A G) (hq : q ∈ Common.target p) :
    (∃ γ ∈ C, ∃ i ∈ γ.targets, e i = q) ∨ q ∈ A := by
  obtain ⟨γ, mem, g, low, hp⟩ := mem_placed.1 h
  exact (Gate.targets_lower low q (Spelling.target_placed hp q hq)).imp_left fun hit =>
    ⟨γ, mem, List.mem_map.1 (γ.targets_map e ▸ hit)⟩

theorem Circ.length_placed_le {B : ℕ} (h : ∀ g ∈ C, g.Within B) (e : ι → Fin w) (A : List (Fin w)) :
    (C.placed e A G).length ≤ C.length * gateBound B := by
  rw [placed, on, List.flatMap_map]
  exact ((List.length_flatMap_le_mul fun g _ => Spelling.length_placed g).trans_eq (mul_one _)).trans
    (List.length_flatMap_le_mul fun g hg => (Gate.within_map.2 (h g hg)).length_lower_le)

theorem Circ.circuitOp_placed [Gates.Matrices G] [Gates.Lawful G] {E : HEnv} [Spelling.Sound G E] [Fintype ι]
    [DecidableEq ι] {al : Allowed} {ph : Phase} (wf : C.WF (al := al) (ph := ph)) (he : e.Injective) (hA : A.Nodup)
    (h : ∀ i, e i ∉ A) (len : C.anc ≤ A.length) (ψ : Amp ι) (phase : ph.allow → Spelling.hasT G := by exact id) :
    circuitOperator (C.placed e A G) *ᵥ funMatrix (wordAt e) *ᵥ ψ =
      funMatrix (wordAt e) *ᵥ C.act (ex := E) ψ := by
  let _ := E
  refine Ket.mulVec_funMatrix_of_comp (wordAt_injective he) (circuitOp_isUnitary _) (L := C.act)
    (fun χ => funext fun u => ?_) (by rw [← wf.gatesOp_mulVec, Quantum.nsq_mulVec_of_isometry _ wf.isUnitary])
  have run := Placed.act_flatMap_gates (C.placed e A G) (fun y => χ (.ofFnLE y)) (wordAt e u)
  simp only [BitVec.ofFnLE_getElem, funext (getElem_wordAt e u)] at run
  refine run.symm.trans ?_
  clear run
  suffices ∀ φ, Circ.act ((C.placed e A G).flatMap Placed.gates) φ (Function.extend e u fun _ => false) =
    C.act (fun v => φ (Function.extend e v fun _ => false)) u from this _
  intro φ
  induction C generalizing φ with
  | nil => rfl
  | cons γ C ih =>
    obtain ⟨first, rest⟩ := wf_cons.1 wf
    obtain ⟨room, len⟩ := List.forall_mem_cons.1 (anc_le_iff.1 len)
    have low := (first.map he).lower hA (Gate.disjoint_wires_map h)
    rw [placed, on, List.map_cons, List.flatMap_cons, List.flatMap_append, List.flatMap_append, act_append,
      low.act_spelt (fun _ => Gate.elem_lower) phase, act_cons]
    refine (ih rest (anc_le_iff.2 len) _).trans (congrArg (Circ.act C · u) (funext fun v => ?_))
    exact ((first.map he).act_lower hA (Gate.disjoint_wires_map h) (by simpa using room) _
      fun i hi => Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => h j (hj ▸ hi)).trans (γ.act_map he ..)

end

theorem Circ.anc_le {C : Circ ι} {B : ℕ} (h : ∀ g ∈ C, g.Within B) : C.anc ≤ ancBound B :=
  anc_le_iff.2 fun g hg => (h g hg).anc_le

/-! ## NOT gates -/

/-- A NOT gate on each qubit of the list. -/
@[expose]
def Placed.nots (l : List (Fin w)) : List (Placed w) := l.flatMap fun j => (Gate.ccx [] j).placed

theorem Placed.length_nots (l : List (Fin w)) : (nots l).length ≤ l.length :=
  (List.length_flatMap_le_mul fun _ _ => Spelling.length_placed _).trans_eq (mul_one _)

/-- The bits on the wires of the list are negated. -/
@[expose] def toggle [DecidableEq ι] (l : List ι) (u : ι → Bool) (i : ι) : Bool := u i ^^ decide (i ∈ l)

theorem toggle_toggle [DecidableEq ι] (l : List ι) (u : ι → Bool) : toggle l (toggle l u) = u :=
  funext fun _ => by simp [toggle]

theorem Placed.circuitOp_nots [Fintype ι] [DecidableEq ι] {e : ι → Fin w} (he : e.Injective) {l : List ι}
    (nodup : l.Nodup) (ψ : Amp ι) : circuitOperator (nots (l.map e)) *ᵥ funMatrix (wordAt e) *ᵥ ψ =
      funMatrix (wordAt e) *ᵥ funMatrix (toggle l) *ᵥ ψ := by
  have same : nots (l.map e) = Circ.placed (l.map (.ccx [])) e [] := by
    simp [nots, Circ.placed, Circ.on, List.flatMap_map, List.flatMap_assoc, Gate.lower]
  rw [same, Circ.circuitOp_placed (al := .both ⊥) (ph := .all) (List.forall_mem_map.2 (by simp)) he .nil (by simp)
    (Circ.anc_le_iff.2 (List.forall_mem_map.2 fun _ _ => le_rfl)),
    funMatrix_mulVec (toggle_toggle l) (toggle_toggle l)]
  refine congrArg _ (funext fun u => ?_)
  clear same
  induction l generalizing ψ with
  | nil => exact congrArg ψ (funext fun _ => by simp [toggle])
  | cons i l ih =>
    obtain ⟨off, nodup⟩ := List.nodup_cons.1 nodup
    refine (ih nodup _).trans (congrArg ψ (funext fun j => ?_))
    by_cases e : j = i <;> simp [toggle, e, off]

variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Enc (ι i)] {w : Γ.ι → ℕ} {G : ∀ i, Circ (ι i)}

theorem Poly.circ_placed {H : Type} [Gates H] [Spelling H] [Enc H] [Spelling.Polys H] (h : Poly Γ G)
    {e : ∀ i, ι i → Fin (w i)} {A : ∀ i, List (Fin (w i))} (he : Poly (Γ.ext ι fun _ _ => True) fun p => e p.1 p.2.1)
    (hA : Poly Γ A) (spare : Small Γ (fun i => Fin (w i)) fun i a => a ∈ A i := .mem hA) :
    Poly Γ fun i => (G i).placed (e i) (A i) H :=
  ((h.circ_on (he.extMono fun _ _ _ => trivial)).list_flatMap (gate_lower hA.weaken var spare.weaken)).list_flatMap
    var.gate_placed

theorem Poly.placed_nots {l : ∀ i, List (Fin (w i))} (h : Poly Γ l) : Poly Γ fun i => Placed.nots (l i) :=
  h.list_flatMap (gate_ccx nil var).gate_placed

end QL

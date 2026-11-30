/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Written
import QL.Given.Interp.Coin
import QL.Quantum.Texts.Gates.Assemble
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Trees
public import QL.Close.Long.Hosted
import QL.Run.Long.Library.Lists.Tables
import QL.Quantum.Listing.Read.Kinds
public import QL.Quantum.Texts.Gates.Write
public import QL.Quantum.Ops.Streams

/-! # A template is written out with the operations of a circuit that a given program lists -/

public section

namespace QL

open Common QuantumGame Density QL.BinaryTree ProgramTable

variable {Γ : Ctx}

/-- A program that is given by its description and computes the members of a list in turn streams them. -/
theorem Streams.of_described {d : Γ.ι → Table × ℕ} {t : Γ.ι → ℕ} {s : Γ.ι → BinaryTree} {l : Γ.ι → List BinaryTree}
    (hd : Poly Γ d) (ht : PolyU Γ t) (hs : Poly Γ s)
    (h : ∀ i, ∃ P, DescribesAt (d i).1 nofun P (d i).2 ∧ InTurn P (t i) (s i) (l i)) :
    Streams Γ l := by
  choose P described lists using h
  let Round :=
    Σ i, {r : BinaryTree × BinaryTree // DeterministicTime (P i) r.1 (t i) (· = r.2) ∧
      r.1.size ≤ t i + (s i).size}
  let memory i (note : BinaryTree) := enc (d i, UnaryNumber.mk (t i), note)
  let Δ := Tape.shown (fun r : Round => memory r.1 r.2.1.1) fun r => Γ.sz r.1
  have read : Poly Δ fun r => (d r.1, UnaryNumber.mk (t r.1), r.2.1.1) :=
    ⟨.inp, (((hd.leafCount.add ht.leafCount).add (ht.bd.add hs.leafCount)).via (Γ := Δ) (·.1) .sz).of_le fun r =>
      (add_assoc ..).ge.trans (Nat.add_le_add_left r.2.2.2 _)⟩
  have reply : Poly Δ fun r => r.2.1.2 :=
    .of_described read.fst read.snd.fst read.snd.snd fun r => ⟨_, _, described _, r.2.2.1⟩
  have next : Poly Δ fun r => if r.2.1.2 = nil then nil else r.2.1.2.hd ⫶ memory r.1 r.2.1.2.tl :=
    reply.val_eq_nil.ite' (.const _) (reply.val_hd.val_cons (read.fst.mk (read.snd.fst.mk reply.val_tl)).enc)
  obtain ⟨⟨c, T, hT, runs⟩, size⟩ := next
  obtain ⟨B, hB, bound⟩ := (hT.add size).of_fiber (Γ := Γ) (·.1) .sz fun _ => le_rfl
  have emits i {note l} (h : InTurn (P i) (t i) note l) (short : note.size ≤ t i + (s i).size) :
      Emits c (B i) (memory i note) l ∧ ∀ v ∈ l, v.size ≤ B i := by
    induction h with
    | stop last =>
      have within := bound ⟨i, (_, nil), last, short⟩
      exact ⟨.stop ((runs ⟨i, (_, nil), last, short⟩).mono (le_of_add_le_left within)), nofun⟩
    | @next _ v note' _ run small _ ih =>
      have within : _ + (v ⫶ memory i note').size ≤ B i := bound ⟨i, (_, v ⫶ note'), run, short⟩
      have bits : bitSize note' + 1 = 2 * note'.size := length_bitsOf note'
      have pos := (s i).size_pos
      obtain ⟨rest, members⟩ := ih (by have := Nat.cast_le.1 small; omega)
      exact ⟨.next ((runs ⟨i, (_, v ⫶ note'), run, short⟩).mono (le_of_add_le_left within)) (le_of_add_le_right within)
        rest, List.forall_mem_cons.2 ⟨by rw [size_cons] at within; omega, members⟩⟩
  have all i := emits i (lists i) (Nat.le_add_left ..)
  exact .intro (hd.mk (ht.mk hs)).computes hB (fun i => (List.map_id' (l i)).symm ▸ (all i).1)
    ⟨B, hB, fun i => (all i).2⟩

variable {G : Type} [Gates G] [Enc G] {a o w t r : Γ.ι → ℕ}

/-- The number of a qubit on which a call acts; the registers come first. -/
private theorem val_called {w t r q : ℕ} {ins outs : List (Fin t)} {j : Fin r}
    (h : q < (Template.called (Template.place w w t r) ins outs j).length) :
    (Template.called (Template.place w w t r) ins outs j)[q].1 = let wires := (ins ++ outs).map (·.1)
      if q < wires.length then w * r + wires.getD q 0 else w * j + (q - wires.length) := by
  simp only [Template.called, List.getElem_append, List.length_map]
  split_ifs with low
  · rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map])]
    simp [Template.place, Template.number, -List.map_append]
  · simp [Template.place, Template.number]

section
variable {U : ∀ i, Density.StepList (a i + o i + w i) G} {V : Γ.ι → List BinaryTree} {N : Γ.ι → ℕ}
  (hU : Lng Γ V N (fun _ => ⊤) U) (small : Small Γ _ fun i s => s ∈ U i)
include hU small

private theorem lng_call {c : ∀ i, Bool × List (Fin (t i)) × List (Fin (t i)) × Fin (r i)} (hc : Poly Γ c)
    (hr : Poly Γ r) (hw : Poly Γ w)
    (wf : ∀ i, (c i).2.1.length = a i ∧ (c i).2.2.1.length = o i ∧ ((c i).2.1 ++ (c i).2.2.1).Nodup) :
    Lng Γ V N (fun _ => ⊤) fun i => Template.Step.write (U i) (Template.place (w i) (w i) (t i) (r i))
      (.call (c i).1 (c i).2.1 (c i).2.2.1 (c i).2.2.2) := by
  have wires : Poly Γ fun i => ((c i).2.1 ++ (c i).2.2.1).map (·.1) :=
    (hc.snd.fst.list_append hc.snd.snd.fst).list_map Poly.var.fin_val
  let number i q := let wires := ((c i).2.1 ++ (c i).2.2.1).map (·.1)
    if q < wires.length then w i * r i + wires.getD q 0 else w i * (c i).2.2.2 + (q - wires.length)
  have numbers : Poly (Γ.all fun _ => ℕ) fun p => number p.1 p.2.1 := by poly [number]
  have fits i := Template.fits_called (p := Template.place (w i) (w i) (t i) (r i)) (j := (c i).2.2.2) (wf i)
  let e i : Fin (a i + o i + w i) ↪ _ := ⟨fun q => List.get _ (q.cast (fits i).1.symm),
    (List.nodup_iff_injective_get.1 (fits i).2).comp (Fin.cast_injective _)⟩
  have moved {P} {s : ∀ p : (Γ.ext (fun i => Step (a i + o i + w i) G) P).ι, Step (a p.1 + o p.1 + w p.1) G}
      (hs : Poly _ s) : Poly _ fun p => (s p).along (e p.1) :=
    poly_along_of (f := fun p => number p.1) hs (numbers.feed (f := number) Ctx.Le.refl.ext⁺ .var fun _ => trivial)
      fun _ _ => val_called _
  have backward := hU.reverse.map_small (f := fun i s => s.inv.along (e i))
    (small.mono fun _ _ => List.mem_reverse.1) (moved (poly_step_inv .var))
  refine (Lng.either (.small hc.fst.eq_true) backward
    (hU.map_small (f := fun i s => s.along (e i)) small (moved .var))).congr fun i => ?_
  rw [Template.Step.write, dite_eq_left (fits i)]
  cases (c i).1 <;> simp [e, StepList.inv]

/-- The template is written out in time linear in the length of `U`. -/
theorem Lng.template_write {T : Γ.ι → Template G} (hT : Poly Γ T) (size : PBd Γ fun i => (T i).size) (hw : Poly Γ w)
    (wf : ∀ i, (T i).WellFormed (a i) (o i)) : Lng Γ V N (fun _ => ⊤) fun i => ((T i).write (U i) (w i)).circuit := by
  have steps := poly_template_steps hT size
  have hr := (polyU_template_r hT).toPoly
  have short : Small Γ _ fun i s => s ∈ (T i).steps := .of_le steps.leafCount fun _ _ => leafCount_le_of_mem
  refine hU.once fun hU => .flatMap (fun i _ => N i) (.small steps)
    (.unhide (V := fun i => enc (U i) :: V i) (M := fun _ => ⊤) (c := fun i _ => N i)
      (f := fun i s => s.write (U i) (Template.place (w i) (w i) (T i).qubits (T i).registerCount)) short ?_)
    ((Fit.refl.mul (.length steps)).of_le fun i => by simp) .top
  let Δ := Γ.ext _ fun i s => s ∈ (T i).steps
  have view : Poly Δ fun p => p.2.1.view := poly_template_view .var
  have call : Poly Δ fun p => p.2.1.view.getRight?.bind Sum.getLeft? :=
    view.sum_getRight?.option_bind (f := fun _ => Sum.getLeft?) Poly.var.sum_getLeft?
  let gates (p : Δ.ι) := p.2.1.view.getLeft?.toList.map fun g => (Step.gate g).along
    (Function.Embedding.inl.trans (Template.place (w p.1) (w p.1) (T p.1).qubits (T p.1).registerCount))
  have gate : Poly Δ gates :=
    view.sum_getLeft?.option_toList.list_map (poly_along_of (f := fun p q => w p.1.1 * (T p.1.1).registerCount + q)
      (poly_gate .var)
      (.nat_add (hw.nat_mul hr).weaken⁺ .var) fun _ _ => by simp [Template.place, Template.number])
  have data : Small Δ _ fun p c => p.2.1.view.getRight?.bind Sum.getLeft? = .some c :=
    .of_le call.leafCount fun _ _ called => called ▸ Nat.le_add_left ..
  let copy (p : Δ.ι) (c : Bool × List (Fin (T p.1).qubits) × List (Fin (T p.1).qubits) × Fin (T p.1).registerCount) :=
    Template.Step.write (U p.1) (Template.place (w p.1) (w p.1) (T p.1).qubits (T p.1).registerCount)
      (.call c.1 c.2.1 c.2.2.1 c.2.2.2)
  refine (Lng.option_elim (b := gates) (f := copy) (.small call) (.small gate.weakenSub)
    (.unhide (V := fun p : Δ.ι => enc (U p.1) :: V p.1) (M := fun _ => ⊤) (c := fun p _ => N p.1) (f := copy) data
      (lng_call hU.weaken⁺ small.weaken⁺ .var hr.weaken⁺ hw.weaken⁺ ?_))).congr ?_
  · rintro ⟨⟨i, s, mem⟩, c, called⟩
    cases s <;> cases called
    exact wf i _ mem
  · rintro ⟨i, s, mem⟩
    cases s <;> rfl

end

/-- The template is written out with the gates of a circuit whose operations are short. -/
theorem Lng.template_write_steps {C : Γ.ι → Common.QuantumCircuit G} {V : Γ.ι → List BinaryTree} {N : Γ.ι → ℕ}
    (steps : Lng Γ V N (fun _ => ⊤) fun i => (C i).steps) (small : Small Γ _ fun i s => s ∈ (C i).steps)
    (hw : Poly Γ fun i => (C i).otherQubits) {T : Γ.ι → Template G} (hT : Poly Γ T) (size : PBd Γ fun i => (T i).size)
    (wf : ∀ i, (T i).WellFormed (C i).inputQubits (C i).outputQubits) : Lng Γ V N (fun _ => ⊤) fun i =>
      let R := (T i).write (a := (C i).inputQubits) (o := (C i).outputQubits) ((C i).gates.map .gate) (C i).otherQubits
      (R.zeroQubits, R.out.map (·.1), R.circuit) := by
  refine .given (.small hT) hT.leafCount ?_
  keep hT
  have gate : Poly (Γ.ext _ fun i s => s ∈ (C i).steps) fun q => q.2.1.getLeft?.toList.map Step.gate :=
    Poly.var.sum_getLeft?.option_toList.list_map (Density.poly_gate .var)
  have gates i : (C i).steps.flatMap (·.getLeft?.toList.map Step.gate) = (C i).gates.map .gate := by
    rw [Common.QuantumCircuit.gates, List.filterMap_eq_flatMap_toList, List.map_flatMap]
  have long := (steps.flatMap_small small (f := fun _ s => s.getLeft?.toList.map Step.gate) gate).congr gates
  have short : Small Γ _ fun i s => s ∈ (C i).gates.map Step.gate := by
    obtain ⟨K, hK, le⟩ := small.image (f := fun _ s => s.getLeft?.toList.map Step.gate) gate
    refine ⟨K, hK, fun i s mem => ?_⟩
    obtain ⟨x, hx, mem⟩ := List.mem_flatMap.1 ((congrArg (s ∈ ·) (gates i)).mpr mem)
    exact (leafCount_le_of_mem mem).trans (le i _ ⟨x, hx, rfl⟩)
  have ht := polyU_template_w hT
  have registers := hw.nat_mul (polyU_template_r hT).toPoly
  have qubits := ht.toPoly.nat_add registers
  have out : Poly Γ fun i => (List.range (T i).qubits).map ((C i).otherQubits * (T i).registerCount + ·) :=
    ht.list_range.list_map (registers.weaken.nat_add .var)
  refine (Lng.small qubits).mk ((Lng.small (out.congr fun i => ?_)).mk (template_write long short hT size hw wf))
  refine List.ext_getElem (by simp [Template.write]) fun _ _ _ => ?_
  simp only [Template.write, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rfl

/-- A circuit that a described program lists: the numbers of its qubits, and its operations. -/
theorem Common.QuantumCircuit.streams_of_described {C : Γ.ι → Common.QuantumCircuit G} {d : Γ.ι → Table × ℕ}
    {p : Γ.ι → BinaryTree} (hd : Poly Γ d) (ht : PolyU Γ t) (hp : Poly Γ p)
    (h : ∀ i, ∃ A, DescribesAt (d i).1 nofun A (d i).2 ∧ (C i).IsUniform A (p i) (t i)) :
    Poly Γ (fun i => ((C i).outputQubits, (C i).otherQubits)) ∧ Streams Γ fun i => (C i).steps := by
  have first i : ∃ note A, DescribesAt (d i).1 nofun A (d i).2 ∧
      DeterministicTime A ((), p i) (t i)
        (· = enc ((C i).inputQubits, (C i).outputQubits, (C i).otherQubits) ⫶ note) ∧
        InTurn A (t i) note ((C i).steps.map enc) := by
    obtain ⟨A, described, _ | ⟨run, -, rest⟩⟩ := h i
    exact ⟨_, A, described, run, rest⟩
  choose note A described run rest using first
  have reply := Poly.of_described hd ht ((Poly.const ()).mk hp) fun i => ⟨_, _, described i, run i⟩
  exact ⟨reply.val_hd.val_tl.of_enc fun _ => rfl,
    (Streams.of_described hd ht reply.val_tl fun i => ⟨_, described i, rest i⟩).of_enc fun _ => List.map_id' _⟩

end QL

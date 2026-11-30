/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Reversible.Toffoli
import QL.Comb.List.Blocks

/-! # The programs of the tree machine in a circuit are replaced by NOT, controlled NOT and Toffoli gates -/

public section

namespace QL

variable {ι κ : Type}

attribute [local irreducible] compile

/-- The gates as gates of a circuit. -/
@[expose] def Toff.gates (l : Toff ι) : Circ ι := l.map fun g => .ccx g.1 g.2

theorem Toff.act_gates [HEnv] [DecidableEq ι] (l : Toff ι) (ψ : Amp ι) (y) :
    l.gates.act ψ y = ψ (run l.reverse y) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih => rw [List.reverse_cons, run_append]; exact ih _

/-- The number of ancillas for a program with `i` input and `o` output wires. -/
def Toff.room (c : BinaryTree) (fuel i o : ℕ) : ℕ := 2 * (compile c fuel i o).gates.length

/-- The reversible circuit of a program, with the ancillas `A`. -/
def Toff.program (c : BinaryTree) (fuel : ℕ) (ins outs A : List ι) : Toff ι :=
  .circuit (compile c fuel ins.length outs.length) ins outs A

section
variable {c : BinaryTree} {fuel B : ℕ} {ins outs A : List ι}

theorem Toff.room_eq {i o} : room c fuel i o = 2 * (compile c fuel i o).card := (rfl)

theorem Toff.program_eq :
    program c fuel ins outs A = .circuit (compile c fuel ins.length outs.length) ins outs A := (rfl)

theorem Toff.mem_program {g} (h : g ∈ program c fuel ins outs A) :
    (g.2 ∈ outs ∨ g.2 ∈ A) ∧ ∀ w ∈ g.1, w ∈ ins ∨ w ∈ A := mem_circuit h

theorem Toff.length_program_le (h : (Gate.xor c fuel ins outs).Within B) :
    (program c fuel ins outs A).length ≤ gateBound B := length_compile_le h A

theorem Toff.room_le (h : (Gate.xor c fuel ins outs).Within B) : room c fuel ins.length outs.length ≤ ancBound B :=
  two_mul_card_compile_le h

/-- The circuit contains a NOT gate. -/
theorem Toff.exists_not_mem_program (len : room c fuel ins.length outs.length ≤ A.length) :
    ∃ t, ([], t) ∈ program c fuel ins outs A :=
  exists_not_mem (show 0 < (compile c fuel ins.length outs.length).card by rw [card_compile]; positivity) len

end

namespace Gate

/-- The number of ancillas that the replacement of a gate needs. -/
@[expose] def anc : Gate ι → ℕ
  | xor c fuel ins outs => Toff.room c fuel ins.length outs.length
  | _ => 0

/-- The elementary gates that replace a gate, with the ancillas `A`. -/
@[expose] def lower (A : List ι) : Gate ι → Circ ι
  | xor c fuel ins outs => (Toff.program c fuel ins outs A).gates
  | g => [g]

variable {A : List ι} {g g' : Gate ι} {B : ℕ} {al : Allowed} {ph : Phase}

theorem lower_cases (g : Gate ι) : (∃ c fuel ins outs, g = xor c fuel ins outs) ∨
    g.Elem ∧ g.anc = 0 ∧ ∀ A, g.lower A = [g] := by
  cases g <;> simp [anc, lower]

theorem anc_le_cost : 3 * g.anc ≤ g.cost := by
  obtain ⟨c, fuel, ins, outs, rfl⟩ | h := g.lower_cases
  · exact (Toff.reversible_computation c fuel ins outs []).2.1
  · simp [h]

theorem cost_lower_le : (g.lower A).cost ≤ g.cost := by
  obtain ⟨c, fuel, ins, outs, rfl⟩ | h := g.lower_cases
  · refine le_trans ?_ (Toff.reversible_computation c fuel ins outs A).1
    simp [lower, Circ.cost, Toff.program, Toff.gates, Function.comp_def]
  · simp [h, Circ.cost]

theorem Within.anc_le (h : g.Within B) : g.anc ≤ ancBound B := by
  obtain ⟨c, fuel, ins, outs, rfl⟩ | h' := g.lower_cases
  exacts [Toff.room_le h, h'.2.1 ▸ Nat.zero_le _]

theorem Within.length_lower_le (h : g.Within B) : (g.lower A).length ≤ gateBound B := by
  obtain ⟨c, fuel, ins, outs, rfl⟩ | h' := g.lower_cases
  exacts [(List.length_map _).trans_le (Toff.length_program_le h), h'.2.2 A ▸ gateBound_pos B]

/-- A new gate is a controlled NOT on the wires of the gate and the ancillas. -/
theorem mem_lower (h : g' ∈ g.lower A) : g' = g ∧ g.Elem ∨ ∃ cs i, g' = ccx cs i ∧ (i ∈ g.targets ∨ i ∈ A) ∧
    ∀ w ∈ g'.wires, w ∈ g.wires ∨ w ∈ A := by
  obtain ⟨c, fuel, ins, outs, rfl⟩ | h' := g.lower_cases
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    have := Toff.mem_program hx
    exact .inr ⟨_, _, rfl, this.1, by simp only [wires, List.mem_append, List.mem_singleton]; grind⟩
  · exact .inl ⟨List.mem_singleton.1 (h'.2.2 A ▸ h), h'.1⟩

theorem elem_lower (h : g' ∈ g.lower A) : g'.Elem := by
  obtain ⟨rfl, elem⟩ | ⟨_, _, rfl, -⟩ := mem_lower h
  exacts [elem, trivial]

theorem targets_lower (h : g' ∈ g.lower A) : ∀ i ∈ g'.targets, i ∈ g.targets ∨ i ∈ A := by
  obtain ⟨rfl, -⟩ | ⟨_, _, rfl, own, -⟩ := mem_lower h
  exacts [fun _ => .inl, List.forall_mem_singleton.2 own]

theorem wires_lower (h : g' ∈ g.lower A) : ∀ i ∈ g'.wires, i ∈ g.wires ∨ i ∈ A := by
  obtain ⟨rfl, -⟩ | ⟨_, _, -, -, own⟩ := mem_lower h
  exacts [fun _ => .inl, own]

theorem WF.lower (wf : g.WF (al := al) (ph := ph)) (hA : A.Nodup) (fr : g.wires.Disjoint A) :
    (g.lower A).WF (al := al) (ph := ph) := by
  obtain ⟨c, fuel, ins, outs, rfl⟩ | h' := g.lower_cases
  · obtain ⟨read, written⟩ := List.disjoint_append_left.1 fr
    exact List.forall_mem_map.2 (Toff.wf_circuit hA read written wf.2)
  · exact h'.2.2 A ▸ List.forall_mem_singleton.2 wf

@[simp] theorem anc_map (e : ι → κ) : (g.map e).anc = g.anc := by cases g <;> simp [anc, map]

theorem lower_on (e : ι → κ) : (g.lower A).on e = (g.map e).lower (A.map e) := by
  cases g <;> try rfl
  simp [lower, Circ.on, Toff.program, map, ← Toff.circuit_on, Toff.gates, Toff.on]

theorem disjoint_wires_map {A : List κ} {e : ι → κ} (h : ∀ i, e i ∉ A) : (g.map e).wires.Disjoint A := fun _ hw => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 (wires_map .. ▸ hw)
  exact h i

/-- Where the ancillas hold zero the elementary gates act as the gate does. -/
theorem WF.act_lower [HEnv] [DecidableEq ι] (wf : g.WF (al := al) (ph := ph)) (hA : A.Nodup)
    (fr : g.wires.Disjoint A) (len : g.anc ≤ A.length) (ψ : Amp ι) {y : ι → Bool} (hy : ∀ i ∈ A, y i = false) :
    (g.lower A).act ψ y = g.act ψ y := by
  obtain ⟨c, fuel, ins, outs, rfl⟩ | h' := g.lower_cases
  case inr => rw [h'.2.2]; rfl
  obtain ⟨read, written⟩ := List.disjoint_append_left.1 fr
  obtain ⟨valid, run⟩ := (Toff.reversible_computation c fuel ins outs A).2.2 wf len hA read written
  have zero (i) (hi : i ∈ A) : flip c fuel ins outs y i = false := by
    simp [flip, show i ∉ outs from fun h => written h hi, hy i hi]
  rw [Gate.lower, Toff.act_gates, Toff.program, act_xor]
  conv_lhs => rw [← flip_flip wf y, ← run _ zero, valid.run_reverse_run]

/-- Ancillas that are blank stay blank. -/
theorem WF.act_lower_of_blank [Extra] [DecidableEq ι] (wf : g.WF (al := al) (ph := ph)) (hA : A.Nodup)
    (fr : g.wires.Disjoint A) (len : g.anc ≤ A.length) {ψ : Amp ι} (blank : ∀ y, ψ y ≠ 0 → ∀ i ∈ A, y i = false) :
    (g.lower A).act ψ = g.act ψ := funext fun y => by
  by_cases hy : ∀ i ∈ A, y i = false
  · exact wf.act_lower hA fr len ψ hy
  obtain ⟨c, fuel, ins, outs, rfl⟩ | h' := g.lower_cases
  case inr => rw [h'.2.2]; rfl
  obtain ⟨read, written⟩ := List.disjoint_append_left.1 fr
  obtain ⟨valid, run⟩ := (Toff.reversible_computation c fuel ins outs A).2.2 wf len hA read written
  have kept x i (hi : i ∈ A) : flip c fuel ins outs x i = x i := by
    simp [flip, show i ∉ outs from fun h => written h hi]
  rw [Gate.lower, Toff.act_gates, Toff.program, act_xor]
  refine .trans (b := 0) (by_contra fun ne => hy fun i hi => ?_) (.symm (by_contra fun ne => hy fun i hi => ?_))
  · have back := Toff.WF.run_reverse_run (y := y) (l := List.reverse _) (fun g hg => valid g (List.mem_reverse.1 hg))
    rw [List.reverse_reverse, run _ (blank _ ne)] at back
    rw [← back, kept _ _ hi, blank _ ne i hi]
  · exact (kept y i hi).symm.trans (blank _ ne i hi)

end Gate

/-- The number of ancillas. -/
@[expose] def Circ.anc (C : Circ ι) : ℕ := (C.map Gate.anc).foldr max 0

theorem Circ.anc_le_iff {C : Circ ι} {k : ℕ} : C.anc ≤ k ↔ ∀ g ∈ C, g.anc ≤ k := by
  induction C <;> simp_all [anc]

namespace Poly

variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Enc (ι i)] {A : ∀ i, List (ι i)} {g : ∀ i, Gate (ι i)}

derive_poly Toff.gates

private theorem gate_program (hg : Poly Γ g) :
    Poly Γ fun i => ((g i).view.getRight?.bind Sum.getRight?).bind Sum.getLeft? := by poly

private theorem card_compile {x : ∀ i, BinaryTree × UnaryNumber × List (ι i) × List (ι i)} (h : Poly Γ x) :
    PBd Γ fun i => (QL.compile (x i).1 (x i).2.1.n (x i).2.2.1.length (x i).2.2.2.length).card :=
  (PBd.size_compile (c := fun i => (x i).1) h.fst.2 (PolyU.bd h.snd.fst) (.length h.snd.snd.fst)
    (.length h.snd.snd.snd)).of_le fun _ =>
      ((Nat.le_add_left ..).trans (Nat.le_add_right ..)).trans (compile_has ..).size.ge

/-- The number of gates of the compiled circuit is computed by its formula; the circuit is not compiled for it. -/
private theorem polyU_card_compile {x : ∀ i, BinaryTree × UnaryNumber × List (ι i) × List (ι i)} (h : Poly Γ x) :
    PolyU Γ fun i => (QL.compile (x i).1 (x i).2.1.n (x i).2.2.1.length (x i).2.2.2.length).card := by
  have lines :
      PolyU Γ fun i => (2 * leafCount (x i).1 + 1 + (x i).2.2.1.length + (x i).2.1.n + (x i).2.2.2.length) * 79 :=
    (((((un_mul (const (UnaryNumber.mk 2)) h.fst.un_leafCount).un_succ).un_add h.snd.snd.fst.un_length).un_add
      h.snd.fst).un_add
      h.snd.snd.snd.un_length).un_mul (const (UnaryNumber.mk 79))
  refine Poly.share lines fun lines =>
    Poly.congr ((un_mul (un_mul lines lines) lines).un_mul (const (UnaryNumber.mk 3))) fun i =>
      congrArg UnaryNumber.mk ?_
  exact ((QL.card_compile ..).trans (congrArg (· * 3) (pow_three' _))).symm

theorem gate_anc (hg : Poly Γ g) : PolyU Γ fun i => (g i).anc := by
  refine Poly.congr (a' := fun i => UnaryNumber.mk (g i).anc)
    (option_elim (b := fun _ => UnaryNumber.mk 0) (f := fun _ x => UnaryNumber.mk
    (2 * (QL.compile x.1 x.2.1.n x.2.2.1.length x.2.2.2.length).card)) (gate_program hg) (const _)
    (un_mul (const (UnaryNumber.mk 2)) (polyU_card_compile var))) fun i => ?_
  cases g i <;> rfl

private theorem xor_gates {x : ∀ i, BinaryTree × UnaryNumber × List (ι i) × List (ι i)} (h : Poly Γ x) (hA : Poly Γ A)
    (spare : Small Γ ι fun i a => a ∈ A i) : Poly Γ fun i => Toff.circuit
      (QL.compile (x i).1 (x i).2.1.n (x i).2.2.1.length (x i).2.2.2.length) (x i).2.2.1 (x i).2.2.2 (A i) := by
  obtain ⟨m, hm, short⟩ := spare
  have ins := h.snd.snd.fst
  have outs := h.snd.snd.snd
  have count := ((PBd.const 6).mul (card_compile h)).add (.length outs)
  have names := ((PBd.const 3).mul ((ins.leafCount.add outs.leafCount).add hm)).add (.const 1)
  refine (toff_circuit (by poly) ins outs hA).resize
    (((count.mul names).add (.const 1)).of_le fun i => Toff.leafCount_circuit_le ?_)
  rintro w (e | e | e)
  · exact (leafCount_le_of_mem e).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  · exact (leafCount_le_of_mem e).trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  · exact (short _ w e).trans (Nat.le_add_left ..)

theorem gate_lower (hA : Poly Γ A) (hg : Poly Γ g) (spare : Small Γ ι fun i a => a ∈ A i) :
    Poly Γ fun i => (g i).lower (A i) := by
  refine Poly.congr (option_elim (b := fun i => [g i]) (f := fun i x => (Toff.circuit
    (QL.compile x.1 x.2.1.n x.2.2.1.length x.2.2.2.length) x.2.2.1 x.2.2.2 (A i)).gates) (gate_program hg)
      (hg.cons nil).weakenSub (Toff.gates.poly ?_)) fun i => ?_
  · exact (xor_gates (var (α := fun i => BinaryTree × UnaryNumber × List (ι i) × List (ι i))) hA.weaken spare.weaken :)
  cases g i <;> rfl

theorem foldr_max {α : Γ.ι → Type} [∀ i, Enc (α i)] {l : ∀ i, List (α i)} {f : ∀ i, α i → ℕ} (hl : Poly Γ l)
    (hf : PolyU (Γ.ext α fun i a => a ∈ l i) fun p => f p.1 p.2.1) :
    PolyU Γ fun i => ((l i).map (f i)).foldr max 0 := by
  have H (l : List ℕ) : (l.map UnaryNumber.mk).foldr (fun y x => ⟨max y.n x.n⟩) ⟨0⟩ =
      UnaryNumber.mk (l.foldr max 0) := by
    induction l <;> simp [*]
  refine (foldr_grow (f := fun _ (y x : UnaryNumber) => ⟨max y.n x.n⟩)
    (list_map (f := fun i a => UnaryNumber.mk (f i a)) hl hf) (const ⟨0⟩)
    (un_max var.fst var.snd) fun _ ⟨x⟩ ⟨y⟩ => by simp [QL.leafCount]; omega).congr fun i => ?_
  simp only [← H, List.map_map]; rfl

theorem circ_anc {C : ∀ i, Circ (ι i)} (h : Poly Γ C) : PolyU Γ fun i => (C i).anc := h.foldr_max (gate_anc var)

end Poly

end QL

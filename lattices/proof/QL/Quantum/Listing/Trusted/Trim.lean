/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Trusted.Given
public import QLStatement.Base.Model.Trim
import QL.Comb.List.Blocks
import QL.Poly.Tactic.Reuse.Keep

/-! # Other numbers of qubits: those on which no gate acts are omitted (proof of P02 Fact 19.2); input and output
registers of other lengths -/

public section

namespace QL

open Crypto Common QL.BinaryTree

/-! ## Units with other numbers of input and output wires -/

section
open Function

variable {a o a' o' A O : ℕ}

/-- The last input and output wires become further wires. -/
@[expose] def Hole.narrowWire (a' o' A O w : ℕ) : Fin A ⊕ Fin O ⊕ Fin w → Fin a' ⊕ Fin o' ⊕ Fin (A + O + w) :=
  Sum.elim (fun i => if h : i < a' then .inl ⟨i, h⟩ else .inr (.inr ((i.castAdd O).castAdd w)))
    (Sum.elim (fun i => if h : i < o' then .inr (.inl ⟨i, h⟩) else .inr (.inr ((i.natAdd A).castAdd w)))
      fun i => .inr (.inr (i.natAdd (A + O))))

/-- Only the first `a'` input wires, the others holding zero, and the first `o'` output wires are kept. -/
@[expose] def HUnit.narrow (T : HUnit A O) (a' o' : ℕ) : HUnit a' o' :=
  ⟨A + O + T.w, T.r, T.gates.on (Hole.narrowWire a' o' A O T.w) id⟩

namespace HUnit

variable {T : HUnit A O}

theorem narrowWire_injective {w} : (Hole.narrowWire a' o' A O w).Injective := by
  rintro (i | i | i) (j | j | j) <;> simp only [Hole.narrowWire, Sum.elim_inl, Sum.elim_inr] <;> (try split_ifs) <;>
    simp [Fin.ext_iff] <;> omega

theorem WF.narrow [HMode] [Phase] (h : T.WF a o) : (T.narrow a' o').WF a o :=
  ⟨h.wf.on narrowWire_injective injective_id, h.reads.on _ (by
    rintro (i | i | i) h
    · rfl
    · simp only [Hole.narrowWire, Sum.elim_inl, Sum.elim_inr] at h; split_ifs at h <;> cases h
    · cases h)⟩

theorem calls_narrow : (T.narrow a' o').calls = T.calls := HCirc.calls_on ..

theorem cost_narrow_le (ha : a' ≤ A) (ho : o' ≤ O) : (T.narrow a' o').cost ≤ 2 * T.cost := by
  simp only [cost, narrow, HCirc.cost_on]; omega

theorem law_narrow [HMode] [Phase] (h : T.WF a o) (β : HBox a o) (x : Fin a' → Bool) :
    ((T.narrow a' o').box h.narrow β).law x = ((T.box h β).law (padTo A (.ofFn x))).map fun y =>
      padTo o' (.ofFn y) := by
  have input : (Sum.elim x fun _ => false) ∘ Hole.narrowWire a' o' A O T.w =
      Sum.elim (padTo A (.ofFn x)) fun _ => false := by
    funext i
    rcases i with i | i | i <;> simp only [Hole.narrowWire, Function.comp_apply, Sum.elim_inl, Sum.elim_inr] <;>
      (try split_ifs with h) <;> simp_all [padTo]
  rw [law_box, law_box, narrow, h.wf.law_on narrowWire_injective injective_id, input]
  simp only [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun u => funext fun k => ?_)
  by_cases hk : k < O
  · have := (narrowWire_injective (o' := o')).extend_apply u (Sum.elim x fun _ => false) (.inr (.inl ⟨k, hk⟩))
    simpa [Hole.narrowWire, padTo, hk] using this
  · refine (extend_apply' u _ _ ?_).trans (by simp [padTo, hk])
    rintro ⟨i | i | i, e⟩ <;> simp only [Hole.narrowWire, Sum.elim_inl, Sum.elim_inr] at e <;> (try split_ifs at e) <;>
      simp [Fin.ext_iff] at e
    omega

end HUnit

theorem Poly.hunit_narrow {Γ : Ctx} {A O a' o' : Γ.ι → ℕ} {T : ∀ i, HUnit (A i) (O i)} (h : Poly Γ T) (ha : PolyU Γ a')
    (ho : PolyU Γ o') : Poly Γ fun i => (T i).narrow (a' i) (o' i) := by
  refine h.once ?_
  keep h
  have hA := h.hunit_a.toPoly
  have hO := h.hunit_o.toPoly
  refine hunit_mk ha ho ((h.hunit_a.un_add h.hunit_o).un_add (HUnit.polyU_w h)) (HUnit.polyU_r h)
    (hcirc_on h.hunit_gates ?_ var)
  refine sum_elim var ?_ (sum_elim var ?_ ((hA.nat_add hO).weaken.weaken.weaken.fin_natAdd var).inr.inr) <;> poly

end

/-! ## The qubits on which no gate acts are omitted -/

variable {G : Type} [Gates G]

namespace Common.QuantumCircuit

variable {C : QuantumCircuit G} {k : ℕ}

theorem gates_trim : C.trim.gates = C.gates.attach.map trimGate :=
  List.filterMap_map.trans (congrFun List.filterMap_eq_map _)

theorem unitary_trim : C.trim.Unitary := List.forall_mem_map.2 fun _ _ => rfl

theorem WellFormed.trim (h : C.WellFormed) : C.trim.WellFormed := by
  rw [QuantumCircuit.trim, show C.trimSteps = (C.gates.attach.map trimGate).map .inl from List.map_map.symm]
  refine .of_gates (List.forall_mem_map.2 ?_)
  rintro ⟨g, hg⟩ - _ ⟨j, hj, rfl⟩
  have := h.input g (mem_gates.1 hg) _ ⟨j, hj, rfl⟩
  change _ ≤ C.renumber (g.qubit j)
  unfold renumber; split <;> omega

theorem size_trim_le_of_arity (hk : ∀ g : G, Gates.arity g ≤ k) :
    C.trim.size ≤ C.inputQubits + C.outputQubits + (k + 1) * C.gates.length := by
  have h : C.touched.length ≤ k * C.gates.length :=
    (List.length_flatMap_le_mul fun g _ => List.length_ofFn.trans_le (hk g.gate)).trans_eq (mul_comm ..)
  have : (C.used.map (C.inputQubits + C.outputQubits + ·)).length ≤ C.touched.length :=
    (List.subperm_of_subset ((List.nodup_range.filter _).map (add_right_injective _)) fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact of_decide_eq_true (List.mem_filter.1 hj).2).length_le
  simp only [size, trimSteps, usedCount, List.length_map, List.length_attach, add_one_mul] at *
  omega

/-- The further qubits that are kept. -/
def keep (C : QuantumCircuit G) (j : Fin C.usedCount) : Fin C.otherQubits :=
  ⟨C.used[j], List.mem_range.1 (List.mem_filter.1 (List.getElem_mem _)).1⟩

theorem keep_injective : C.keep.Injective := fun _ _ e =>
  Fin.ext ((List.nodup_range.filter _).getElem_inj_iff.1 (congrArg Fin.val e))

/-- All qubits that are kept. -/
private def old (C : QuantumCircuit G) (i : Fin (C.inputQubits + C.outputQubits + C.usedCount)) :
    Fin (C.inputQubits + C.outputQubits + C.otherQubits) :=
  Fin.addCases (Fin.castAdd _) (fun j => (C.keep j).natAdd _) i

private theorem old_castAdd (i) : C.old (.castAdd _ i) = i.castAdd _ := Fin.addCases_left ..

private theorem old_natAdd (j) : C.old (.natAdd _ j) = (C.keep j).natAdd _ := Fin.addCases_right ..

private theorem old_injective : C.old.Injective := fun i j e => by
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [old_castAdd, old_natAdd, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at e ⊢
  · exact e
  · omega
  · omega
  · exact congrArg (_ + ·.1) (keep_injective (Fin.ext (Nat.add_left_cancel e)))

private theorem old_trimGate (g : {g // g ∈ C.gates}) : C.old ∘ (trimGate g).qubit = g.1.qubit := by
  funext j
  by_cases h : (g.1.qubit j : ℕ) < C.inputQubits + C.outputQubits
  · have : (trimGate g).qubit j = Fin.castAdd _ ⟨_, h⟩ := Fin.ext (ite_eq_left h)
    rw [Function.comp, this, old_castAdd]; rfl
  · have : (trimGate g).qubit j = Fin.natAdd _ ⟨_, List.idxOf_lt_length_iff.2 (mem_used g.2 j h)⟩ :=
      Fin.ext (ite_eq_right h)
    refine ((congrArg C.old this).trans (old_natAdd _)).trans ?_
    exact Fin.ext ((congrArg (_ + ·) (List.getElem_idxOf _)).trans (Nat.add_sub_cancel' (not_lt.1 h)))

section
variable [Spelling G]

/-- The gates of the unit are those of the trimmed unit on the qubits that are kept. -/
theorem gates_unit_eq_trim : C.unit.gates = C.trim.unit.gates.on (Sum.map id (Sum.map id C.keep)) id := by
  have wires (q) : Sum.map id (Sum.map id C.keep) ((Hole.wires ..).symm q) =
      (Hole.wires C.inputQubits C.outputQubits C.otherQubits).symm (C.old q) := by
    obtain ⟨s, rfl⟩ := (Hole.wires C.inputQubits C.outputQubits C.usedCount).surjective q
    rw [Equiv.symm_apply_apply, Equiv.eq_symm_apply]
    rcases s with i | i | i
    exacts [(old_castAdd ((i.castAdd C.outputQubits))).symm, (old_castAdd (i.natAdd C.inputQubits)).symm,
      (old_natAdd i).symm]
  have gate (g : {g // g ∈ C.gates}) : (trimGate g).hgates.map (HGate.map C.old id) = g.1.hgates (ρ := Fin 0) := by
    have same q (e : q = g.1.qubit) hq : ⟨g.1.gate, q, hq⟩ = g.1 := by subst e; rfl
    exact (Placed.map_hgates _ old_injective).trans (congrArg _ (same _ (old_trimGate g) _))
  have all : (C.trim.gates.flatMap Placed.hgates).map (HGate.map C.old id) =
      C.gates.flatMap (Placed.hgates (ρ := Fin 0)) := by
    rw [gates_trim, List.map_flatMap, List.flatMap_map, List.flatMap_congr fun g _ => gate g, ← List.flatMap_map,
      List.attach_map_subtype_val]
  dsimp only [unit]
  rw [HCirc.on_on, ← all]
  simp [wires, HCirc.on, HCirc.of, HGate.map_map]

variable [Gates.Matrices G] [Gates.Lawful G] {E : HEnv} [Spelling.Sound G E] [HMode] [Phase] [Hosts G]

theorem emb_trim (h : C.WellFormed) : ∃ e, (C.trim.box h.trim (blank _) E).Emb (C.box h C.blank E) e := by
  have pull : Pulls (C.unit.gates.act (.empty E)) (HCirc.pad (Sum.map id (Sum.map id C.keep)))
      (C.trim.unit.gates.act (.empty E)) := by
    rw [gates_unit_eq_trim]
    exact HCirc.pulls_pad (Function.injective_id.sumMap (Function.injective_id.sumMap keep_injective)) _
  have pad := HUnit.WF.emb_pad (h.trim.unit 0 0) (h.unit 0 0) keep_injective (.empty E) pull
  exact ⟨_, ((emb_unit h.trim).trans pad).trans (emb_box h)⟩

include E

theorem law_trim (h : C.WellFormed) (x) : C.trim.law x = C.law x :=
  have ⟨_, he⟩ := emb_trim h
  ((law_box h.trim x E).symm.trans (he.law x).symm).trans (law_box h x E)

theorem orc_trim (h : C.WellFormed) {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] :
    (C.trim.solver : RandomFunction I O) = C.solver :=
  funext fun _ => by simp only [solver, asOracle, law_trim h]

end

/-! ## Registers of other lengths -/

variable {a' o' : ℕ}

/-- The qubits get new places; those outside the input stay outside. -/
theorem WellFormed.relabel (h : C.WellFormed) {a o w : ℕ}
    {e : Fin (C.inputQubits + C.outputQubits + C.otherQubits) → Fin (a + o + w)}
    (inj : e.Injective) (outside : ∀ q : Fin _, C.inputQubits ≤ q → a ≤ e q) :
    WellFormed ⟨a, o, w, C.steps.map (Sum.map (fun g => ⟨g.gate, e ∘ g.qubit, inj.comp g.distinct⟩) e)⟩ := by
  refine ⟨fun g hg q hq => ?_, h.measured.map _ ?_⟩
  · obtain ⟨g | _, hg', ⟨⟩⟩ := List.mem_map.1 hg
    rw [target_comp g inj] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact outside p (h.input g hg' p hp)
  · rintro (_ | q) (g | _) H _ _ ⟨⟩ ⟨⟩ hq
    rw [target_comp g inj] at hq
    obtain ⟨p, hp, same⟩ := hq
    exact H q g rfl rfl (inj same ▸ hp)

theorem WellFormed.resize (h : C.WellFormed) (a' o' : ℕ) : (C.resize a' o').WellFormed :=
  h.relabel move_injective fun q hq => by simp only [move, moved]; split_ifs <;> omega

private theorem gates_resize : (C.resize a' o').gates =
    C.gates.map fun g => ⟨g.gate, C.move a' o' ∘ g.qubit, move_injective.comp g.distinct⟩ := by
  simp only [gates, List.filterMap_map, List.map_filterMap]
  exact List.filterMap_congr fun s _ => by cases s <;> rfl

theorem length_gates_resize : (C.resize a' o').gates.length = C.gates.length := by
  rw [gates_resize, List.length_map]

private theorem padTo_padTo {n m : ℕ} {l : List Bool} (h : l.length ≤ m) : padTo n (.ofFn (padTo m l)) = padTo n l := by
  rw [ofFn_padTo h]
  grind [padTo]

private theorem prefix_padTo {n : ℕ} {u l : List Bool} (h : u.length ≤ n) (h' : u.length ≤ l.length) :
    u <+: .ofFn (padTo n l) ↔ u <+: l := by
  rw [List.prefix_iff_eq_take, List.prefix_iff_eq_take]
  refine Eq.congr_right (List.ext_getElem (by simp; omega) fun k hk hk' => ?_)
  simp [padTo, show k < l.length by simp at hk'; omega]

variable [Spelling G]

private theorem unit_resize : (C.resize a' o').unit = C.unit.narrow a' o' := by
  have wires (q) :
      (Hole.wires ..).symm (C.move a' o' q) = Hole.narrowWire a' o' C.inputQubits C.outputQubits C.otherQubits
        ((Hole.wires ..).symm q) := by
    obtain ⟨s, rfl⟩ := (Hole.wires C.inputQubits C.outputQubits C.otherQubits).surjective q
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq]
    rcases s with i | i | i <;> simp only [Hole.narrowWire, Sum.elim_inl, Sum.elim_inr] <;> (try split_ifs) <;>
      simp [move, moved, Hole.wires, Fin.ext_iff, *]; omega
  refine congrArg (HUnit.mk _ 0) ?_
  rw [gates_resize, List.flatMap_map, ← funext fun g => Placed.map_hgates g move_injective]
  simp [unit, HCirc.on, HCirc.of, List.map_flatMap, HGate.map_map, Function.comp_def, wires]

variable [Gates.Matrices G] [Gates.Lawful G] {E : HEnv} [Spelling.Sound G E] [HMode] [Phase] [Hosts G]
include E

theorem law_resize (h : C.WellFormed) (x : Fin a' → Bool) :
    (C.resize a' o').law x = (C.law (padTo _ (.ofFn x))).map fun y => padTo o' (.ofFn y) := by
  rw [← law_unit (h.resize a' o'), ← law_unit h, ← HUnit.law_narrow]
  congr 2
  exact unit_resize

theorem orc_resize (h : C.WellFormed) {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [∀ x, Enc.Injective (O x)]
    {x : I} {y : O x} (hx : (bitsOf x).length ≤ C.inputQubits)
    (hx' : (bitsOf x).length ≤ a') (hy : (bitsOf y).length < C.outputQubits) (hy' : (bitsOf y).length < o') :
    ((C.resize a' o').solver : RandomFunction I O) x (some y) =
      (C.solver : RandomFunction I O) x (some y) := by
  simp only [solver, asOracle, hx, hx', ite_true]
  rw [show (fun k : Fin a' => (bitsOf x).getD k false) = padTo a' (bitsOf x) from rfl, law_resize h, padTo_padTo hx',
    PMF.map_comp, PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun u => ?_
  congr 1
  rw [eq_iff_iff, eq_comm, @eq_comm _ (some y), Function.comp, reading_eq_some, reading_eq_some]
  exact prefix_padTo hy' (by simpa)

theorem test_resize (h : C.WellFormed) {I : Type} [Enc I] {x : I} (hx : (bitsOf x).length ≤ C.inputQubits)
    (hx' : (bitsOf x).length ≤ a') (ho : 0 < C.outputQubits) (ho' : 0 < o') :
    ((C.resize a' o').decider : RandomFunction I _) x = C.decider x := by
  simp only [decider, asOracle, hx, hx', ite_true]
  rw [show (fun k : Fin a' => (bitsOf x).getD k false) = padTo a' (bitsOf x) from rfl, law_resize h, padTo_padTo hx',
    PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun u => ?_)
  simp [List.head?_eq_getElem?, padTo, ho, ho']

end Common.QuantumCircuit

variable [Enc G]

open Placed

theorem Poly.circuit_trim {Γ : Ctx} {C : Γ.ι → QuantumCircuit G} (h : Poly Γ C) : Poly Γ fun i => (C i).trim := by
  refine h.once ?_
  keep h
  have ha : PolyU Γ fun i => (C i).inputQubits := h.circuit_a
  have ho : PolyU Γ fun i => (C i).outputQubits := h.circuit_o
  have hg : Poly Γ fun i => (C i).gates.map numbered :=
    h.circuit_placed.of_enc fun i => by simp only [enc_eq_list, List.map_map, Function.comp_def, enc_numbered]
  have hn : Poly Γ fun i => (C i).inputQubits + (C i).outputQubits := (ha.un_add ho).toPoly
  have hw := h.circuit_w
  have ht : Poly Γ fun i => (C i).touched :=
    (hg.list_flatMap (f := fun _ g => g.2) var.snd).congr fun i => List.flatMap_map ..
  refine ht.once ?_
  keep ht
  have hu : Poly Γ fun i => (C i).used := by poly [QuantumCircuit.used]
  refine hu.once ?_
  keep hu
  have hr : Poly Γ fun i => ((C i).gates.map numbered).map fun g =>
      (Sum.inl (g.1, g.2.map (C i).renumber) : BinaryTree × List ℕ ⊕ Unit) := by poly [QuantumCircuit.renumber]
  refine (ha.mk (ho.mk (hu.un_length.mk hr))).of_enc fun i =>
    congrArg (fun t => _ ⫶ _ ⫶ _ ⫶ t) ?_
  conv_lhs => rw [← List.attach_map_subtype_val (C i).gates]
  simp only [enc_eq_list, QuantumCircuit.trimSteps, List.map_map]
  refine congrArg list (List.map_congr_left fun g _ => congrArg (BinaryTree.nil ⫶ ·) (.trans ?_ (enc_numbered _)))
  simp only [Function.comp, numbered, List.map_ofFn]; rfl

theorem Poly.circuit_resize {Γ : Ctx} {C : Γ.ι → QuantumCircuit G} {a' o' : Γ.ι → ℕ} (h : Poly Γ C) (ha : PolyU Γ a')
    (ho : PolyU Γ o') : Poly Γ fun i => (C i).resize (a' i) (o' i) := by
  refine h.once ?_
  keep h
  have ha₀ := h.circuit_a
  have ho₀ := h.circuit_o
  have hw := h.circuit_w
  have hs : Poly Γ fun i => (C i).steps.map (Sum.map numbered Fin.val) :=
    PolyT.congr h.circuit_steps fun i => by
      simp only [enc_eq_list, List.map_map, Function.comp_def, enc_numbered_step]
  have hr : Poly Γ fun i => ((C i).steps.map (Sum.map numbered Fin.val)).map (Sum.map
      (fun g => (g.1, g.2.map (QuantumCircuit.moved (C i).inputQubits (C i).outputQubits (a' i) (o' i))))
        (QuantumCircuit.moved (C i).inputQubits (C i).outputQubits (a' i) (o' i))) := by
    poly [QuantumCircuit.moved]
  refine (ha.mk (ho.mk (((ha₀.un_add ho₀).un_add hw).mk hr))).of_enc fun i =>
    congrArg (fun t => _ ⫶ _ ⫶ _ ⫶ t) ?_
  simp only [enc_eq_list, List.map_map]
  refine congrArg list (List.map_congr_left fun s _ => .trans ?_ (enc_numbered_step _))
  cases s with
  | inl g => simp only [Function.comp, Sum.map_inl, numbered, List.map_ofFn]; rfl
  | inr => rfl

end QL

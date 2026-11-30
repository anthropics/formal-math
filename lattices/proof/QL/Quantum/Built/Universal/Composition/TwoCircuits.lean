/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Trusted.Two
import QL.Run.Long.Rules.Cases
import QL.Run.Long.Rules.Shared
public import QL.Run.Long.Rules.Basic
public import QL.Quantum.Listing.Trusted.Template
import QL.Quantum.Texts.Close.Near
public import QLStatement.Base.Tie.Given.TwoCopies

/-! # Two circuits as subroutines (P03, proof of Lemma 18.8, last sentence of the first step)

A register has the further qubits of both circuits, and each circuit acts on its part. -/

public section

namespace QL

open Common Function

variable {G : Type} [Gates G] {a' o' : ℕ}

namespace Common.QuantumCircuit

variable (C D : QuantumCircuit G)

/-- The first circuit on the first part of the register. -/
@[expose] def left [Spelling G] : HUnit (C.inputQubits + D.inputQubits) (C.outputQubits + D.outputQubits) :=
  ⟨C.otherQubits + D.otherQubits, 0, C.unit.spreadOn (Nat.le_add_right ..) (Nat.le_add_right ..) (Fin.castAdd _) id⟩

/-- The second circuit on the second part of the register. -/
@[expose] def right [Spelling G] :
    HCirc (Fin (C.inputQubits + D.inputQubits) ⊕ Fin (C.outputQubits + D.outputQubits) ⊕
      Fin (C.otherQubits + D.otherQubits)) (Fin 0) :=
  D.unit.spreadOn (Nat.le_add_left ..) (Nat.le_add_left ..) (Fin.natAdd _) id

variable {C D}

section
variable [Spelling G] [HMode] [Phase] [Hosts G]

theorem WellFormed.left (h : C.WellFormed) : (C.left D).WF 0 0 :=
  (h.unit 0 0).spreadOn (Fin.castAdd_injective ..) injective_id

theorem WellFormed.right (h : D.WellFormed) : ((C.left D).twin (C.right D)).WF 0 0 :=
  (h.unit 0 0).spreadOn (Fin.natAdd_injective ..) injective_id

/-- The box whose subroutines are `C` and `D`. -/
@[expose] noncomputable def pairBox (hC : C.WellFormed) (hD : D.WellFormed) (E : HEnv) :
    HBox (C.inputQubits + D.inputQubits) (C.outputQubits + D.outputQubits) :=
  HUnit.boxTwo hC.left hD.right (.empty E)

/-- The qubits on which no gate acts are omitted from the registers. -/
theorem emb_pairBox_trim {E : HEnv} (hC : C.WellFormed) (hD : D.WellFormed) :
    ∃ e, (pairBox hC.trim hD.trim E).Emb (pairBox (C := C) (D := D) hC hD E) e := by
  let keep : Fin (C.usedCount + D.usedCount) → Fin (C.otherQubits + D.otherQubits) :=
    finSumFinEquiv ∘ Sum.map C.keep D.keep ∘ finSumFinEquiv.symm
  have inj : keep.Injective := finSumFinEquiv.injective.comp
    ((keep_injective.sumMap keep_injective).comp finSumFinEquiv.symm.injective)
  have keep_left i : keep (i.castAdd _) = (C.keep i).castAdd _ := by simp [keep]
  have keep_right i : keep (i.natAdd _) = (D.keep i).natAdd _ := by simp [keep]
  have wires :
      (Sum.map id (Sum.map id keep) : Fin (C.inputQubits + D.inputQubits) ⊕ Fin (C.outputQubits + D.outputQubits) ⊕ _ →
        _).Injective :=
    injective_id.sumMap (injective_id.sumMap inj)
  obtain ⟨first, second⟩ : (C.left D).gates = (C.trim.left D.trim).gates.on (Sum.map id (Sum.map id keep)) id ∧
      C.right D = (C.trim.right D.trim).on (Sum.map id (Sum.map id keep)) id := by
    constructor <;> refine (congrArg (HCirc.on · _ _) gates_unit_eq_trim).trans ((HCirc.on_on ..).trans
      (.trans (congrArg (HCirc.on _ · _) (funext fun i => ?_)) (HCirc.on_on ..).symm)) <;> rcases i with i | i | i
    exacts [rfl, rfl, congrArg (Sum.inr ∘ Sum.inr) (keep_left i).symm,
      rfl, rfl, congrArg (Sum.inr ∘ Sum.inr) (keep_right i).symm]
  have padded := HUnit.WF.emb_pad (hC.trim.left (D := D.trim)) (hC.left (D := D)) inj (.empty E)
    ((congrArg (fun l => Pulls (HCirc.act _ l) _ _) first).mpr (HCirc.pulls_pad wires _))
  have padded' := HUnit.WF.emb_pad (hD.trim.right (C := C.trim)) (hD.right (C := C)) inj (.empty E)
    ((congrArg (fun l => Pulls (HCirc.act _ l) _ _) second).mpr (HCirc.pulls_pad wires _))
  exact ⟨_, padded.inj, padded.zero, padded.V, padded.adv, padded.env, padded'.V⟩

end

theorem cost_left_add_le [Spelling G] : (C.left D).cost + (C.right D).cost ≤ 2 * (C.size + D.size) := by
  have first : C.inputQubits + C.outputQubits + C.otherQubits + 0 + C.unit.gates.cost ≤ _ := C.cost_unit_le
  have second : D.inputQubits + D.outputQubits + D.otherQubits + 0 + D.unit.gates.cost ≤ _ := D.cost_unit_le
  have left : (C.left D).gates.cost = C.unit.gates.cost := HCirc.cost_on ..
  have right : (C.right D).cost = D.unit.gates.cost := HCirc.cost_on ..
  change C.inputQubits + D.inputQubits + (C.outputQubits + D.outputQubits) + (C.otherQubits + D.otherQubits) + 0 +
    (C.left D).gates.cost + _ ≤ _
  omega

/-! ### The two circuits in the trusted format -/

theorem gates_beside (k : Bool) :
    (C.beside D k).gates = bif k then D.spread C.otherQubits (by simp) else C.spread 0 (by simp) :=
  List.filterMap_map.trans List.filterMap_some

variable {A O W d : ℕ} (fits : C.inputQubits ≤ A ∧ C.outputQubits ≤ O ∧ d + C.otherQubits ≤ W)

/-- The places of the input, output and further qubits. -/
private def wire : Fin C.inputQubits ⊕ Fin C.outputQubits ⊕ Fin C.otherQubits → Fin A ⊕ Fin O ⊕ Fin W :=
  Sum.map (.castLE fits.1) (Sum.map (.castLE fits.2.1) fun i => ⟨d + i, by omega⟩)

private theorem wire_injective : (wire fits).Injective :=
  (Fin.castLE_injective _).sumMap ((Fin.castLE_injective _).sumMap fun _ _ e => Fin.ext (by simpa using e))

private theorem spread_eq : C.spread d fits = C.gates.map fun g =>
    ⟨g.gate, (Hole.wires A O W ∘ wire fits ∘ (Hole.wires ..).symm) ∘ g.qubit,
      (((Hole.wires ..).injective.comp ((wire_injective fits).comp (Equiv.injective _))).comp g.distinct)⟩ := by
  have place (q : Fin _) : C.placeAmong A O d q = Hole.wires A O W (wire fits ((Hole.wires ..).symm q)) := by
    obtain ⟨i, rfl⟩ := (Hole.wires C.inputQubits C.outputQubits C.otherQubits).surjective q
    rw [Equiv.symm_apply_apply]
    rcases i with i | i | i <;>
      simp [QuantumCircuit.placeAmong, Hole.wires, wire, (Nat.le_add_right ..).not_gt, add_assoc, ← Nat.sub_sub]
  refine List.map_congr_left fun g _ => ?_
  congr 1
  exact funext fun j => Fin.ext (place _)

private theorem WellFormed.spread (hC : C.WellFormed) : WellFormed ⟨A, O, W, (C.spread d fits).map .inl⟩ := by
  refine ⟨fun g hg q hq => ?_, List.pairwise_map.2 (List.pairwise_of_forall fun _ _ _ _ => nofun)⟩
  obtain ⟨_, hg, ⟨⟩⟩ := List.mem_map.1 hg
  obtain ⟨g, mem, rfl⟩ := List.mem_map.1 hg
  obtain ⟨j, target, rfl⟩ := hq
  have outside := hC.input g (by simpa [gates, List.mem_filterMap] using mem) _ ⟨j, target, rfl⟩
  grind [placeAmong]

private theorem on_spread [Spelling G] :
    (HCirc.of ((C.spread d fits).flatMap Placed.hgates)).on (Hole.wires A O W).symm id =
      C.unit.gates.on (wire fits) id := by
  rw [spread_eq, List.flatMap_map, List.flatMap_congr fun g _ => (Placed.map_hgates g ((Hole.wires ..).injective.comp
    ((wire_injective fits).comp (Equiv.injective _)))).symm, ← List.map_flatMap]
  simp [unit, HCirc.on, HCirc.of, HGate.map_map, Function.comp_def]

/-- The units of the two circuits are those of the box for the pair. -/
theorem unit_beside [Spelling G] (k : Bool) :
    (C.beside D k).unit.gates = bif k then C.right D else (C.left D).gates := by
  refine (congrArg (fun l => (HCirc.of (List.flatMap Placed.hgates l)).on _ id) (gates_beside _)).trans ?_
  cases k
  · refine (on_spread (by simp)).trans (congrArg (HCirc.on _ · _) (funext ?_))
    rintro (_ | _ | _)
    exacts [rfl, rfl, congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (zero_add _))]
  · exact on_spread (by simp)

theorem wf_beside (hC : C.WellFormed) (hD : D.WellFormed) : ∀ k, (C.beside D k).WellFormed
  | false => hC.spread (by simp)
  | true => hD.spread (by simp)

end Common.QuantumCircuit

namespace HUnit

/-- The unit with copies of `C` and `D` in the place of the calls of the two kinds, as a trusted circuit. -/
@[expose] def circuitTwo [Spelling G] (S : HUnit a' o') (C D : Common.QuantumCircuit G) : Common.QuantumCircuit G :=
  ((C.left D).fillTwo (C.right D) S.expand).bare G

variable {S : HUnit a' o'} {C D : Common.QuantumCircuit G}

theorem unitary_circuitTwo [Spelling G] : (S.circuitTwo C D).Unitary := List.forall_mem_map.2 fun _ _ => rfl

theorem size_circuitTwo_le [Spelling G] : (S.circuitTwo C D).size ≤ 96 * S.cost * (1 + (C.size + D.size)) := by
  refine size_bare.trans (cost_fillTwo.trans
    ((Nat.mul_le_mul (Nat.mul_le_mul_left _ cost_expand_le)
      (Nat.add_le_add_left QuantumCircuit.cost_left_add_le _)).trans ?_))
  nlinarith [Nat.zero_le S.cost]

variable [Spelling G]

private theorem elem_filled : ((C.left D).fillTwo (C.right D) S.expand).gates.All HGate.Elem := by
  refine HCirc.elem_on (.flatMap (f := (C.left D).pieceTwo (C.right D)) fun g hg => elem_piece ?_ ?_) _ _
  · have := elem_expand.unroll g hg
    cases g <;> exact this
  · cases g.second <;> exact HCirc.elem_on QuantumCircuit.elem_unit _ _

variable [mode : HMode] [Phase] [Hosts G]
  (h : S.WF (mode := mode.both) (C.inputQubits + D.inputQubits) (C.outputQubits + D.outputQubits)) (hC : C.WellFormed)
  (hD : D.WellFormed)
include h hC hD

private theorem wf_filled : ((C.left D).fillTwo (C.right D) S.expand).WF 0 0 :=
  wf_fillTwo hC.left hD.right (letI := mode.both; h.expand)

theorem WF.circuitTwo : (S.circuitTwo C D).WellFormed := wf_bare (wf_filled h hC hD).reads

variable [Gates.Matrices G] [Gates.Lawful G] {E : HEnv} [Spelling.Sound G E]

theorem emb_circuitTwo : ∃ e, (S.box (mode := mode.both) h (QuantumCircuit.pairBox hC hD E)).Emb
    ((S.circuitTwo C D).box (h.circuitTwo hC hD) (QuantumCircuit.blank _) E) e := by
  let β := QuantumCircuit.pairBox hC hD E
  obtain ⟨_, expanded⟩ := (letI := mode.both; emb_expand h β)
  obtain ⟨_, filled⟩ := emb_fillTwo hC.left hD.right (letI := mode.both; h.expand) (.empty E)
  exact ⟨_, (expanded.trans filled).trans (emb_bare (G := G) (wf_filled h hC hD) elem_filled rfl)⟩

end HUnit

/-! ## Marked steps -/

section
open P03

variable {a o : ℕ} {J : HJob}

variable (G) in
/-- The steps of `J.written`; those for a call of the second subroutine are marked. -/
@[expose, reducible] def HJob.marked [Spelling G] (J : HJob) : Marked G :=
  ⟨J.w, J.r, J.gates.unroll.flatMap fun g => (g.steps (G := G)).map (·, g.second)⟩

theorem HJob.calls_marked [Spelling G] (k : Bool) : (J.marked G).calls k = J.gates.kinds k := by
  change List.countP _ (List.flatMap _ _) = List.countP _ _
  induction J.gates.unroll with
  | nil => rfl
  | cons g l ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_cons, add_comm]
    rcases g with _ | ⟨_, _, _, _, _ | _⟩ | _ <;> cases k <;> simp [HGate.steps, HGate.Calls, HGate.flag, HGate.second]

variable [HMode] [Phase]

theorem HJob.WF.marked [Spelling G] (h : J.WF a o) : (J.marked G).WF a o := by
  have steps : (Template.mk _ _ [(1, (J.marked G).steps.map (·.1))]).steps = (J.written G).steps := by
    rw [steps_written]
    simp [Template.steps, List.map_flatMap, Function.comp_def]
  intro s hs
  have := h.written s (steps ▸ hs)
  cases s <;> exact this

end

/-! ## Quasi-linear time -/

private theorem steps_circuitTwo [Spelling G] (S : HUnit a' o') (C D : Common.QuantumCircuit G) :
    (S.circuitTwo C D).steps =
    S.expand.gates.unroll.flatMap fun g => ((C.left D).pieceTwo (C.right D) g).unroll.flatMap
      ((C.left D).placing G S.expand) := by
  simp only [HUnit.circuitTwo, HUnit.placed, HUnit.fillTwo, HCirc.unroll_on, List.flatMap_map, List.map_flatMap]
  exact (congrArg _ HCirc.unroll_flatMap).trans List.flatMap_assoc

variable [Spelling G] [Enc G] [Spelling.Polys G] [Gates.Bounded G] {Γ : Ctx} {V : Γ.ι → List BinaryTree}
  {N a' o' : Γ.ι → ℕ} {C D : Γ.ι → Common.QuantumCircuit G} {S : ∀ i, HUnit (a' i) (o' i)}

private theorem hunit_circuitTwo_of_dims (hE : Poly Γ fun i => (S i).expand)
    (mass : PBd Γ fun i => (S i).expand.gates.mass) (cost : PBd Γ fun i => (S i).cost)
    (hC : Lng Γ V N (fun _ => ⊤) C) (hD : Lng Γ V N (fun _ => ⊤) D) (lg : PBd Γ fun i => (N i).log2)
    (aC : Poly Γ fun i => (C i).inputQubits) (oC : Poly Γ fun i => (C i).outputQubits)
    (wC : Poly Γ fun i => (C i).otherQubits) (aD : Poly Γ fun i => (D i).inputQubits)
    (oD : Poly Γ fun i => (D i).outputQubits) (wD : Poly Γ fun i => (D i).otherQubits) :
    Lng Γ V N (fun _ => ⊤) fun i => (S i).circuitTwo (C i) (D i) := by
  have fit {C : Γ.ι → Common.QuantumCircuit G} (h : Lng Γ V N (fun _ => ⊤) C) :
      Fit Γ (fun i => N i) fun i => (C i).otherQubits :=
    h.fit_qcirc.of_le fun i => by rw [Common.QuantumCircuit.size]; omega
  let T i := (C i).left (D i)
  have first : LongUnit Γ V N T :=
    ⟨(((hC.qcirc_gates lg).unit_gates aC oC).on
      (Poly.var.sum_map Poly.var.fin_castLE (Poly.var.sum_map Poly.var.fin_castLE
      Poly.var.fin_castAdd)) .var).congr fun _ => (HCirc.unroll_on ..).symm, wC.nat_add wD, .const 0,
      (fit hC).add (fit hD)⟩
  have second : Beads Γ V N (fun _ => ⊤) fun i => ((C i).right (D i)).unroll :=
    (((hD.qcirc_gates lg).unit_gates aD oD).on
      (Poly.var.sum_map Poly.var.fin_castLE (Poly.var.sum_map Poly.var.fin_castLE
      (.fin_natAdd wC.weaken⁺ .var))) .var).congr fun _ => (HCirc.unroll_on ..).symm
  have a := hE.hunit_a.toPoly
  have o := hE.hunit_o.toPoly
  have w := (HUnit.polyU_w hE).toPoly
  have r := (HUnit.polyU_r hE).toPoly
  have n := first.w.nat_add first.r
  have le := (Fit.of_bd (hE.hunit_a.bd.add hE.hunit_o.bd)).add ((Fit.of_bd (HUnit.polyU_w hE).bd).add
    ((first.le.add first.le.succ).mul (HUnit.polyU_r hE).bd))
  have gates := (hE.hunit_gates mass).hcirc_unroll (((PBd.const 3).mul cost).of_le fun _ =>
    HCirc.length_unroll_le.trans ((Nat.le_add_left ..).trans HUnit.cost_expand_le))
  refine Lng.qcirc_mk a o (w.nat_add (r.nat_mul (n.nat_add n.nat_succ))) le
    ((Lng.flatMap_short gates ?_).congr fun i => (steps_circuitTwo (S i) (C i) (D i)).symm)
  have chosen : LongUnit (Γ.ext _ fun i g => g ∈ (S i).expand.gates.unroll) (fun p => V p.1) (fun p => N p.1) fun p =>
      (T p.1).twin (bif p.2.1.second then (C p.1).right (D p.1) else (T p.1).gates) :=
    ⟨(second.weaken.cond (HGate.second.poly Poly.var) first.gates.weaken).congr fun p => by cases p.2.1.second <;> rfl,
      first.w.weaken, first.r.weaken, first.le.weaken⟩
  exact chosen.piece Poly.var.hgate_first
    ((first.poly_placing a o w).feed (f := fun i => (T i).placing G (S i).expand) Ctx.Le.refl.ext⁺ .var fun _ =>
      trivial)

/-- The unit is short, the circuits are long. -/
theorem Lng.hunit_circuitTwo (hS : Poly Γ S) (cost : PBd Γ fun i => (S i).cost) (hC : Lng Γ V N (fun _ => ⊤) C)
    (hD : Lng Γ V N (fun _ => ⊤) D) (lg : PBd Γ fun i => (N i).log2) :
    Lng Γ V N (fun _ => ⊤) fun i => (S i).circuitTwo (C i) (D i) :=
  hC.once₂ hD fun hC hD => .held hS.hunit_expand fun hE => hC.weaken.qcirc_dims lg.weaken fun _ aC oC wC =>
    hD.weaken.weaken.qcirc_dims lg.weaken.weaken fun _ => hunit_circuitTwo_of_dims hE.weaken.weaken
      hS.hunit_expand_mass.weaken⁺ cost.weaken⁺ hC.weaken.weaken.weaken hD.weaken.weaken.weaken lg.weaken⁺
      aC.weaken oC.weaken wC.weaken

end QL

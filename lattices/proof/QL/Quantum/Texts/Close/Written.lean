/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Units.Stepwise
public import QL.Quantum.Texts.Gates.Kit
public import QL.Quantum.Listing.Written.Fresh
public import QL.Quantum.Uniform.Template.Stg
public import QLStatement.Base.Tie.Given.Written
import QL.Quantum.Listing.Units.Templates
import QL.Quantum.Listing.Read.Requests
import QL.Quantum.Listing.Read.Kinds
public import QL.Quantum.Texts.Calls.Does

/-! # A unit is written down as a template and read back -/

public section

namespace QL

open Common Alg
open scoped NNReal

variable {a o a' o' : ℕ}

section
variable (G : Type) [Gates G] [Spelling G]

/-- A gate is written in the trusted format and read back. -/
private def HGate.respelt {w r : ℕ} (g : HGate (Fin w) (Fin r)) : List (HGate (Fin w) (Fin r)) :=
  (g.steps (G := G)).flatMap Template.Step.hgates

/-- All gates of a unit are written in the trusted format and read back. -/
private abbrev HUnit.respelt (U : HUnit a' o') : HUnit a' o' :=
  ⟨U.w, U.r, HCirc.on (U.job.gates.map fun b => (b.1, b.2.flatMap (·.respelt G))) (Hole.wires a' o' U.w).symm id⟩

variable {G} {U : HUnit a' o'} {w r : ℕ} {g : HGate (Fin w) (Fin r)}

private theorem HGate.respelt_cases (g : HGate (Fin w) (Fin r)) :
    g.respelt G = [g] ∨ (g.regs = [] ∧ g.respelt G = (g.placed G).flatMap Placed.hgates) ∨ g.second := by
  cases g with
  | gate => exact .inr (.inl ⟨rfl, List.flatMap_map ..⟩)
  | call _ _ _ _ k => cases k; exacts [.inl rfl, .inr (.inr rfl)]
  | _ => exact .inl rfl

private theorem HUnit.unroll_respelt : (U.respelt G).job.gates.unroll = U.job.gates.unroll.flatMap (·.respelt G) := by
  have numbered : (U.respelt G).job.gates = U.job.gates.map fun b => (b.1, b.2.flatMap (·.respelt G)) :=
    (HCirc.on_on ..).trans ((congrArg (HCirc.on _ · _) (funext (Equiv.apply_symm_apply _))).trans (HCirc.on_id _))
  exact (congrArg _ numbered).trans (HCirc.flatMap_blocks ..)

private theorem HUnit.hgates_template :
    (U.template G).steps.flatMap Template.Step.hgates = (U.expand.respelt G).job.gates.unroll :=
  ((congrArg _ HJob.steps_written).trans List.flatMap_assoc).trans unroll_respelt.symm

private theorem HGate.cost_respelt : ((g.respelt G).map HGate.cost).sum ≤ 2 * g.cost ∨ ¬g.Elem := by
  have placed : (((g.placed G).flatMap (Placed.hgates (ρ := Fin r))).map HGate.cost).sum ≤ 2 := by
    by_cases none : g.placed G = []
    · simp [none]
    · obtain ⟨p, one⟩ := HGate.exists_placed_eq none
      simpa [one] using p.cost_hgates
  rcases g with (_ | _ | _ | _ | _) | _ | _ | _
  case gate.xor => exact .inr id
  case call | zero | swap => exact .inl (by simp [respelt, steps, Template.Step.hgates, cost, two_mul])
  all_goals exact .inl ((congrArg (fun l => (List.map HGate.cost l).sum) (List.flatMap_map ..)).trans_le placed)

private theorem HUnit.cost_respelt (elem : U.gates.All HGate.Elem) : (U.respelt G).cost ≤ 2 * U.cost := by
  have sums {w r} (l : List (HGate (Fin w) (Fin r))) (elem : ∀ g ∈ l, g.Elem) :
      ((l.flatMap (·.respelt G)).map HGate.cost).sum ≤ 2 * (l.map HGate.cost).sum := by
    induction l with
    | nil => simp
    | cons g l ih =>
      have first := (HGate.cost_respelt (G := G) (g := g)).resolve_right (not_not.2 (elem g (.head _)))
      have rest := ih fun g hg => elem g (.tail _ hg)
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      omega
  have gates : (U.respelt G).gates.cost ≤ 2 * U.gates.cost :=
    calc _ = (U.respelt G).job.gates.cost := (HCirc.cost_on ..).symm
      _ ≤ 2 * U.job.gates.cost := (congrArg (fun l => (List.map HGate.cost l).sum) unroll_respelt).trans_le
        (sums _ (HCirc.elem_on elem _ _).unroll)
      _ = _ := congrArg _ (HCirc.cost_on ..)
  change a' + o' + U.w + U.r + (U.respelt G).gates.cost ≤ 2 * (a' + o' + U.w + U.r + U.gates.cost)
  omega

private theorem HUnit.calls_respelt : (U.respelt G).calls = U.calls := by
  have one {w r} (g : HGate (Fin w) (Fin r)) : (g.respelt G).filterMap HGate.flag = [g].filterMap HGate.flag := by
    obtain same | ⟨free, same⟩ | alt := g.respelt_cases (G := G)
    · rw [same]
    · rw [same, List.filterMap_cons_none (HGate.flag_of_regs free)]
      refine List.filterMap_eq_nil_iff.2 (List.forall_mem_flatMap.2 fun p _ _ hg => ?_)
      exact HGate.flag_of_regs (p.mem_hgates hg).2.1
    · cases g <;> first | rfl | cases alt
  have flags {w r} (l : List (HGate (Fin w) (Fin r))) :
      (l.flatMap (·.respelt G)).filterMap HGate.flag = l.filterMap HGate.flag := by
    rw [List.filterMap_flatMap, funext one, ← List.filterMap_flatMap, List.flatMap_singleton']
  exact calls_job.symm.trans
    ((congrArg List.length ((congrArg _ (unroll_respelt (U := U))).trans (flags _))).trans (calls_job (T := U)))

variable [mode : HMode] [Phase] [Hosts G] (single : ¬mode.two)
include single

omit [Hosts G] in
private theorem HGate.WF.respelt_cases (wf : g.WF a o) :
    g.respelt G = [g] ∨ g.regs = [] ∧ g.respelt G = (g.placed G).flatMap Placed.hgates :=
  (g.respelt_cases (G := G)).imp_right (·.resolve_right fun alt => by
    cases g <;> first | exact single (wf.1 alt).2 | cases alt)

private theorem HUnit.WF.respelt (wf : U.WF a o) : (U.respelt G).WF a o := by
  have each {Q : HGate _ _ → Prop} (own : U.job.gates.All Q)
      (placed : ∀ g, Q g → ∀ p ∈ g.placed G, ∀ k ∈ p.hgates, Q k) :
      HCirc.All (U.job.gates.map fun b => (b.1, b.2.flatMap (·.respelt G))) Q := by
    refine List.forall_mem_map.2 fun b hb => List.forall_mem_flatMap.2 fun g hg => ?_
    obtain same | ⟨-, same⟩ := (wf.job b hb g hg).respelt_cases (G := G) single <;> rw [same]
    exacts [List.forall_mem_singleton.2 (own b hb g hg), List.forall_mem_flatMap.2 (placed g (own b hb g hg))]
  have inputs : U.job.gates.Reads (·.1 < a') := wf.reads.on id fun
    | .inl _, _ => rfl
    | .inr (.inl _), lt => ((Nat.le_add_right ..).not_gt lt).elim
    | .inr (.inr _), lt => (((Nat.le_add_right ..).trans (Nat.le_add_right ..)).not_gt lt).elim
  constructor
  · exact HCirc.WF.on (each wf.job fun _ _ _ _ _ => Hosts.wf) (Equiv.injective _) Function.injective_id
  · refine HCirc.Reads.on (S := fun i : Fin _ => i.1 < a')
      (each inputs fun g kept p hp k hk i hi => kept i (HGate.target_placed hp i ((p.mem_hgates hk).2.2 i hi))) id
      fun i left => ?_
    by_contra off
    simp only [Hole.wires, Equiv.coe_fn_symm_mk, dite_eq_right off] at left
    split at left <;> cases left

end

/-- What the judgments need to know of the gates over which circuits are written down. -/
class Alphabet.Built [mode : HMode] [Phase] [Among] [Alphabet] : Prop where
  single : ¬mode.two
  spelt : ∃ (_ : Gates.Lawful Alphabet.G) (_ : Spelling Alphabet.G) (E : HEnv), Spelling.Sound Alphabet.G E ∧
    Spelling.Polys Alphabet.G ∧ Hosts Alphabet.G ∧ Among.ok E ∧ ∀ {a o} (β : HBox a o), Among.ok β.env →
      β.Knows Alphabet.G ∧ ∀ {w r a' o'} (g : HGate (Fin w) (Fin r)), g.WF a' o' → g.Elem → g.regs = [] →
        (HCirc.of ((g.placed Alphabet.G).flatMap Placed.hgates)).act β = g.act β

/-- The gates of the machine, among templates without foreign gates. -/
theorem Alphabet.built_machine [mode : HMode] [Among] (single : ¬mode.two) (native : ∀ f, ¬mode.ext f)
    (env : Among.ok .trivial) : @Built mode .all _ (.of Crypto.Gate) := by
  refine @Built.mk mode .all _ (.of Crypto.Gate) single ⟨inferInstanceAs (Gates.Lawful Crypto.Gate),
    inferInstanceAs (Spelling Crypto.Gate), .trivial, inferInstanceAs (Spelling.Sound Crypto.Gate _),
    inferInstanceAs (Spelling.Polys Crypto.Gate), inferInstanceAs (Hosts Crypto.Gate), env,
    fun β _ => ⟨fun g ψ y h => by simpa [circuitOperator] using applies_native β [g] ψ y h, fun g wf elem free => ?_⟩⟩
  rcases g with (_ | _ | _) | _
  case gate.ext => exact (native _ wf.1).elim
  case call | zero | swap => cases free
  all_goals exact congrArg (fun l => (HCirc.of l).act β) (HGate.hgates_placed wf elem rfl)

instance : @Alphabet.Built .all .all .any (.of Crypto.Gate) := Alphabet.built_machine id (fun _ => id) trivial

/-- The gates of `G`, which are foreign gates of the templates. -/
theorem Alphabet.built_over (G : Type) [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Letters G]
    [Gates.Equipped G] (mode : HMode) (single : ¬mode.two) :
    @Built (mode.gates G) .none (.only (Letters.env G)) (.of G) :=
  letI := mode.gates G
  letI := Phase.none
  @Built.mk _ _ (.only _) (.of G) single ⟨inferInstance, inferInstance, _, inferInstance, inferInstance, inferInstance,
    rfl, fun β env =>
      ⟨fun g ψ y h => g.act_hgates β ψ y h env, fun _ wf elem free => HGate.act_placed wf elem free env⟩⟩

variable [mode : HMode] [Phase] [Among] [Alphabet] [built : Alphabet.Built] {Γ : Ctx} {a o a' o' N c c' : Γ.ι → ℕ}
  {B : Γ.ι → Construction} {Post : ∀ i, HBox (a i) (o i) → HBox (a' i) (o' i) → Prop} {U : ∀ i, HUnit (a' i) (o' i)}

/-- The units are written down in records `v`; units `U'`, at most six times as large, are read off the records. -/
theorem exists_writtenUnits (poly : Poly Γ U) (formed : ∀ i, (U i).WF (a i) (o i))
    (builds : ∀ i, Builds (a i) (o i) (B i) (U i)) (ok : Template Alphabet.G → Prop := ⊤)
    (shape : ∀ [Spelling Alphabet.G] i, ok ((U i).template Alphabet.G) := by exact fun _ => trivial) :
    ∃ (v : Γ.ι → BinaryTree) (U' : ∀ i, HUnit (a' i) (o' i)) (wf : ∀ i, (U' i).WF (a i) (o i)), Poly Γ v ∧
      (Poly (Γ.ext (fun _ => BinaryTree) fun i x => x = v i) fun p => U' p.1) ∧ ∀ i, (U' i).cost ≤ 6 * (U i).cost ∧
        (U' i).calls = (U i).calls ∧ Builds (a i) (o i) ((B i).writtenIn (v i) ok) (U' i) ∧
        ∀ β, Among.ok β.env → ∃ e, ((U i).box (formed i) β).Emb ((U' i).box (wf i) β) e := by
  obtain ⟨_, _, E, _, _, _, env, knows⟩ := built.spelt
  let v i := enc (UnaryNumber.mk (a' i), UnaryNumber.mk (o' i), (U i).template Alphabet.G)
  let Δ := Γ.ext (fun _ => BinaryTree) fun i x => x = v i
  have written : Poly Δ fun p => (UnaryNumber.mk (a' p.1), UnaryNumber.mk (o' p.1), (U p.1).template Alphabet.G) :=
    Poly.var.of_enc (·.2.2)
  have ins : PolyU Δ (a' ·.1) := written.fst
  have outs : PolyU Δ (o' ·.1) := written.snd.fst
  have template : Poly Δ fun p => (U p.1).template Alphabet.G := written.snd.snd
  have numbered : Poly Δ fun p => (U p.1).expand.job.gates.map fun b => (b.1, b.2.flatMap (·.respelt Alphabet.G)) := by
    refine ((poly_blocks template).list_map (f := fun _ b => (b.1, b.2.flatMap Template.Step.hgates))
      (Poly.var.fst.mk (Poly.var.snd.list_flatMap (P03.poly_hgates .var)))).congr fun p => ?_
    exact (List.map_map ..).trans (List.map_congr_left fun b _ => congrArg (b.1, ·) List.flatMap_assoc)
  have gates : Poly Δ fun p => ((U p.1).expand.respelt Alphabet.G).gates :=
    numbered.hcirc_on (.hole_wires_symm ins.toPoly.weaken outs.toPoly.weaken .var) .var
  have width : PolyU Δ fun p => (U p.1).expand.w :=
    ((polyU_template_w template).un_sub (ins.un_add outs)).congr fun _ =>
      congrArg UnaryNumber.mk (Nat.add_sub_cancel_left ..)
  have wf i := (formed i).expand.respelt (G := Alphabet.G) built.single
  refine ⟨v, fun i => (U i).expand.respelt Alphabet.G, wf,
    have unit := poly
    (unit.hunit_a.mk (unit.hunit_o.mk unit.hunit_template)).enc,
    .hunit_mk ins outs width (polyU_template_r template) gates, fun i =>
    ⟨(HUnit.cost_respelt HUnit.elem_expand).trans ((Nat.mul_le_mul_left 2 HUnit.cost_expand_le).trans (by omega)),
      HUnit.calls_respelt.trans HUnit.calls_expand, fun 𝓑 ready => ⟨_, _,
        HUnit.carries_socket ready.good (knows _ ready.good.env).1 (wf i) HUnit.hgates_template, _, _,
        ((U i).template Alphabet.G).blocks, rfl, shape i, (formed i).template, (formed i).reads_template, rfl,
        ?_⟩,
      fun β ok => ?_⟩⟩
  · intro C hC ins outs
    replace formed := formed i
    have made := builds i
    generalize a i = a₀, o i = o₀ at *
    subst ins outs
    obtain ⟨𝓓, _, carries, made⟩ :=
      made _ (Plug.ready_single (β := C.box hC C.blank E) (QuantumCircuit.plain_box hC E) env)
    exact ⟨𝓓, Plug.socket_single hC C.blank E ▸ made, carries.template formed⟩
  · have job : ((U i).expand.respelt Alphabet.G).job.gates.act β = (U i).expand.job.gates.act β := by
      refine HCirc.act_eq_of_unroll HUnit.unroll_respelt fun g hg => ?_
      have gate := HCirc.All.unroll (formed i).expand.job g hg
      obtain same | ⟨free, same⟩ := gate.respelt_cases (G := Alphabet.G) built.single
      all_goals refine (congrArg (fun l => (HCirc.of l).act β) same).trans ?_
      exacts [rfl, (knows β ok).2 g gate ((HCirc.elem_on HUnit.elem_expand _ _).unroll g hg) free]
    have acts : ((U i).expand.respelt Alphabet.G).gates.act β = (U i).expand.gates.act β := by
      simpa only [HUnit.job, HCirc.on_on, Equiv.symm_apply_apply, id_eq, HCirc.on_id] using!
        HCirc.act_on_congr (Hole.wires ..).symm.injective Function.injective_id job
    have same : ((U i).expand.respelt Alphabet.G).box (wf i) β = (U i).expand.box (formed i).expand β := by
      have mat : ((U i).expand.respelt Alphabet.G).mat β = (U i).expand.mat β := by
        funext x
        rw [HUnit.mat, acts]
        rfl
      simp only [HUnit.box, mat]
    exact same ▸ HUnit.emb_expand (formed i) β

/-- The units are written down in records `v`, and units `U'` are read off the records. -/
theorem HUnits.exists_written (h : HUnits Γ a o c (fun i _ => B i) Post U)
    (stable : ∀ i β β' β'' e, Post i β β' → β'.Emb β'' e → Post i β β'') (ok : Template Alphabet.G → Prop := ⊤)
    (shape : ∀ [Spelling Alphabet.G] i, ok ((U i).template Alphabet.G) := by exact fun _ => trivial) :
    ∃ (v : Γ.ι → BinaryTree) (U' : ∀ i, HUnit (a' i) (o' i)), Poly Γ v ∧
      HUnits (Γ.ext (fun _ => BinaryTree) fun i x => x = v i) (a ·.1) (o ·.1) (c ·.1)
        (fun p _ => (B p.1).writtenIn (v p.1) ok) (fun p => Post p.1) fun p => U' p.1 := by
  obtain ⟨v, U', wf, record, read, spec⟩ := exists_writtenUnits h.poly h.wf h.builds ok shape
  choose cost calls builds embeds using spec
  refine ⟨v, U', record, read, ((PBd.const 6).mul h.cost.weaken).of_le fun p => cost p.1, fun p => wf p.1,
    fun p => (calls p.1).trans_le (h.calls p.1), fun p => builds p.1, fun p β ok => ?_⟩
  obtain ⟨e, emb⟩ := embeds p.1 β ok
  exact stable _ β _ _ e (h.post _ β ok) emb

omit built in
/-- The records `v` are made, and the algorithm is applied to the units `U` that are read off them; it may read the
numbers of their input and output qubits. -/
theorem HDoes.afterWritten {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {P : ∀ i, Printed (γ i)}
    {G : ∀ i, HBox (a' i) (o' i) → PMF (γ i) → Prop} {s : ℝ≥0} {R} (line : List ℕ)
    (h : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι}, Δ.Le Γ φ → PolyU Δ (fun j => a' (φ j)) → PolyU Δ (fun j => o' (φ j)) →
      HDoes Δ (fun j => a' (φ j)) (fun j => o' (φ j)) (fun j => N (φ j)) (fun j => c (φ j)) (fun j _ => P (φ j))
        (fun j => G (φ j)) s fun j => R (φ j))
    {v : Γ.ι → BinaryTree} (record : Poly Γ v) {ok}
    (units : HUnits (Γ.ext (fun _ => BinaryTree) fun i x => x = v i) (a ·.1) (o ·.1) (c' ·.1)
      (fun p _ => (B p.1).writtenIn (v p.1) ok) (fun p => Post p.1) fun p => U p.1)
    (wires : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι} {t : ∀ j, Alg holeSig (γ (φ j))},
      HFast Δ (fun j => a' (φ j)) (fun j => o' (φ j)) (fun j => N (φ j)) (fun j => c (φ j)) t →
      Δ.Bdd fun j k => ∀ J, (t j).Asked holeAns J → J.w + J.r ≤ k := by
        first | exact HFast.wires_le_cost | exact HFast.wires_le) :
    HDoes Γ a o N (fun i => c i * c' i) (fun i _ => (P i).afterWriting line (B i) ok)
      (fun i β => G i ((U i).box (units.wf ⟨i, _, rfl⟩) β)) s R := by
  refine .recorded line record (P := fun i _ => (P i).after ((B i).writtenIn (v i) ok)) (.share units.poly ?_)
    fun i _ _ follows => ?_
  · let Δ := (Γ.ext (fun _ => BinaryTree) fun i x => x = v i).ext _ fun p T => T = U p.1
    have unit : Poly Δ fun p => U p.1.1 := Poly.var.congr (·.2.2)
    exact (h Ctx.Le.refl.ext.ext unit.hunit_a unit.hunit_o).fill
      { units.le (Δ := Δ) Ctx.Le.refl.ext with poly := unit } (wires := wires)
  · obtain ⟨s, V, printed, serves⟩ := follows.within (f := fun t => (Alg.step line (v i)).bind fun _ => t)
      fun serves => .bind (.step ..) fun _ _ => serves
    exact ⟨s, V, ⟨v i, printed⟩, serves⟩

/-- The units `U` are written down once, and the algorithm is applied to what was written. -/
theorem HDoes.afterWriting {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {P : ∀ i, Printed (γ i)}
    {G : ∀ i, HBox (a' i) (o' i) → PMF (γ i) → Prop} {s : ℝ≥0} {R} (line : List ℕ)
    (h : HDoes Γ a' o' N c (fun i _ => P i) G s R) (hU : HUnits Γ a o c' (fun i _ => B i) Post U)
    (stable : ∀ i β β' β'' e, Post i β β' → β'.Emb β'' e → Post i β β'') (ok : Template Alphabet.G → Prop := ⊤)
    (shape : ∀ [Spelling Alphabet.G] i, ok ((U i).template Alphabet.G) := by exact fun _ => trivial)
    (wires : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι} {t : ∀ j, Alg holeSig (γ (φ j))},
      HFast Δ (fun j => a' (φ j)) (fun j => o' (φ j)) (fun j => N (φ j)) (fun j => c (φ j)) t →
      Δ.Bdd fun j k => ∀ J, (t j).Asked holeAns J → J.w + J.r ≤ k := by
        first | exact HFast.wires_le_cost | exact HFast.wires_le) :
    HDoes Γ a o N (fun i => c i * c' i) (fun i _ => (P i).afterWriting line (B i) ok)
      (fun i β μ => ∃ β', (β.Plain → β'.Plain) ∧ Post i β β' ∧ G i β' μ) s R :=
  have ⟨_, _, record, units⟩ := hU.exists_written stable ok shape
  (afterWritten line (fun le _ _ => h.le le) record units wires).imp' fun i β _ env _ good =>
    ⟨_, HUnit.plain_box _, units.post ⟨i, _, rfl⟩ β env, good⟩

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Trusted.Given
import Batteries.Data.BitVec.Lemmas
import QL.Poly.Tactic.Reuse.Keep
import QL.Quantum.Ops.Calls.FillPoly
import QL.Comb.List.Blocks

/-! # Jobs and units as trusted templates and as trusted circuits -/

public section

namespace QL

open Crypto Alg Common QL.BinaryTree

variable {a o a' o' : ℕ} {G : Type} [Gates G] [Spelling G]

/-- An elementary gate in the trusted format. -/
@[expose] def HGate.steps {w r : ℕ} : HGate (Fin w) (Fin r) → List (Template.Step w r G)
  | .call b ins outs k _ => [.call b ins outs k]
  | .zero k t => [.zero k t]
  | .swap c k k' => [.swap c k k']
  | g => (g.placed G).map .gate

/-- A trusted step as gates. -/
@[expose] def Common.Template.Step.hgates {w r : ℕ} : Template.Step w r G → List (HGate (Fin w) (Fin r))
  | .gate g => g.hgates
  | .call b ins outs k => [.call b ins outs k]
  | .zero k t => [.zero k t]
  | .swap c k k' => [.swap c k k']

/-- A trusted template as a job. -/
@[expose, reducible] def Common.Template.job (T : Template G) : HJob :=
  ⟨T.qubits, T.registerCount, .of (T.steps.flatMap Template.Step.hgates)⟩

section
variable {T : Template G}

theorem Common.Template.WellFormed.job_in {mode : HMode} [Phase] [Hosts G] (h : T.WellFormed a o) {m : HMode}
    (le : mode.Le m) (allow : m.allow ∨ T.Plain) : T.job.WF (mode := m) a o := by
  refine HCirc.all_of.2 fun g hg => ?_
  obtain ⟨s, hs, hg⟩ := List.mem_flatMap.1 hg
  have := h s hs
  cases s with
  | gate p =>
    exact HCirc.all_of.1 (HCirc.WF.mono (C := .of p.hgates) (HCirc.all_of.2 fun _ => Hosts.wf (mode := mode)) le) g hg
  | call =>
    obtain rfl := List.mem_singleton.1 hg
    obtain ⟨hi, ho, distinct⟩ := this
    exact ⟨nofun, hi, ho, List.nodup_append'.1 distinct⟩
  | zero => obtain rfl := List.mem_singleton.1 hg; exact allow.resolve_right fun plain => plain _ hs
  | swap => obtain rfl := List.mem_singleton.1 hg; exact ⟨allow.resolve_right fun plain => plain _ hs, this⟩

theorem Common.Template.WellFormed.job [mode : HMode] [Phase] [Hosts G] (h : T.WellFormed a o)
    (allow : mode.allow := by trivial) :
    T.job.WF a o := h.job_in .refl (.inl allow)

theorem Common.Template.WellFormed.job_plain {mode : HMode} [Phase] [Hosts G] (h : T.WellFormed a o) (hp : T.Plain) :
    T.job.WF a o :=
  h.job_in .refl (.inr hp)

end

private theorem ofFn_read {ι : Type} {l : List ι} (h : l.length = a) (y : ι → Bool) :
    List.ofFn (Gate.read a l y) = l.map y :=
  List.ext_getElem (by simp [h]) fun k _ hk => by simp [Gate.read, List.length_map _ ▸ hk]

section
variable {G' : Type} [Gates G'] [Gates.Matrices G'] [Gates.Lawful G'] [Gates.Matrices G] {E : HEnv} [Spelling.Sound G E]
  [HMode] [Phase]

open Matrix in
private theorem act_step {w r : ℕ} {C : QuantumCircuit G'} (hC : C.WellFormed) (φ : C.Advice) {s : Template.Step w r G}
    (h : ∀ g ∈ s.hgates, g.WF C.inputQubits C.outputQubits) (ψ : HAmp (Fin w) (Fin r) (C.box hC φ E).W)
    (p : BitVec w × (Fin r → BitVec C.otherQubits)) :
    (HCirc.of s.hgates).act (C.box hC φ E) ψ ((p.1[·]), p.2) =
      (s.matrix C *ᵥ fun q => ψ ((q.1[·]), q.2)) p := by
  obtain ⟨y, v⟩ := p
  cases s with
  | gate g =>
    refine (g.act_hgates (C.box hC φ E) ψ y v).trans ?_
    simp [Template.Step.matrix, mulVec, dotProduct, Fintype.sum_prod_type]
  | zero k t =>
    let f (q : BitVec w × (Fin r → BitVec C.otherQubits)) := (if q.2 k = 0 then q.1 ^^^ .twoPow w t else q.1, q.2)
    have inv : f.LeftInverse f := fun q => by simp only [f]; split <;> simp [BitVec.xor_assoc]
    refine Eq.trans ?_ (congrFun (funMatrix_mulVec inv inv _) _).symm
    refine congrArg (fun z => ψ (z, v)) (funext fun i => ?_)
    change Function.update (fun i : Fin w => y[i]) t (y[t] ^^ decide (v k = 0)) i = _
    by_cases e : v k = 0#C.otherQubits <;> by_cases e' : i = t <;> simp [f, e, e', Fin.val_inj]
  | swap c k k' =>
    let f (q : BitVec w × (Fin r → BitVec C.otherQubits)) := (q.1, if q.1[c] then q.2 ∘ Equiv.swap k k' else q.2)
    have inv : f.LeftInverse f := fun q => by simp only [f]; split <;> simp [Function.comp_def]
    refine Eq.trans ?_ (congrFun (funMatrix_mulVec inv inv _) _).symm
    exact congrArg (fun z => ψ (_, z)) (Bool.cond_eq_ite ..)
  | call b ins outs k =>
    obtain ⟨-, inputs, outputs, -, distinct, apart⟩ := h _ (List.mem_singleton_self _)
    refine (HGate.act_call ..).trans ?_
    refine (congrFun (((Gate.part outputs distinct).prod (.coord k)).lift_mulVec _ ψ) (_, v)).symm.trans
      (Fintype.sum_equiv ((bitsEquiv w).prodCongr (.refl _)) _ _ fun q => congrArg (· * _) ?_).symm
    refine (if_ctx_congr (Prod.ext_iff.trans (and_congr (Gate.eq_put_read outputs) ?_)) (fun same => ?_)
      fun _ => rfl).symm
    · exact Function.eq_update_iff.trans (and_iff_right rfl)
    · rw [← List.map_congr_left fun i hi => same.1 i (List.disjoint_left.1 apart hi), ← ofFn_read inputs,
        ← ofFn_read outputs, ← ofFn_read outputs]
      cases b <;> rfl

open Matrix in
/-- A list of trusted steps acts as its gates do. -/
theorem Common.Template.act_steps {w r : ℕ} {C : QuantumCircuit G'} (hC : C.WellFormed) (φ : C.Advice)
    {l : List (Template.Step w r G)} (h : ∀ g ∈ l.flatMap Template.Step.hgates, g.WF C.inputQubits C.outputQubits)
    (ψ : HAmp (Fin w) (Fin r) (C.box hC φ E).W) :
    (fun p : BitVec w × (Fin r → BitVec C.otherQubits) =>
      (HCirc.of (l.flatMap Template.Step.hgates)).act (C.box hC φ E) ψ ((p.1[·]), p.2)) =
      l.foldl (fun ψ s => s.matrix C *ᵥ ψ) fun q => ψ ((q.1[·]), q.2) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons s l ih =>
    rw [List.flatMap_cons, List.forall_mem_append] at h
    rw [List.flatMap_cons, HCirc.act_of_append, ih h.2, funext (act_step hC φ h.1 ψ), List.foldl_cons]

open Matrix in
/-- The wires start in the basis state `u` and the registers in the state `χ`. -/
theorem Common.Template.act_job {T : Template G} {C : QuantumCircuit G'} (hC : C.WellFormed) (φ : C.Advice)
    (wf : T.job.WF C.inputQubits C.outputQubits) (u : BitVec T.qubits)
    (χ : (Fin T.registerCount → BitVec C.otherQubits) → ℂ)
    (p : BitVec T.qubits × (Fin T.registerCount → BitVec C.otherQubits)) :
    T.job.gates.act (C.box hC φ E) (tensorOfTwo (Ket.ket (u[·])) χ) ((p.1[·]), p.2) =
      T.steps.foldl (fun ψ s => s.matrix C *ᵥ ψ) (fun q => if q.1 = u then χ q.2 else 0) p := by
  refine congrFun ((act_steps hC φ (HCirc.all_of.1 wf) _).trans (congrArg (List.foldl _ · _) (funext fun q => ?_))) p
  refine (tensorOfTwo_apply ..).trans ?_
  simp only [Pi.single_apply, boole_mul]
  exact if_congr (bitsEquiv _).injective.eq_iff rfl rfl

variable [Hosts G]

open Matrix Classical in
/-- The probability of an event after a run of a trusted template on the bits `u`. -/
private theorem Common.Template.pr_law {T : Template G} {C : QuantumCircuit G'} (hC : C.WellFormed) (φ : C.Advice)
    (h : T.WellFormed C.inputQubits C.outputQubits) (u : BitVec T.qubits) (A : Set (Fin T.qubits → Bool)) :
    (T.job.gates.law (C.box hC φ E) (u[·])).prob A = ∑ p, if (p.1[·]) ∈ A then
      ‖T.steps.foldl (fun ψ s => s.matrix C *ᵥ ψ) (fun p => if p.1 = u then ∏ k, φ.1 (p.2 k) else 0) p‖ ^ 2 else 0 := by
  have wf := h.job_in (m := ⟨True, HMode.ext, HMode.two⟩) ⟨fun _ => trivial, fun _ => id, fun _ => id⟩ (.inl trivial)
  let _ : HMode := ⟨True, HMode.ext, HMode.two⟩
  rw [HCirc.law, PMF.pr_map, Ket.pr_born (HCirc.WF.nsq_start wf ..), Ket.weight, Finset.sum_filter]
  refine (((bitsEquiv _).prodCongr (.refl _)).sum_comp _).symm.trans
    (Finset.sum_congr rfl fun p _ => if_congr .rfl ?_ rfl)
  exact congrArg (‖·‖ ^ 2) (act_job hC φ wf u (tensorOfFamily fun _ => φ.1) p)

theorem Common.Template.law_jobFrom {T : Template G} {C : QuantumCircuit G'} (hC : C.WellFormed) (φ : C.Advice)
    (h : T.WellFormed C.inputQubits C.outputQubits) (y : BitVec T.qubits) :
    T.job.law (C.box hC φ E) (List.ofFn fun i : Fin T.qubits => y[i]) = .ofReal (T.probFrom C φ y) := by
  have same (z : BitVec T.qubits) : (fun i : Fin T.qubits => z[i.1]) = (fun i : Fin T.qubits => y[i.1]) ↔ z = y :=
    (bitsEquiv _).injective.eq_iff
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  refine congrArg _ ((PMF.pr_singleton ..).symm.trans ?_)
  rw [HJob.law_eq, PMF.pr_map, show (fun _ => false) = fun i : Fin T.qubits => (0 : BitVec T.qubits)[i] by simp]
  refine (pr_law hC φ h 0 _).trans ?_
  simp [same, Fintype.sum_prod_type_right, probFrom, finalFrom]

theorem Common.Template.law_job {T : Template G} {C : QuantumCircuit G'} (hC : C.WellFormed)
    (h : T.WellFormed C.inputQubits C.outputQubits) (y : BitVec T.qubits) :
    T.job.law (C.box hC C.blank E) (List.ofFn fun i : Fin T.qubits => y[i]) = .ofReal (T.prob C y) :=
  T.probFrom_blank (C := C) ▸ law_jobFrom hC C.blank h y

end

/-! ## Jobs with elementary gates -/

/-- Over the gates of the machine nothing is lost when a gate is written. -/
theorem HGate.hgates_steps [Phase] {w r : ℕ} {g : HGate (Fin w) (Fin r)} (wf : g.WF (mode := .plain) a o)
    (elem : g.Elem) : (g.steps (G := Crypto.Gate)).flatMap Template.Step.hgates = [g] := by
  let _ := HMode.plain
  rcases g with (_ | _ | _ | _ | _) | _
  case gate.ext => exact wf.1.elim
  case call k => cases k; exacts [rfl, (wf.1 rfl).1.elim]
  case zero | swap => rfl
  all_goals exact (List.flatMap_map ..).trans (HGate.hgates_placed wf elem rfl)

/-- The job in the trusted format, if its gates are elementary. -/
@[expose, reducible] def HJob.written (J : HJob) (G : Type := Crypto.Gate) [Gates G] [Spelling G] : Template G :=
  ⟨J.w, J.r, J.gates.map fun b => (b.1, b.2.flatMap HGate.steps)⟩

namespace HJob

variable {J : HJob}

theorem steps_written : (J.written G).steps = J.gates.unroll.flatMap HGate.steps := HCirc.flatMap_blocks ..

/-- A property of the steps is checked gate by gate. -/
private theorem forall_steps {P} {Q : Template.Step J.w J.r G → Prop} (h : J.gates.All P)
    (H : ∀ g, P g → ∀ s ∈ g.steps, Q s) : ∀ s ∈ (J.written G).steps, Q s := by
  rw [steps_written, List.forall_mem_flatMap]
  exact fun g hg => H g (h.unroll g hg)

theorem WF.written [HMode] [Phase] (h : J.WF a o) : (J.written G).WellFormed a o := forall_steps h fun g hg => by
  cases g with
  | call => exact have ⟨_, hi, ho, distinct⟩ := hg; List.forall_mem_singleton.2 ⟨hi, ho, List.nodup_append'.2 distinct⟩
  | zero => exact List.forall_mem_singleton.2 trivial
  | swap => exact List.forall_mem_singleton.2 hg.2
  | _ => exact List.forall_mem_map.2 fun _ _ => trivial

theorem WF.plain_written {mode : HMode} [Phase] (h : J.WF a o) (plain : ¬mode.allow) : (J.written G).Plain :=
  forall_steps h fun g hg => by
  cases g with
  | call => exact List.forall_mem_singleton.2 trivial
  | zero => exact (plain hg).elim
  | swap => exact (plain hg.1).elim
  | _ => exact List.forall_mem_map.2 fun _ _ => trivial

private theorem reads_written (h : J.gates.Reads (·.1 < a')) : (J.written G).Reads a' :=
  forall_steps h fun g hg => by
  simp only [not_lt] at hg
  cases g with
  | call => exact List.forall_mem_singleton.2 hg
  | zero => exact List.forall_mem_singleton.2 (hg _ (.head _))
  | swap => exact List.forall_mem_singleton.2 trivial
  | _ => exact List.forall_mem_map.2 fun _ hp q hq => hg q (HGate.target_placed hp q hq)

/-- What is read off the calls is the same in both formats. -/
theorem filterMap_written {α : Type} {p : Template.Step J.w J.r G → Option α} {q : HGate (Fin J.w) (Fin J.r) → Option α}
    (h : ∀ g, g.steps.filterMap p = [g].filterMap q) :
    (J.written G).steps.filterMap p = J.gates.unroll.filterMap q := by
  rw [steps_written, List.filterMap_flatMap, funext h, ← List.filterMap_flatMap, List.flatMap_singleton']

theorem calls_written : (J.written G).calls = J.calls := by
  rw [Template.calls, steps_written, calls, HCirc.calls, HCirc.flags]
  induction J.gates.unroll with
  | nil => rfl
  | cons g l ih => cases g <;> simp_all [HGate.steps, HGate.flag, List.filterMap_cons]

theorem size_written_le : (J.written G).size ≤ J.cost := by
  refine Nat.add_le_add_left (le_trans ?_ HCirc.length_unroll_le) _
  rw [steps_written]
  refine (List.length_flatMap_le_mul fun g _ => ?_).trans_eq (mul_one _)
  cases g <;> simp [HGate.steps, HGate.length_placed]

theorem act_job_written [Gates.Matrices G] {E : HEnv} [Spelling.Sound G E] [HMode] [Phase] [Hosts G] (h : J.WF a o)
    (he : J.gates.All HGate.Elem) {β : HBox a o} (hβ : β.env = E) (one : β.Single) :
    (J.written G).job.gates.act β = J.gates.act β := by
  refine HCirc.act_eq_of_unroll (HCirc.unroll_of.trans (by rw [steps_written, List.flatMap_assoc])) fun g hg => ?_
  cases g with
  | gate =>
    exact (congrArg (HCirc.act β <| .of ·) (List.flatMap_map ..)).trans
      (HGate.act_placed (HCirc.All.unroll h _ hg) (he.unroll _ hg) rfl hβ)
  | call b ins outs r k => exact HGate.act_call_single one b ins outs r k
  | _ => rfl

end HJob

/-! ## Units and jobs as templates -/

/-- The unit in the trusted format: input wires, output wires, the others. -/
@[expose] def HUnit.template (T : HUnit a' o') (G : Type := Crypto.Gate) [Gates G] [Spelling G] : Template G :=
  T.expand.job.written G

/-- The job in the trusted format. -/
@[expose]
def HJob.template (J : HJob) (G : Type := Crypto.Gate) [Gates G] [Spelling G] : Template G := J.unit.template G

namespace HUnit

variable {T : HUnit a' o'}

theorem calls_template : (T.template G).calls = T.calls := HJob.calls_written.trans (calls_job.trans calls_expand)

theorem r_template : (T.template G).registerCount = T.r := r_expand

theorem size_template_le : (T.template G).size ≤ 6 * T.cost :=
  HJob.size_written_le.trans (cost_job_expand_le.trans (by rw [cost]; omega))

theorem WF.template [HMode] [Phase] (h : T.WF a o) : (T.template G).WellFormed a o := h.expand.job.written

/-- The steps of the template are the elementary gates of the unit. -/
theorem WF.hgates_template [Phase] (h : T.WF (mode := .plain) a o) :
    T.template.steps.flatMap Template.Step.hgates = T.expand.job.gates.unroll := by
  let _ := HMode.plain
  refine (congrArg _ HJob.steps_written).trans (List.flatMap_assoc.trans (.trans (List.flatMap_congr fun g hg => ?_)
    (List.flatMap_singleton' _)))
  exact HGate.hgates_steps (HCirc.All.unroll h.expand.job g hg) ((HCirc.elem_on elem_expand _ _).unroll g hg)

theorem WF.reads_template [HMode] [Phase] (h : T.WF a o) : (T.template G).Reads a' :=
  HJob.reads_written <| h.expand.reads.on id fun
    | .inl _, _ => rfl
    | .inr (.inl _), lt => ((Nat.le_add_right ..).not_gt lt).elim
    | .inr (.inr _), lt => (((Nat.le_add_right ..).trans (Nat.le_add_right ..)).not_gt lt).elim

variable [Gates.Matrices G] {E : HEnv} [Spelling.Sound G E] [HMode] [Phase] [Hosts G]

private theorem law_template (h : T.WF a o) {β : HBox a o} (hβ : β.env = E) (one : β.Single) :
    (T.template G).job.gates.law β = T.expand.job.gates.law β := funext fun _ =>
  congrArg (fun L : _ →ₗ[ℂ] _ => (Ket.born (L _)).map _)
    (HJob.act_job_written h.expand.job (HCirc.elem_on elem_expand _ _) hβ one)

theorem implements_template {G' : Type} [Gates G'] [Gates.Matrices G'] [Gates.Lawful G'] {C : QuantumCircuit G'}
    (hC : C.WellFormed) (h : T.WF C.inputQubits C.outputQubits) :
    (T.template G).Implements C (T.box h (C.box hC C.blank E)).law := by
  let β := C.box hC C.blank E
  let e := Hole.wires a' o' T.expand.w
  refine ⟨Nat.le_add_right .., h.template, h.reads_template, fun x y => ?_⟩
  obtain ⟨_, emb⟩ := emb_expand h β
  have input : (fun i => (word (a' + o' + T.expand.w) (.ofFn x))[i]) ∘ e = Sum.elim x fun _ => false := by
    funext k; rcases k with k | k | k <;> simp [word, BitVec.getElem_ofFnLE, e, Hole.wires, add_assoc]
  have law : (T.box h β).law x = ((T.template G).job.gates.law β ((word _ (.ofFn x))[·])).map
      fun u k => u (e (.inr (.inl k))) := by
    rw [← emb.law, law_box, law_template h (β := β) rfl fun _ => rfl, ← input]
    exact (h.expand.wf.map_law_on e.injective Function.injective_id _ _ _ fun _ => rfl).symm
  rw [law, ← PMF.real, ← PMF.pr_singleton, PMF.pr_map, Template.pr_law hC _ h.template, Template.probOn,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  have lt (k) (hk : k < o') : a' + k < (T.template G).qubits := show _ < a' + o' + _ by omega
  simp +contextual [funext_iff, Fin.forall_iff, e, Hole.wires, BitVec.getLsbD_eq_getElem (lt _ _)]

end HUnit

namespace HJob

variable {J : HJob}

theorem WF.template [HMode] [Phase] (h : J.WF a o) : (J.template G).WellFormed a o := h.unit.template

theorem WF.plain_template {mode : HMode} [Phase] (h : J.WF a o) (plain : ¬mode.allow := by exact id) :
    (J.template G).Plain := HJob.WF.plain_written h.unit.expand.job plain

theorem r_template : (J.template G).registerCount = J.r := HUnit.r_template

theorem calls_template : (J.template G).calls = J.calls := HUnit.calls_template.trans calls_unit

theorem size_template_le : (J.template G).size ≤ 3 * J.cost :=
  size_written_le.trans (HUnit.cost_job_expand_le.trans (by simp [cost, unit]; omega))

theorem law_template [Gates.Matrices G] {E : HEnv} [Spelling.Sound G E] [HMode] [Phase] [Hosts G] (h : J.WF a o)
    {β : HBox a o} (hβ : β.env = E) (one : β.Single) :
    ((J.template G).job.law β).map (·.take J.w) = J.law β := by
  rw [← law_expand h, law_eq, law_eq, template, HUnit.law_template h.unit hβ one]; rfl

end HJob

section
variable [Enc G] [Spelling.Polys G]

theorem Poly.hgate_steps {Γ : Ctx} {w r : Γ.ι → ℕ} {g : ∀ i, HGate (Fin (w i)) (Fin (r i))} (h : Poly Γ g) :
    Poly Γ fun i => (g i).steps (G := G) := by
  have placed {Δ : Ctx} {w r : Δ.ι → ℕ} {g : ∀ i, HGate (Fin (w i)) (Fin (r i))} (h : Poly Δ g) :
      Poly Δ fun i => ((g i).placed G).map (Template.Step.gate (r := r i)) :=
    h.hgate_placed.list_map (((const 0).mk var).of_enc fun _ => rfl)
  exact HGate.polySplit (F := fun _ => HGate.steps) h (placed (HGate.poly_gate var))
    ((((const 1).mk (var.fst.mk (var.snd.fst.mk (var.snd.snd.fst.mk var.snd.snd.snd.fst)))).cons nil).of_enc fun _ =>
      rfl)
    ((((const 2).mk var).cons nil).of_enc fun _ => rfl) ((((const 3).mk var).cons nil).of_enc fun _ => rfl)

theorem Poly.template_of_gates {Γ : Ctx} {a' o' : Γ.ι → ℕ} {T : ∀ i, HUnit (a' i) (o' i)} (h : Poly Γ T)
    (binary : Poly Γ fun i => (T i).gates) : Poly Γ fun i => (T i).template G := by
  have width := h.hunit_expand_w binary.hcirc_mass
  refine once width ?_
  keep width : PolyU Γ fun i => (T i).expand.w
  have gates : Poly Γ fun i => (T i).expand.job.gates := (h.hunit_expand_gates binary width).hcirc_on
    (hole_wires h.hunit_a.toPoly.weaken h.hunit_o.toPoly.weaken var) var
  exact (Poly.unary ((h.hunit_a.un_add h.hunit_o).un_add width)).mk
    ((Poly.unary h.hunit_expand_r).mk (gates.list_map (by poly [hgate_steps])))

theorem Poly.hunit_template {Γ : Ctx} {a' o' : Γ.ι → ℕ} {T : ∀ i, HUnit (a' i) (o' i)} (h : Poly Γ T) :
    Poly Γ fun i => (T i).template G :=
  h.template_of_gates h.hunit_gates

theorem Poly.hjob_template {Γ : Ctx} {J : Γ.ι → HJob} (h : Poly Γ J) : Poly Γ fun i => (J i).template G :=
  h.hjob_unit.hunit_template

end

/-! ## Units with copies of a given circuit as circuits -/

/-- The gates of a unit without calls, in the trusted format. -/
@[expose]
def HUnit.placed (S : HUnit a o) (G : Type := Crypto.Gate) [Gates G] [Spelling G] : List (Placed (a + o + S.w) G) :=
  S.gates.unroll.flatMap fun g => (g.map (Hole.wires a o S.w) id).placed G

/-- The unit with copies of the given circuit, as a trusted circuit without measurements. -/
@[expose] def HUnit.circuit (T : HUnit a' o') (C : QuantumCircuit G) : QuantumCircuit G :=
  ⟨a', o', (T.expand.fill C.unit).w, ((T.expand.fill C.unit).placed G).map .inl⟩

namespace HUnit

variable {T : HUnit a' o'} {C : QuantumCircuit G}

section
variable {S : HUnit a o}

/-- The circuit with the gates of a unit without calls. -/
abbrev bare (S : HUnit a o) (G : Type := Crypto.Gate) [Gates G] [Spelling G] : QuantumCircuit G :=
  ⟨a, o, S.w, (S.placed G).map .inl⟩

theorem wf_bare (h : S.gates.Reads (·.isLeft)) : (S.bare G).WellFormed := by
  refine .of_gates fun p hp q hq => ?_
  obtain ⟨g, hg, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (g.targets_map .. ▸ HGate.target_placed hp q hq)
  have := h.unroll g hg i hi
  rcases i with i | i | i
  exacts [(this rfl).elim, Nat.le_add_right .., (Nat.le_add_right ..).trans (Nat.le_add_right ..)]

theorem size_bare : (S.bare G).size ≤ S.cost := by
  refine Nat.add_le_add (Nat.le_add_right ..) (le_trans ?_ HCirc.length_unroll_le)
  rw [List.length_map, placed]
  exact (List.length_flatMap_le_mul fun g _ => HGate.length_placed ..).trans_eq (mul_one _)

theorem gates_bare : (S.bare G).gates = S.placed G := List.filterMap_map.trans List.filterMap_some

variable [Gates.Matrices G] [Gates.Lawful G] {E : HEnv} [Spelling.Sound G E] [HMode] [Phase] [Hosts G]

theorem emb_bare (h : S.WF 0 0) (he : S.gates.All HGate.Elem) (hr : S.r = 0) :
    (S.box h (.empty E)).Emb ((S.bare G).box (wf_bare h.reads) (QuantumCircuit.blank _) E)
      fun p => BitVec.ofFnLE p.1 := by
  obtain ⟨w, r, D⟩ := S
  obtain rfl : r = 0 := hr
  let e := Hole.wires a o w
  let β := HBox.empty E
  have numbered : (HCirc.of ((placed ⟨w, 0, D⟩ G).flatMap Placed.hgates)).act β = (D.on e id).act β := by
    rw [← (h.wf.on e.injective Function.injective_id).act_placed (G := G) (HCirc.elem_on he e id) (β := β) rfl,
      HCirc.unroll_on, List.flatMap_map, placed]
  have act : (bare ⟨w, 0, D⟩ G).unit.gates.act β = D.act β := by
    change ((HCirc.of ((bare ⟨w, 0, D⟩ G).gates.flatMap Placed.hgates)).on e.symm id).act _ = _
    rw [gates_bare]
    refine (HCirc.act_on_congr e.symm.injective Function.injective_id numbered).trans (congrArg _ ?_)
    simp only [HCirc.on_on, Equiv.symm_apply_apply, id_eq, HCirc.on_id]
  have emb := QuantumCircuit.emb_box (wf_bare (G := G) h.reads)
  have same x : (bare ⟨w, 0, D⟩ G).unit.mat β x = mat ⟨w, 0, D⟩ β x := by rw [mat, act]; rfl
  have acts x := (emb.V x).trans (congrArg (_ * ·) (same x))
  exact ⟨emb.inj, emb.zero, acts, emb.adv, rfl, acts⟩

end

private theorem emb_trans {β β' β'' : HBox a o} (h : ∃ e, β.Emb β' e) (h' : ∃ e, β'.Emb β'' e) : ∃ e, β.Emb β'' e :=
  h.elim fun _ h => h'.elim fun _ h' => ⟨_, h.trans h'⟩

theorem a_circuit : (T.circuit C).inputQubits = a' := rfl

theorem o_circuit : (T.circuit C).outputQubits = o' := rfl

theorem unitary_circuit : (T.circuit C).Unitary := List.forall_mem_map.2 fun _ _ => rfl

theorem size_circuit_le : (T.circuit C).size ≤ 100 * T.cost * (1 + C.size) := by
  refine size_bare.trans (cost_fill_le.trans ?_)
  grw [cost_expand_le, QuantumCircuit.cost_unit_le]
  nlinarith [Nat.zero_le T.cost, Nat.zero_le (T.cost * C.size)]

variable [HMode] [Phase] [Hosts G]

theorem WF.circuit (h : T.WF C.inputQubits C.outputQubits) (hC : C.WellFormed) : (T.circuit C).WellFormed :=
  wf_bare (h.expand.fill (hC.unit 0 0)).reads

variable [Gates.Matrices G] [Gates.Lawful G] {E : HEnv} [Spelling.Sound G E]

theorem emb_fill_unit (h : T.WF C.inputQubits C.outputQubits) (he : T.gates.All HGate.Elem) (hC : C.WellFormed) :
    ∃ e, (T.box h (C.box hC C.blank E)).Emb (((T.fill C.unit).bare G).box
      (wf_bare (h.fill (hC.unit 0 0)).reads) (QuantumCircuit.blank _) E) e :=
  emb_trans (emb_trans ⟨_, (QuantumCircuit.emb_unit hC).unit h⟩ (emb_fill h (hC.unit 0 0) _))
    ⟨_, emb_bare _ (elem_fill he QuantumCircuit.elem_unit) r_fill⟩

theorem emb_circuit (h : T.WF C.inputQubits C.outputQubits) (hC : C.WellFormed) :
    ∃ e, (T.box h (C.box hC C.blank E)).Emb
    ((T.circuit C).box (h.circuit hC) (QuantumCircuit.blank _) E) e :=
  emb_trans (emb_expand h _) (emb_fill_unit h.expand elem_expand hC)

theorem law_circuit (h : T.WF C.inputQubits C.outputQubits) (hC : C.WellFormed) (x : Fin a' → Bool) :
    ((T.circuit C).law (x ∘ Fin.cast a_circuit)).map (· ∘ Fin.cast o_circuit.symm) =
      (T.box h (C.box hC C.blank E)).law x :=
  (PMF.map_id _).trans
    ((QuantumCircuit.law_box (h.circuit hC) _ _).symm.trans ((emb_circuit h hC).elim fun _ e => e.law x))

theorem orc_circuit (h : T.WF C.inputQubits C.outputQubits) (hC : C.WellFormed) (I : Type) (O : I → Type) [Enc I]
    [∀ x, Enc (O x)] :
    ((T.circuit C).solver : RandomFunction I O) = (T.box h (C.box hC C.blank E)).orc I O :=
  (QuantumCircuit.orc_box (h.circuit hC) I O).symm.trans ((emb_circuit h hC).elim fun _ e => e.orc)

theorem test_circuit (h : T.WF C.inputQubits C.outputQubits) (hC : C.WellFormed) (I : Type) [Enc I] :
    ((T.circuit C).decider : RandomFunction I _) = (T.box h (C.box hC C.blank E)).test I :=
  (QuantumCircuit.test_box (h.circuit hC) I).symm.trans ((emb_circuit h hC).elim fun _ e => e.test)

end HUnit

section
variable [Enc G] [Spelling.Polys G] {Γ : Ctx} {a' o' : Γ.ι → ℕ} {T : ∀ i, HUnit (a' i) (o' i)}

private theorem Poly.hunit_bare (h : Poly Γ T) (cost : PBd Γ fun i => (T i).cost)
    (mass : PBd Γ fun i => (T i).gates.mass) : Poly Γ fun i => (T i).bare G := by
  refine h.once ?_
  keep h
  have ha := h.hunit_a
  have ho := h.hunit_o
  have on := (h.hunit_gates mass).hcirc_on (e := fun i => Hole.wires (a' i) (o' i) _) (f := fun _ => id)
    (hole_wires ha.toPoly.weaken ho.toPoly.weaken var) var
  have steps : Poly Γ fun i => (T i).placed G :=
    ((on.hcirc_unroll (cost.of_le fun _ => HCirc.length_unroll_le.trans (HCirc.cost_on ..).le |>.trans
      (Nat.le_add_left ..))).list_flatMap (f := fun _ g => g.placed G) var.hgate_placed).congr fun _ => by
        rw [HCirc.unroll_on, List.flatMap_map]; rfl
  exact (Poly.unary ha).mk ((Poly.unary ho).mk
    ((Poly.unary (HUnit.polyU_w h)).mk (steps.list_map var.inl)))

theorem Poly.hunit_circuit {C : Γ.ι → QuantumCircuit G} (h : Poly Γ T) (hc : PBd Γ fun i => (T i).cost)
    (hC : Poly Γ C) :
    Poly Γ fun i => (T i).circuit (C i) :=
  have hS := h.hunit_expand.hunit_fill hC.circuit_unit hC.cost_circuit_unit hC.circuit_unit_mass h.hunit_expand_mass
  have cost : PBd Γ fun i => ((T i).expand.fill (C i).unit).cost :=
    (((PBd.const 16).mul ((PBd.const 3).mul hc)).mul ((PBd.const 1).add hC.cost_circuit_unit)).of_le fun _ =>
      HUnit.cost_fill_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ HUnit.cost_expand_le))
  have mass := hC.circuit_unit.hunit_fill_mass hC.cost_circuit_unit hC.circuit_unit_mass h.hunit_expand_mass
  hS.hunit_bare cost mass

end

end QL

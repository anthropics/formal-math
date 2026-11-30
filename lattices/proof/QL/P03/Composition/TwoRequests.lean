/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Universal.Composition.TwoCircuits
import QL.Quantum.Listing.Units.Templates
import QL.Quantum.Listing.Units.Stepwise
public import QL.P03.Composition.Requests
public import QLStatement.P03.Side.TwoCalls

/-! # Templates with calls of two given circuits (P03, proof of Lemma 18.8, last sentence of the first step)

A call on a register with an even number applies the first circuit, one on a register with an odd number the second; the
first bit of a run names the circuit. -/

public section

namespace QL

open Common Matrix

variable {G : Type} [Gates G] {a o : ℕ}

/-! ## Jobs -/

/-- A call on a register with an odd number becomes a call of the second subroutine, and so does any call if `all`
holds. -/
@[expose] def HGate.split {ι : Type} {r : ℕ} (all : Bool) : HGate ι (Fin r) → HGate ι (Fin r)
  | .call b ins outs k _ => .call b ins outs k (all || decide (k.1 % 2 = 1))
  | g => g

@[expose, reducible, inherit_doc HGate.split]
def HJob.split (J : HJob) (all : Bool) : HJob := ⟨J.w, J.r, J.gates.map fun b => (b.1, b.2.map (HGate.split all))⟩

namespace HJob

variable {J : HJob} {all : Bool}

private theorem unroll_split : (J.split all).gates.unroll = J.gates.unroll.map (HGate.split all) := by
  simp [HCirc.unroll, List.map_flatMap, List.flatMap_map]

private theorem flags_split : (J.split all).gates.flags = J.gates.flags := by
  rw [HCirc.flags, unroll_split, List.filterMap_map]
  refine congrArg (List.filterMap · _) (funext fun g => ?_)
  cases g <;> rfl

private theorem cost_split : (J.split all).cost = J.cost := by
  rw [cost, HCirc.cost, unroll_split, List.map_map]
  refine congrArg (fun f => _ + (List.map f _).sum) (funext fun g => ?_)
  cases g <;> rfl

private theorem split_once (o : ℕ) (x : List Bool) : (once o x).split false = once o x := by
  simp [split, once, HCirc.of, HGate.split]

private theorem WF.split [mode : HMode] [Phase] (h : J.WF a o) (allow : mode.allow) :
    (J.split all).WF (mode := mode.both) a o := by
  refine List.forall_mem_map.2 fun b hb => List.forall_mem_map.2 fun g hg => ?_
  have wf := (h.mono HMode.le_both :) b hb g hg
  cases g with
  | call => exact ⟨fun _ => ⟨allow, trivial⟩, wf.2⟩
  | _ => exact wf

end HJob

private theorem Poly.hjob_split {Γ : Ctx} {J : Γ.ι → HJob} {all : Γ.ι → Bool} (h : Poly Γ J) (hall : Poly Γ all) :
    Poly Γ fun i => (J i).split (all i) :=
  h.once fun h => .hjob_mk (HJob.polyU_w h) (HJob.polyU_r h)
    (h.hjob_gates.list_map (Poly.var.fst.mk (Poly.var.snd.list_map (by poly [HGate.split]))))

/-- The job for a request, its calls being shared out between the two subroutines. -/
@[expose] def P03.Request.jobTwo [Spelling G] (a o : ℕ) : Request G → HJob
  | template T => T.job.split false
  | run x => (job (G := G) a o (run x.tail)).split (x.headD false)

theorem P03.Request.jobsTwo [Spelling G] [Enc G] [Spelling.Polys G] [mode : HMode] [ph : Phase] [Hosts G]
    (allow : mode.allow) : @Jobs G _ _ mode.both ph jobTwo := by
  have jobs := jobs (G := G) allow
  refine @Jobs.mk G _ _ mode.both ph _ ?_ ?_ ?_ ?_ fun {_ a o _} hs ha ho h => ?_
  · rintro a o (T | x)
    exacts [HJob.flags_split.trans (jobs.flags a o (template T)), HJob.flags_split.trans (jobs.flags a o (run _))]
  · rintro a o (T | x) wf
    exacts [HJob.cost_split.trans_le (jobs.cost wf), HJob.cost_split.trans_le (jobs.cost (R := run _) trivial)]
  · rintro a o (T | x) wf
    exacts [(jobs.wf wf).split allow, (jobs.wf (R := run _) trivial).split allow]
  · rintro a o (T | x) l
    exacts [Eq.le, fun _ => List.length_take_le ..]
  · exact poly_request_cases (f := fun i R => R.jobTwo (a i) (o i)) h
      ((poly_template_job .var (hs.weaken.of_le fun p => (congrArg Request.size p.2.2 :).ge)).hjob_split (.const false))
      ((ho.weaken.hjob_once (.list_pad ha.weaken Poly.var.list_tail (.const false))).hjob_split
        (Poly.var.list_headD (.const false)))

/-! ## The jobs carry the templates out -/

section
open P03 Staged Stepwise

variable {β : HBox a o} {C : (Fin a → Bool) → Staged _ _} {U} (hC : ∀ x, (C x).mat = β.V x)
  (hU : Universal.Seconds β U true)

include hC in
private theorem either_false : (either (Universal.sock β C U) false).circuit = (Plug.single β).text := funext fun x =>
  congrArg (fun M => named 0 (step M)) (by simp [Universal.dir, hC, Plug.widen_self])

include hU in
private theorem either_true : (either (Universal.sock β C U) true).circuit = (Plug.single β).text₂ := funext fun x => by
  obtain ⟨_, rfl, second⟩ := hU
  exact congrArg (fun M => named 0 (step M)) ((second x).trans (Plug.widen_self β.flip x).symm)

variable [Gates.Matrices G] [Gates.Lawful G] [Spelling G] {E : HEnv} [Spelling.Sound G E] [mode : HMode] [Phase]
  (env : β.env = E)
include hC hU env

private theorem carries_split {w r : ℕ} {s : Template.Step w r G} (wf : ∀ g ∈ s.hgates, g.WF a o) :
    (Plug.single β).Carries a o False (.of (s.hgates.map (HGate.split false)))
      (fun _ : Unit => s.staged (either (Universal.sock β C U) s.second)) spot spot := by
  have good := Plug.good_single (β := β)
  have first := carries_step (rev := False) good (fun g ψ y h => g.act_hgates _ ψ y h env) wf
  have second := carries_step (rev := False) good.flip (fun g ψ y h => g.act_hgates _ ψ y h env) wf
  let carries l c := (Plug.single β).Carries a o False (.of l)
    (fun _ : Unit => s.staged (Socket.mk (a := a) (o := o) _ β.zero c)) spot spot
  cases odd : s.second
  · refine (congrArg₂ carries ((List.map_congr_left fun g hg => ?_).trans (List.map_id _)) (either_false hC)).mpr first
    obtain p | ⟨b, ins, outs, k⟩ | _ | _ := s
    · have idle := (p.mem_hgates hg).2.1
      cases g <;> first | rfl | cases idle
    · exact List.mem_singleton.1 hg ▸ congrArg (HGate.call b ins outs k ·) odd
    all_goals exact List.mem_singleton.1 hg ▸ rfl
  · obtain _ | ⟨b, ins, outs, k⟩ | _ | _ := s <;> try cases odd
    refine (congrArg (carries _) (either_true hU)).mpr (second.turn ?_)
    rw [HCirc.unroll_of, HCirc.unroll_of]
    exact congrArg ([HGate.call b ins outs k ·]) odd

private theorem carries_stagesTwo {w r : ℕ} {l : List (Template.Step w r G)}
    (wf : ∀ g ∈ l.flatMap Template.Step.hgates, g.WF a o) :
    (Plug.single β).Carries a o False (.of ((l.flatMap Template.Step.hgates).map (HGate.split false)))
      (fun _ : Unit => stagesTwo (Universal.sock β C U) l) spot spot := by
  induction l with
  | nil => simpa [Plug.Carries, Plug.list] using! carries_id
  | cons s l ih =>
    rw [List.flatMap_cons, List.forall_mem_append] at wf
    have both (l l' : List (HGate (Fin w) (Fin r))) : (Plug.single β).list (.of (l ++ l')) =
        (Plug.single β).list (.of l) ++ (Plug.single β).list (.of l') := by simp [Plug.list]
    rw [Plug.Carries, List.flatMap_cons, List.map_append, both]
    exact .seq (carries_split hC hU env wf.1) (.seq (p := []) carries_seen (ih wf.2))

/-- The job for a request carries it out with the two circuits. -/
private theorem tries_jobTwo {R : Request G} (wf : (R.job a o).WF a o) :
    (R.jobTwo a o).Tries (.single β) a o (R.out o) (R.trialTwo (Universal.sock β C U)) := by
  obtain T | x := R
  · exact tries_of_carries (carries_stagesTwo hC hU env (HCirc.all_of.1 wf))
  let trial (c) := ((Socket.run (o := o) ⟨β.W, β.zero, c⟩ (padTo a x.tail)).trial β.zero).map List.ofFn
  have once {𝓑} (good : Plug.Good 𝓑 a o) := ((HJob.Runs.once good (padTo a x.tail)).tries.map List.ofFn).congr
    (out' := List.take o) fun y => (ofFn_padTo_ofFn (Nat.le_add_right ..)).symm
  change HJob.Tries (.split _ (x.headD false)) _ _ _ _
    (trial (either (Universal.sock β C U) (x.headD false)).circuit)
  cases x.headD false
  · rw [either_false hC, Request.job, HJob.split_once]
    exact once Plug.good_single
  · obtain ⟨lay, carries, reads⟩ := once (Plug.good_single (β := β)).flip
    rw [either_true hU]
    refine ⟨lay, carries.turn (HJob.unroll_split.trans ?_), reads⟩
    simp [Request.job, HJob.once, HGate.split, HGate.turn]

omit hC hU env in
/-- An algorithm that runs the jobs for the requests of `t` carries them out with whatever two circuits stand in the
calls. -/
theorem P03.spellsAt_two [Hosts G] (allow : mode.allow) {α : Type} {t : Alg (runSig G) α} {T : Alg holeSig α}
    (h : ∀ 𝓑 (trial : Request G → Trial (List Bool)),
      (∀ R : Request G, R.WF a o → (R.jobTwo a o).Tries 𝓑 a o (R.out o) (trial R)) →
      letI := mode.both; (runner (Request.jobTwo a o) o).Serves a o 𝓑 (Sum.rec Trial.coins trial) t T)
    {𝓡 : Universal.Given a o} (boxed : Universal.Boxed 𝓡 E true) :
    Universal.SpellsAt 𝓡 E (· = ⟨_, t, Sum.rec Trial.coins (Request.trialTwo 𝓡)⟩) T := by
  obtain ⟨β, C, U, rfl, hC, hU, -, env⟩ := boxed
  have serves := h _ _ fun _ wf => tries_jobTwo hC hU env (wf.job allow)
  let _ := mode.both
  exact env ▸ serves.spellsAt (s := ⟨_, t, _⟩) hC hU rfl

end

/-! ## The jobs have the laws of the templates -/

namespace Common.QuantumCircuit

variable {C D : QuantumCircuit G} (hC : C.WellFormed) (hD : D.WellFormed)
include hC hD

variable [Gates.Matrices G] [Gates.Lawful G] (E : HEnv)

/-- The two circuits on the common registers. -/
private noncomputable def besideBox : HBox (C.inputQubits + D.inputQubits) (C.outputQubits + D.outputQubits) :=
  { (C.beside D false).box (wf_beside hC hD _) (blank _) E with
    alt x := ⟨((C.beside D true).box (wf_beside hC hD _) (blank _) E).V x, (wf_beside hC hD true).isUnitary x⟩ }

private theorem law_split_once (o : ℕ) (x : List Bool) (k : Bool) :
    ((HJob.once o x).split k).law (besideBox hC hD E) =
      (HJob.once o x).law ((C.beside D k).box (wf_beside hC hD k) (blank _) E) := by
  have acts : ((HJob.once o x).split k).gates.act (besideBox hC hD E) =
      (HJob.once o x).gates.act ((C.beside D k).box (wf_beside hC hD k) (blank _) E) := by
    rw [HCirc.act, HJob.unroll_split, List.foldr_map]
    refine List.foldr_ext _ _ _ fun g hg _ => congrArg _ ?_
    obtain written | called := List.mem_append.1 ((congrArg (g ∈ ·) HCirc.unroll_of).mp hg)
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 written
      rfl
    · obtain rfl := List.mem_singleton.1 called
      cases k <;> rfl
  rw [HJob.law, HJob.law, HJob.state, HJob.state, acts]
  rfl

variable [Spelling G] [Spelling.Sound G E] [mode : HMode] [Phase] [Hosts G]

private theorem emb_besideBox : (pairBox hC hD E).Emb (besideBox hC hD E) fun p => BitVec.ofFnLE p.1 := by
  have emb k := emb_box (E := E) (wf_beside hC hD k)
  have same k x : (C.beside D k).unit.mat (.empty E) x =
      ((C.left D).twin (bif k then C.right D else (C.left D).gates)).mat (.empty E) x := by
    rw [HUnit.mat, unit_beside]
    rfl
  have acts k x := ((emb k).V x).trans (congrArg (_ * ·) (same k x))
  exact ⟨(emb false).inj, (emb false).zero, acts false, (emb false).adv, rfl, acts true⟩

omit [Hosts G] in
private theorem act_split {w r : ℕ} {l : List (Template.Step w r G)}
    (h : ∀ g ∈ l.flatMap Template.Step.hgates, g.WF (C.inputQubits + D.inputQubits) (C.outputQubits + D.outputQubits))
    (ψ : HAmp (Fin w) (Fin r) (BitVec (C.otherQubits + D.otherQubits))) :
    (fun p : BitVec w × (Fin r → BitVec (C.otherQubits + D.otherQubits)) =>
      (HCirc.of ((l.flatMap Template.Step.hgates).map (HGate.split false))).act
      (besideBox hC hD E) ψ ((p.1[·]), p.2)) =
      l.foldl (fun ψ s => s.matrix (C.beside D s.second) *ᵥ ψ) fun q => ψ ((q.1[·]), q.2) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons s l ih =>
    rw [List.flatMap_cons, List.forall_mem_append] at h
    have gate : ∀ g ∈ s.hgates, (g.split false).act (besideBox hC hD E) =
        g.act ((C.beside D s.second).box (wf_beside hC hD _) (blank _) E) := by
      intro g hg
      obtain p | ⟨b, ins, outs, k⟩ | _ | _ := s
      · have idle := (p.mem_hgates hg).2.1
        cases g <;> first | rfl | cases idle
      · obtain rfl := List.mem_singleton.1 hg
        have call (c : Bool) : (HGate.call b ins outs k c).act (besideBox hC hD E) =
            (HGate.call b ins outs k).act ((C.beside D c).box (wf_beside hC hD c) (blank _) E) := by cases c <;> rfl
        exact call _
      all_goals exact List.mem_singleton.1 hg ▸ rfl
    have step : (HCirc.of (s.hgates.map (HGate.split false))).act (besideBox hC hD E) =
        (HCirc.of s.hgates).act ((C.beside D s.second).box (wf_beside hC hD _) (blank _) E) := by
      simp only [HCirc.act, HCirc.unroll_of, List.foldr_map]
      exact List.foldr_ext _ _ _ fun g hg _ => congrArg _ (gate g hg)
    have trusted := Template.act_steps (E := E) (l := [s]) (wf_beside hC hD s.second) (blank _) (by simpa using h.1) ψ
    rw [List.flatMap_singleton] at trusted
    rw [List.flatMap_cons, List.map_append, List.foldl_cons, ← step] at *
    exact (funext fun _ => congrFun (HCirc.act_of_append ..) _).trans
      ((ih h.2 _).trans (congrArg (List.foldl _ · l) trusted))

private theorem law_split_mem (allow : mode.allow) (T : Template G) :
    ((T.job.split false).law (pairBox hC hD E)).map some ∈ C.specTwo D T := by
  intro h y
  have wf := (h.job allow).split (all := false) allow
  have run := act_split hC hD E (HCirc.all_of.1 (h.job allow))
    (tensorOfTwo (Ket.ket fun _ => false) (tensorOfFamily fun _ => (besideBox hC hD E).adv))
  have start :
      (fun q : BitVec T.qubits × (Fin T.registerCount → BitVec (C.otherQubits + D.otherQubits)) =>
        tensorOfTwo (Ket.ket fun _ => false)
      (tensorOfFamily fun _ => (besideBox hC hD E).adv) (fun i : Fin T.qubits => q.1[i], q.2)) =
        Pi.single (0, fun _ => 0) 1 := by
    funext q
    have zeros := tensorOfFamily_single (R := ℂ) fun _ : Fin T.registerCount =>
      (0 : BitVec (C.otherQubits + D.otherQubits))
    refine (congrFun ((congrArg (tensorOfTwo _) zeros).trans (tensorOfTwo_single ..)) _).trans ?_
    have same : ((fun i : Fin T.qubits => q.1[i]), q.2) = (fun _ => false, fun _ => 0) ↔ q = (0, fun _ => 0) := by
      simp [Prod.ext_iff, funext_iff, BitVec.eq_of_getElem_eq_iff, Fin.forall_iff]
    by_cases zero : q = (0, fun _ => 0)
    · exact (congrArg _ (same.2 zero)).trans ((Pi.single_eq_same ..).trans (by rw [zero, Pi.single_eq_same]))
    · exact (Pi.single_eq_of_ne (mt same.1 zero) _).trans (by rw [Pi.single_eq_of_ne zero])
  have emb := emb_besideBox hC hD E
  let _ := mode.both
  rw [← emb.job_law wf, HJob.law, PMF.map_comp, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  refine congrArg _ ((Ket.real_map_born_fst (wf.nsq_state _) ((Option.some_injective _).comp List.ofFn_injective)
    fun i : Fin T.qubits => y[i]).trans ?_)
  exact Finset.sum_congr rfl fun v _ => congrArg (‖·‖ ^ 2) (congrFun (start ▸ run) (y, v))

open P03 in
theorem law_jobTwo_mem (allow : mode.allow) (R : Request G) :
    (((R.jobTwo (C.inputQubits + D.inputQubits) (C.outputQubits + D.outputQubits)).law (pairBox hC hD E)).map
      (R.out (C.outputQubits + D.outputQubits))).map some ∈
      servingTwo C D R := by
  obtain T | x := R
  · exact (PMF.map_id _).symm ▸ law_split_mem hC hD E allow T
  have formed : (Request.run (G := G) x.tail).WF (C.inputQubits + D.inputQubits) (C.outputQubits + D.outputQubits) :=
    trivial
  have wf := (formed.job allow).split (all := x.headD false) allow
  have emb := emb_besideBox hC hD E
  let _ := mode.both
  rw [Request.jobTwo, ← emb.job_law wf, Request.job, law_split_once, Request.out, HJob.law_once, PMF.map_comp]
  exact congrArg _ (law_box (wf_beside hC hD _) _ E)

end Common.QuantumCircuit

/-! ## A unit that calls two subroutines, as marked steps -/

/-- With `C` and `D` in the calls, the marked steps carry out what the unit carries out. -/
theorem Common.QuantumCircuit.exists_plugTwo {C D : Common.QuantumCircuit G} [Spelling G] [mode : HMode] [Phase]
    [Gates.Matrices G] [Gates.Lawful G] (E : HEnv) [Spelling.Sound G E] [Hosts G] (hC : C.WellFormed)
    (hD : D.WellFormed) :
    ∃ 𝓑 : Plug, 𝓑.Ready (C.inputQubits + D.inputQubits) (C.outputQubits + D.outputQubits) ∧ 𝓑.env = E ∧
    Universal.given _ _ 𝓑 true = ⟨(C.beside D false).socket, some (C.beside D true).socket.circuit⟩ ∧
    ∀ {a' o'} {S : HUnit a' o'} {𝓢 e},
      S.Carries 𝓑 (C.inputQubits + D.inputQubits) (C.outputQubits + D.outputQubits) 𝓢 e →
      S.WF (mode := mode.both) (C.inputQubits + D.inputQubits) (C.outputQubits + D.outputQubits) →
        (S.expand.job.marked G).Carries C D 𝓢 := by
  let β := besideBox hC hD E
  have text (β : HBox (C.inputQubits + D.inputQubits) (C.outputQubits + D.outputQubits)) :
      (Plug.single β).text = fun x => .named 0 (.step (β.V x)) :=
    funext fun x => congrArg (fun U => Staged.named 0 (.step U)) (Plug.widen_self β x)
  let given (c c' : _ → Staged (_ × β.W) (_ × β.W)) :
      Universal.Given (C.inputQubits + D.inputQubits) (C.outputQubits + D.outputQubits) :=
    ⟨⟨β.W, β.zero, c⟩, some c'⟩
  refine ⟨.single β, Plug.ready_single rfl, rfl, congrArg₂ given (text β) (text β.flip), fun h wf => ?_⟩
  refine HUnit.Carries.inOrder (mode := mode.both)
    (mat := fun s : Template.Step _ _ G × Bool => s.1.matrix (C.beside D s.2)) (fun g wf elem χ p => ?_) h wf
  have one := QuantumCircuit.writes_steps (G' := G) (E := E) (hC := QuantumCircuit.wf_beside hC hD g.second)
    (φ := QuantumCircuit.blank _)
    g.first wf.first (by cases g <;> exact elem) χ p
  rw [List.foldl_map]
  rcases g with _ | ⟨_, _, _, _, _ | _⟩ | _ | _ <;> exact one

end QL

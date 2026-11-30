/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Listing.Units.Stepwise
public import QL.Quantum.Listing.Read.Requests
import QL.Quantum.Listing.Read.Kinds
public import QL.Quantum.Built.Universal.Jobs
public import QLStatement.P03.Text.Two.Unitary

/-! # Requests (runs of templates and runs of the subroutine) as jobs; queries are read as requests -/

public section

namespace QL.P03

open Crypto QL.Common QL.BinaryTree

variable {G : Type} [Gates G] {a o : ℕ} {R : Request G}

namespace Request

/-- A request as a member of a sum. -/
private def view : Request G → Template G ⊕ List Bool
  | template T => .inl T
  | run x => .inr x

private theorem hd_enc_ne [Enc G] (T : Template G) : (enc T).hd ≠ enc [true] := fun e => by
  have same : List.replicate T.qubits false = [true] := Enc.Injective.inj ((enc_replicate_false _).trans e)
  cases List.eq_of_mem_replicate (same ▸ List.mem_singleton_self true)

instance [Enc G] [Enc.Injective G] : Enc.Injective (Request G) := ⟨by
  rintro (T | x) (T' | x') e
  · exact congrArg _ (Enc.Injective.inj e)
  · exact (hd_enc_ne T (congrArg BinaryTree.hd e)).elim
  · exact (hd_enc_ne T' (congrArg BinaryTree.hd e).symm).elim
  · exact congrArg _ (Prod.mk.inj (Enc.Injective.inj (α := List Bool × List Bool) e)).2⟩

theorem length_directions_le (R : Request G) : R.directions.length ≤ R.size := by
  cases R
  exacts [(length_directions _).trans_le (calls_le_size _), le_rfl]

theorem WF.top {dom} (h : R.WF a o dom) : R.WF a o := by cases R; exacts [h, trivial]

/-- The answer is read off the outcome of the job. -/
@[expose] def out (o : ℕ) : Request G → List Bool → List Bool
  | template _ => id
  | run _ => .take o

variable [Spelling G]

/-- A run of the subroutine is a job with one call. -/
@[expose] def job (a o : ℕ) : Request G → HJob
  | template T => T.job
  | run x => .once o (.ofFn (padTo a x))

/-- The law of the answer. -/
@[expose] noncomputable def law (β : HBox a o) (R : Request G) : PMF (List Bool) := ((R.job a o).law β).map (R.out o)

theorem flags_job (R : Request G) : (R.job a o).gates.flags = R.directions := by
  cases R
  · exact P03.flags_job _
  · dsimp only [job, HJob.once]
    simp [directions, HCirc.flags, HGate.flag]

theorem cost_job_le (h : R.WF a o) : (R.job a o).cost ≤ R.size * (4 * (a + o) + 2) := by
  cases R
  · exact (P03.cost_job_le h).trans (Nat.mul_le_mul_left _ (by omega))
  · simpa [size, job] using HJob.cost_once_le o (.ofFn (padTo a _))

theorem length_of_law {β : HBox a o} {l} (h : l ∈ (R.law β).support) : l.length = R.width o := by
  obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  have := HJob.length_of_law hl
  cases R
  exacts [this, List.length_take_of_le ((Nat.le_add_right ..).trans_eq this.symm)]

variable [mode : HMode] [Phase] [Hosts G]

theorem WF.job (h : R.WF a o) (allow : mode.allow) : (R.job a o).WF a o := by
  cases R
  · exact Template.WellFormed.job h allow
  · simpa only [List.length_ofFn, Request.job] using HJob.wf_once o (.ofFn (padTo a _))

variable [Gates.Matrices G] [Gates.Lawful G] {E : HEnv} [Spelling.Sound G E] {V : QuantumCircuit G} (hV : V.WellFormed)

theorem law_mem (R : Request G) : (R.law (V.box hV V.blank E)).map some ∈ serving V ⊤ V.law R := by
  cases R
  · rw [law, out, PMF.map_id]
    exact QuantumCircuit.law_job_mem_spec hV _
  · exact fun _ => by rw [law, job, out, HJob.law_once, PMF.map_comp, QuantumCircuit.law_box (E := E)]; rfl

/-- The law of the answer to a well-formed request is determined. -/
theorem eq_of_mem (wf : R.WF V.inputQubits V.outputQubits) {μ} (hμ : μ ∈ serving V ⊤ V.law R) :
    μ = (R.law (V.box hV V.blank E)).map some := by
  have mem := law_mem (E := E) hV R
  obtain T | x := R
  case run => exact (hμ trivial).trans (mem trivial).symm
  refine PMF.eq_of_le fun y => ?_
  by_cases h : y ∈ (((template T).law (V.box hV V.blank E)).map some).support
  · obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    obtain ⟨z, rfl⟩ : ∃ z : Fin T.qubits → Bool, List.ofFn z = l := ⟨_, (ofFn_padTo (length_of_law hl).le).trans (by
      simp [length_of_law hl, width])⟩
    simpa only [Fin.getElem_fin, getElem_toBV] using ((mem wf (toBV z)).trans (hμ wf _).symm).le
  · exact (not_not.1 h).trans_le zero_le

theorem tries (wf : R.WF V.inputQubits V.outputQubits) (allow : mode.allow) :
    (R.job V.inputQubits V.outputQubits).Tries (.single (V.box hV V.blank E)) V.inputQubits V.outputQubits
      (R.out V.outputQubits) (R.trial V) := by
  obtain T | x := R
  · have stepwise := Template.tries (Plug.good_single (β := V.box hV V.blank E))
      (fun g ψ y h => g.act_hgates _ ψ y h) wf allow
    rwa [Plug.socket_single] at stepwise
  have once := (HJob.Runs.once (Plug.good_single (β := V.box hV V.blank E)) (padTo V.inputQubits x)).tries.map List.ofFn
  have same : (run x : Request G).trial V = _ := congrArg (fun 𝓢 : Socket V.inputQubits V.outputQubits =>
    ((𝓢.run (padTo V.inputQubits x)).trial 𝓢.zero).map List.ofFn) (Plug.socket_single hV V.blank E).symm
  exact same ▸ once.congr fun y => (ofFn_padTo_ofFn (Nat.le_add_right ..)).symm

end Request

section
variable [Enc G] {α : Type} [Enc α] {P : PolyOracleProgram} {u : ℕ} {x : α}

private theorem isQuery_template {W} {q : BitVec W} {S : Template G} (h : IsQuery q S) :
    IsQuery q (Request.template S) := by
  simp only [IsQuery, bitsOf_eq] at h ⊢
  exact h

private theorem obeys_template {W} {K : AnswerLaw W} {L : OracleClass (Request G) fun _ => List Bool} (h : Obeys K L) :
    Obeys K fun S : Template G => L (.template S) := fun t q S hq =>
  h t q (.template S) (isQuery_template hq)

/-- A program that asks for templates asks for requests. -/
theorem asks_template {L : OracleClass (Request G) fun _ => List Bool} {A : List (Template G) → Prop}
    (h : P.Asks u x (fun S => L (.template S)) A) : P.Asks u x L fun l => ∃ l', A l' ∧ l = l'.map .template :=
  fun κ input given K hK => Tape.prob_eq_one_of_imp (h κ input given K (obeys_template hK)) fun _ ⟨l, asked, hl⟩ =>
    ⟨_, List.forall₂_map_right_iff.2 (asked.imp fun _ _ => isQuery_template), l, hl, rfl⟩

theorem formed_template {L : OracleClass (Request G) fun _ => List Bool}
    (h : P.Asks u x (fun S => L (.template S)) (∀ S ∈ ·, S.WellFormed a o)) : P.Asks u x L (∀ S ∈ ·, S.WF a o) := by
  refine (asks_template h).mono (fun _ => subset_rfl) ?_
  rintro _ ⟨l, wf, rfl⟩
  exact List.forall_mem_map.2 wf

theorem outputs_template {γ : Type} [Enc γ] {L : OracleClass (Request G) fun _ => List Bool} {Φ : PMF (Option γ) → Prop}
    (h : P.Outputs u x (Obeys · fun S => L (.template S)) Φ) : P.Outputs u x (Obeys · L) Φ :=
  h.mono (fun _ => obeys_template) fun _ => id

theorem spends_template {L : OracleClass (Request G) fun _ => List Bool} {p : Request G → ℕ} {Q : ℕ}
    (h : P.Spends u x (fun S => L (.template S)) (fun S => p (.template S)) Q) : P.Spends u x L p Q := by
  refine (asks_template h).mono (fun _ => subset_rfl) ?_
  rintro _ ⟨l, le, rfl⟩
  rwa [List.map_map]

end

section
variable [Gates.Matrices G] {V : QuantumCircuit G} {α γ : Type} [Enc α] [Enc γ] {P : PolyOracleProgram}
  {u T : ℕ} {x : α} {Φ : PMF (Option γ) → Prop}

/-- The runs of the subroutine may be replaced by runs of `V`. -/
theorem Calling.implemented [Enc G] {dom sub} (h : Calling V dom sub P u x T Φ)
    (same : ∀ y, dom y → V.law y = sub y) : Calling V ⊤ V.law P u x T Φ := by
  have le R : serving V ⊤ V.law R ⊆ serving V dom sub R := by
    cases R
    exacts [subset_rfl, fun μ hμ hy => same _ hy ▸ hμ trivial]
  exact ⟨h.formed.mono le fun _ wf S mem => (wf S mem).top, PolyOracleProgram.Asks.mono h.size le fun _ => id,
    h.output.mono (fun _ obeys => obeys.mono le) fun _ => id⟩

/-- Coherent calls are calls. -/
theorem _root_.QL.Common.PolyOracleProgram.Coherent.calling [Enc G] {Q} (h : P.Coherent u x V Q T Φ G) :
    Calling V ⊤ V.law P u x T Φ :=
  ⟨formed_template (h.runs.calls.mono (fun _ => subset_rfl) fun _ => And.right), spends_template h.size,
    outputs_template h.runs.output⟩

variable [Spelling G] [mode : HMode] [Phase] [Gates.Lawful G] {E : HEnv} (hV : V.WellFormed)

/-- Coins are tossed, and the jobs for the requests are run. -/
@[expose] def runner (job : Request G → HJob) (o : ℕ) : Server (runSig G) :=
  ⟨Sum.elim (fun n => .ofJob (coinJob n)) job, Sum.rec (fun _ l i => l.getD i false) (Request.out o)⟩

theorem spells_generating {α : Type} {t : Alg (runSig G) α} {T : Alg holeSig α}
    (serves : (runner (Request.job V.inputQubits V.outputQubits) V.outputQubits).Serves V.inputQubits V.outputQubits
      (.single (V.box hV V.blank E)) (Sum.rec Trial.coins (Request.trial V)) t T) :
    Universal.Spells (.single (V.box hV V.blank E)) V.inputQubits V.outputQubits (generating V t) T False := by
  rintro _ (rfl | ⟨⟨⟩, -⟩)
  exact serves.spellsAt (s := ⟨_, t, _⟩) (β := V.box hV V.blank E) (fun x => by simp [Plug.widen_self]) (k := false)
    ⟨rfl, fun _ => rfl⟩ rfl

variable [Spelling.Sound G E] [Hosts G]
include hV E

theorem total_serving : (serving V ⊤ V.law).Total := ⟨fun R => ⟨_, R.law_mem (E := E) hV⟩⟩

end

/-! ## Time -/

variable [Enc G]

section
variable {Γ : Ctx} {a o : Γ.ι → ℕ} {R : Γ.ι → Request G}

private theorem poly_view (h : Poly Γ R) : Poly Γ fun i => (R i).view := by
  refine ((h.enc.val_hd.eq (.const (enc [true]))).ite' ((Poly.const (nil ⫶ nil)).val_cons h.enc.val_tl)
    ((Poly.const nil).val_cons h.enc)).of_enc fun i => ?_
  obtain T | x := R i
  exacts [congrArg enc (ite_eq_right (Request.hd_enc_ne T)), congrArg enc (ite_eq_left rfl)]

/-- A function of a request is computed by cases. -/
theorem poly_request_cases {β : Γ.ι → Type} [∀ i, Enc (β i)] {f : ∀ i, Request G → β i} (h : Poly Γ R)
    (template : Poly (Γ.ext (fun _ => Template G) fun i T => R i = .template T) fun p => f p.1 (.template p.2.1))
    (run : Poly (Γ.all fun _ => List Bool) fun p => f p.1 (.run p.2.1)) : Poly Γ fun i => f i (R i) := by
  refine (Poly.sum_elim (f := fun i T => f i (.template T)) (g := fun i x => f i (.run x)) (poly_view h)
    (template.extMono fun i T e => ?_) run.ofAll).congr
      fun i => by cases R i <;> rfl
  revert e
  obtain _ | _ := R i <;> rintro ⟨⟩
  rfl

theorem poly_request_wf (ha : Poly Γ a) (ho : Poly Γ o) (h : Poly Γ R) : Poly Γ fun i => (R i).WF (a i) (o i) :=
  poly_request_cases (f := fun i R => R.WF (a i) (o i)) h (poly_template_wf ha.weaken ho.weaken .var) .true

theorem poly_request_size (h : Poly Γ R) : Poly Γ fun i => (R i).size :=
  poly_request_cases (f := fun _ R => R.size) h (poly_template_size .var) (.const 1)

theorem polyU_request_width (ho : PolyU Γ o) (h : Poly Γ R) : PolyU Γ fun i => (R i).width (o i) :=
  poly_request_cases (f := fun i R => UnaryNumber.mk (R.width (o i))) h (polyU_template_w .var) ho.weaken

theorem poly_request_out {l : Γ.ι → List Bool} (ho : PolyU Γ o) (h : Poly Γ R) (hl : Poly Γ l) :
    Poly Γ fun i => (R i).out (o i) (l i) :=
  poly_request_cases (f := fun i R => R.out (o i) (l i)) h hl.weaken (.list_take_un ho.weaken hl.weaken)

theorem poly_request_calls (h : Poly Γ R) : Poly Γ fun i => (R i).directions.length :=
  poly_request_cases (f := fun _ R => R.directions.length) h
    ((poly_template_calls .var).congr fun _ => (length_directions _).symm) (.const 1)

theorem poly_request_directions (calls : PBd Γ fun i => (R i).directions.length) (h : Poly Γ R) :
    Poly Γ fun i => (R i).directions :=
  poly_request_cases (f := fun _ R => R.directions) h (poly_template_directions .var (calls.weaken.of_le fun p =>
    (length_directions _).ge.trans (congrArg (·.directions.length) p.2.2).ge)) (.const [false])

theorem poly_request_job [Spelling G] [Spelling.Polys G] (hs : PBd Γ fun i => (R i).size) (ha : PolyU Γ a)
    (ho : PolyU Γ o) (h : Poly Γ R) : Poly Γ fun i => (R i).job (a i) (o i) :=
  poly_request_cases (f := fun i R => R.job (a i) (o i)) h
    (poly_template_job .var (hs.weaken.of_le fun p => (congrArg Request.size p.2.2).ge))
    (ho.weaken.hjob_once (.list_pad ha.weaken .var (.const false)))

end

/-- What an interpreter has to know of the jobs by which it carries out requests. -/
structure Request.Jobs [HMode] [Phase] (job : ℕ → ℕ → Request G → HJob) : Prop where
  flags (a o : ℕ) (R : Request G) : (job a o R).gates.flags = R.directions
  cost {a o : ℕ} {R : Request G} : R.WF a o → (job a o R).cost ≤ R.size * (4 * (a + o) + 2)
  wf {a o : ℕ} {R : Request G} : R.WF a o → (job a o R).WF a o
  short (a o : ℕ) (R : Request G) (l : List Bool) : l.length = (job a o R).w → (R.out o l).length ≤ R.width o
  poly {Γ : Ctx} {a o : Γ.ι → ℕ} {R : Γ.ι → Request G} : (PBd Γ fun i => (R i).size) → PolyU Γ a → PolyU Γ o →
    Poly Γ R → Poly Γ fun i => job (a i) (o i) (R i)

theorem Request.jobs [HMode] [Phase] [Spelling G] [Spelling.Polys G] [Hosts G] (allow : HMode.allow) :
    Jobs (G := G) job :=
  ⟨fun _ _ => flags_job, cost_job_le, (·.job allow),
    fun | _, _, template _, _ => Eq.le | _, _, run _, _ => fun _ => List.length_take_le .., poly_request_job⟩

/-- The encodings of requests are recognized. -/
private theorem reads_request [Enc.Injective G] [Gates.Readable G] {Γ : Ctx} : Reads Γ fun _ => Request G := by
  have run := (Reads.bool.list.prod Reads.bool.list).test (Γ := Γ) (P := fun _ x => x.1 = [true])
    (Poly.var.fst.eq (.const _))
  refine ⟨inferInstance, ((reads_template (G := G)).mem.or run).congr_iff fun p => ⟨?_, ?_⟩⟩
  · rintro (⟨T, e, -⟩ | ⟨⟨_, x⟩, e, rfl⟩)
    exacts [⟨.template T, e, trivial⟩, ⟨.run x, e, trivial⟩]
  · rintro ⟨T | x, e, -⟩
    exacts [.inl ⟨T, e, trivial⟩, .inr ⟨_, e, rfl⟩]

/-- A tree that encodes no request is read as the empty template. -/
noncomputable instance [Enc.Injective G] : Dec (Request G) := decOr (.template ⟨0, 0, []⟩)

theorem polyDec_request [Enc.Injective G] [Gates.Readable G] {Γ : Ctx} : PolyDec Γ fun _ => Request G :=
  polyDec_decOr reads_request ((Poly.const (⟨0, 0, []⟩ : Template)).of_enc fun _ => rfl)

end QL.P03

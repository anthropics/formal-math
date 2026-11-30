/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Trusted.Template
public import QL.Quantum.Texts.Jobs.Close
import QL.Quantum.Listing.Read.Kinds
public import QL.Quantum.Texts.Calls.Given

/-! # From algorithms with coherent calls to programs of the trusted machine -/

public section

namespace QL

open Crypto Alg Common QL.BinaryTree

section Closing

variable {a o : ℕ} {G' : Type} [Gates G'] [Spelling G']

/-- The job is handed to the oracle as a trusted template. -/
@[expose] def Hole.trusted (J : HJob) (G' : Type := Crypto.Gate) [Gates G'] [Spelling G'] :
    Alg (Ask (Template G') fun _ => List Bool) (List Bool) :=
  (Common.query (J.template G')).bind fun l => .pure (.ofFn (padTo J.w (l.getD [])))

theorem sure_trusted {ans} (J : HJob) : (Hole.trusted J G').Sure ans (holeAns J) :=
  fun _ ⟨_, _, e⟩ => e ▸ List.length_ofFn

private theorem spec_eq {T : Template G'} {β : HBox a o} {μ : PMF (Option (List Bool))}
    (hμ : ∀ y : BitVec T.qubits, μ (some (List.ofFn fun i : Fin T.qubits => y[i])) =
      T.job.law β (List.ofFn fun i : Fin T.qubits => y[i])) :
    μ = (T.job.law β).map some := by
  refine PMF.eq_of_le fun o => ?_
  by_cases e : (T.job.law β).map some o = 0
  · simp [e]
  obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
  obtain ⟨x, rfl⟩ := List.exists_ofFn (HJob.length_of_law hl)
  obtain ⟨y, rfl⟩ := (bitsEquiv T.qubits).surjective x
  exact (PMF.map_apply_of_injective _ (Option.some_injective _) _).trans_le (hμ y).ge

section
variable [HMode] [Phase]

/-- The oracle `S` answers the templates of well-formed jobs as the box does. -/
@[expose] def HBox.Answers (β : HBox a o) (S : OracleClass (Template G') fun _ => List Bool) : Prop :=
  β.Single ∧ ∀ J : HJob, J.WF a o → ∀ μ ∈ S (J.template G'), ∀ y : BitVec (J.template G').qubits,
    μ (some (List.ofFn fun i : Fin (J.template G').qubits => y[i])) =
      (J.template G').job.law β (List.ofFn fun i : Fin (J.template G').qubits => y[i])

variable [Hosts G'] [Gates.Matrices G'] {E : HEnv} [Spelling.Sound G' E]

theorem answers_box {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] {C : QuantumCircuit G}
    (hC : C.WellFormed) : (C.box hC C.blank E).Answers (C.spec G') :=
  ⟨fun _ => rfl, fun _ h _ hμ y => (hμ h.template y).trans (Template.law_job hC h.template y).symm⟩

theorem Common.QuantumCircuit.law_job_mem_spec {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G]
    {C : QuantumCircuit G} (hC : C.WellFormed) (T : Template G') :
    (T.job.law (C.box hC C.blank E)).map some ∈ (C.spec G') T :=
  fun h y => (PMF.map_apply_of_injective _ (Option.some_injective _) _).trans (Template.law_job hC h y)

theorem Common.QuantumCircuit.eq_of_mem_spec {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G]
    {C : QuantumCircuit G} (hC : C.WellFormed) {T : Template G'}
    (h : T.WellFormed C.inputQubits C.outputQubits) {μ} (hμ : μ ∈ C.spec G' T) :
    μ = (T.job.law (C.box hC C.blank E)).map some := spec_eq fun y => (hμ h y).trans (Template.law_job hC h y).symm

theorem refines_trusted [Enc G'] {β : HBox a o} {S : OracleClass (Template G') fun _ => List Bool} (env : β.env = E)
    (hS : β.Answers S) :
    StandsFor (askAns fun T : Template G' => T.qubits * 2 + 1) (askLaws (fun T : Template G' => T.qubits * 2 + 1) S)
      (Hole.trusted · G') holeAns (holeLaws β) (HJob.WF a o) := by
  refine ⟨holeAns_of_laws, sure_trusted, fun J wf f => (Laws.fn_le (S := Ask (Template G') fun _ => List Bool)
    (q := .inr (J.template G')) (x := ∑' l, J.law β l * f l) ?_).trans
    (Laws.le_fn (L := holeLaws _) (p := 0) rfl)⟩
  rintro _ ⟨μ, hμ, rfl⟩
  replace hμ := spec_eq (hS.2 J wf μ hμ)
  have law : μ.map (fun l => (l.getD []).take J.w) = J.law β := by
    rw [hμ, PMF.map_comp, ← HJob.law_template (G := G') wf env hS.1]; rfl
  have e : μ.map (clip ((J.template G').qubits * 2 + 1)) = μ := by
    rw [hμ, Template.job, HJob.law, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun p => ?_)
    exact clip_eq_some.2 ⟨rfl, (leafCount_bits_le _).trans (by simp [mul_comm])⟩
  rw [← HJob.map_padTo (J := J) (μ := μ.map fun o : Option (List Bool) => o.getD []) ((PMF.map_comp ..).trans law),
    PMF.map_comp]
  exact ((congrArg (fun ν : PMF (Option (List Bool)) => ∑' o, ν o * f (.ofFn (padTo J.w (o.getD [])))) e).trans
    (PMF.tsum_map_mul ..).symm).le

end

theorem Common.QuantumCircuit.total_spec {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] {C : QuantumCircuit G}
    (hC : C.WellFormed) (G' : Type := Crypto.Gate) [Gates G'] [Gates.Matrices G'] [Spelling G']
    {E : HEnv} [Spelling.Sound G' E] [HMode] [Phase] [Hosts G'] : (C.spec G').Total :=
  ⟨fun T => ⟨_, law_job_mem_spec hC T⟩⟩

theorem spends_trusted {γ : Type} {t : Alg holeSig γ} {ans : AllowedAnswers (Ask (Template G') fun _ => List Bool)}
    (p : Template G' → ℕ) : (t.subst (Hole.trusted · G')).wp ((Laws.on ans).fn (Sum.elim 0 fun y => p y)) 0 0 ≤
      t.total holeAns fun J => p (J.template G') := by
  refine le_trans (le_of_eq ?_)
    (total_subst_le (ans' := ans) (p' := Sum.elim (fun _ => 0) p) (fun J _ => sure_trusted J) fun J _ =>
    (total_bind_le (total_ask_le _) fun _ _ => (total_pure _).le).trans (add_zero _).le)
  congr 2; ext (_ | _) <;> simp

theorem total_size_template_le {γ : Type} {t : Alg holeSig γ} :
    (t.total holeAns fun J => (J.template G').size) ≤ 3 * t.total holeAns HJob.cost :=
  wp_price_le_mul (by simp) fun (J : HJob) _ => mod_cast HJob.size_template_le

/-- The program of the text that hands over templates, with an oracle that answers as a box does. -/
theorem Common.Carries.runs_trusted [HMode] [Phase] [Hosts G'] [Gates.Matrices G'] {E : HEnv} [Spelling.Sound G' E]
    [Enc G'] {α γ : Type} [Enc α] [Enc γ] {P : PolyOracleProgram} {u : ℕ} {x : α} {t : Alg holeSig (Option γ)}
    (h : Carries P u x (fun T => T.qubits * 2 + 1) (t.subst (Hole.trusted · G'))) (wf : t.Asks holeAns (HJob.WF a o))
    {β : HBox a o} {S : OracleClass (Template G') fun _ => List Bool} [S.Total] (env : β.env = E) (hS : β.Answers S) {Φ}
    (hΦ : ∀ μ, Below t (holeLaws β) μ → Φ μ) {ok : Template G' → Prop}
    (hok : ∀ J : HJob, t.Asked holeAns J → J.WF a o → ok (J.template G')) : P.Runs u x S ok ⊤ Φ :=
  h.runs _ _ _ _ (.subst sure_trusted (fun J hJ => hok J hJ (wf J hJ)) fun _ hJ => .bind (.ask hJ) fun _ _ => .pure)
    (by simp) fun μ hμ => hΦ μ fun f => (hμ f).trans ((refines_trusted env hS).wp_subst wf f)

variable {ι : Type} {u a o N c : ι → ℕ} {α γ : ι → Type} [∀ i, Enc (α i)]
  [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)]
  {x : ∀ i, α i} {t : ∀ i, Alg holeSig (Option (γ i))}

theorem HFast.fast [Enc G'] [Spelling.Polys G'] [HMode] [Phase] {Γ : Ctx} {a o N c : Γ.ι → ℕ} {γ : Γ.ι → Type}
    [∀ i, Enc (γ i)] {t : ∀ i, Alg holeSig (γ i)} (h : HFast Γ a o N c t) :
    Fast Γ (fun _ (T : Template G') => T.qubits * 2 + 1) fun i => (t i).subst (Hole.trusted · G') := by
  have hJ : Poly (Γ.query (fun _ => holeSig) fun i J => (t i).Asked holeAns J) fun p => (p.2.1 : HJob) := .var
  refine ⟨h.brisk.subst (.bind (.ask ((PolyT.const _).cons hJ.hjob_template)
    (.of_le ((((polyU_template_w hJ.hjob_template).bd.mul (.const 2)).add (.const 1)).add (.const 2)) ?_))
    (.pure (.list_pad (HJob.polyU_w hJ).weaken (Poly.var.option_getD .nil) (.const false))))
    (fun _ J _ => sure_trusted J) fun _ _ => trivial,
    ((polyU_template_w .var).un_mul (.const (UnaryNumber.mk 2))).un_succ, PolyDec.list .bool⟩
  rintro _ (_ | l) h
  exacts [Nat.le_add_left .., (add_comm ..).le.trans (Nat.add_le_add_right (h l rfl) 2)]

/-- The closing theorems, for any oracle that answers as a box does. -/
theorem HFast.exists_runs [HMode] [Phase] (h : HFast (told u x) a o N c t) (G' : Type := Crypto.Gate) [Gates G']
    [Gates.Matrices G'] [Enc G'] [Spelling G'] {E : HEnv} [Spelling.Sound G' E] [Spelling.Polys G'] [Hosts G'] :
    ∃ᵈ s : Made, ∀ i, Carries s.oalg (u i) (x i) (fun T => T.qubits * 2 + 1) ((t i).subst (Hole.trusted · G')) ∧
      ∀ a' o' (β : HBox a' o') (S : OracleClass (Template G') fun _ => List Bool) (_ : a i = a')
      (_ : o i = o') (_ : β.env = E) (_ : β.Answers S) (_ : S.Total),
      (∀ R : ℕ, (t i).total holeAns HJob.r ≤ R → s.oalg.Spends (u i) (x i) S Template.registerCount R) ∧
      s.oalg.Spends (u i) (x i) S Template.calls (c i) ∧
      (∀ T : ℕ, 3 * (t i).total holeAns HJob.cost ≤ T → s.oalg.Spends (u i) (x i) S Template.size T) ∧
      ∀ Φ, (∀ μ, Below (t i) (holeLaws β) μ → Φ μ) → ∀ ok : Template G' → Prop,
        (∀ J : HJob, (t i).Asked holeAns J → J.WF a' o' → ok (J.template G')) →
          s.oalg.Runs (u i) (x i) S ok ⊤ Φ := by
  obtain ⟨s, H⟩ := (h.fast (G' := G')).exists_oalg
  exact ⟨s, fun i => ⟨H i, fun a' o' β S ha ho env hS _ =>
    ⟨fun R hR => (H i).spends _ _ _ ((spends_trusted _).trans (by simpa only [HJob.r_template] using hR)),
    (H i).spends _ _ _ ((spends_trusted _).trans (by simpa only [HJob.calls_template] using h.calls i)),
    fun T hT => (H i).spends _ _ _ ((spends_trusted _).trans (total_size_template_le.trans hT)),
    fun _ hΦ _ => (H i).runs_trusted (ha ▸ ho ▸ h.wf i) env hS hΦ⟩⟩⟩

omit [∀ i, Enc.Injective (γ i)] in
theorem HFast.exists_cost_le [HMode] [Phase] (h : HFast (told u x) a o N c t) :
    ∃ᵈ e : ℕ, ∀ i, 3 * (t i).total holeAns HJob.cost ≤ (N i * (leafCount (x i) + u i + 2) ^ e : ℕ) := by
  obtain ⟨m, hm, cost⟩ := h.cost
  obtain ⟨e, -, he⟩ := ((PBd.const 3).mul hm).exists_le_base 0
  refine ⟨e, fun i => ?_⟩
  have bound : 3 * m i ≤ (leafCount (x i) + u i + 2) ^ e := by
    have pos : 0 < leafCount (x i) := size_pos _
    refine he i _ (by omega) ?_
    change (ofUnary (u i) ⫶ enc (x i)).size < _
    rw [size_cons, size_ofUnary, leafCount]; omega
  refine (mul_le_mul_right (cost i) 3).trans ?_
  exact_mod_cast (mul_left_comm ..).le.trans (Nat.mul_le_mul_left _ bound)

section
variable [HMode] [Phase] (h : HFast (told u x) a o N c t) (G' : Type := Crypto.Gate) [Gates G'] [Gates.Matrices G']
  [Enc G'] [Spelling G'] {E : HEnv} [Spelling.Sound G' E] [Spelling.Polys G'] [Hosts G']
include h

/-- The closing in the model of the papers: a classical program that is not given the circuit generates templates. -/
theorem HFast.exists_generates : ∃ᵈ (s : Made) (e : ℕ), ∀ i,
    s.oalg.Executes (u i) (x i) (fun T => T.qubits * 2 + 1) ((t i).subst (Hole.trusted · G')) ∧
    ∀ {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] (C : QuantumCircuit G) (hC : C.WellFormed)
    (_ : a i = C.inputQubits)
      (_ : o i = C.outputQubits) Φ, (∀ μ, Below (t i) (holeLaws (C.box hC C.blank E)) μ → Φ μ) →
        s.oalg.Coherent (u i) (x i) C (c i) (N i * (leafCount (x i) + u i + 2) ^ e) Φ G' :=
  have ⟨s, H⟩ := h.exists_runs G'
  have ⟨e, he⟩ := h.exists_cost_le
  ⟨s, e, fun i => ⟨(H i).1.executes, fun _ hC ha ho Φ hΦ =>
    have ⟨_, calls, size, runs⟩ := (H i).2 _ _ _ _ ha ho rfl (answers_box hC) (QuantumCircuit.total_spec hC G')
    ⟨runs Φ hΦ _ fun _ _ h => h.template, calls, size _ (he i)⟩⟩⟩

end

/-- The closing on the quantum machine: the program is given the circuit, as a part of `x`. -/
theorem HFast.exists_given [HMode] {C : ι → QuantumCircuit}
    (h : HFast (told u x) (fun i => (C i).inputQubits) (fun i => (C i).outputQubits) N c t)
    (hN : PBd (told u x) N) (hC : Poly (told u x) C) (wf : ∀ i, (C i).WellFormed) : ∃ᵈ s : MadeQ, ∀ i,
    (∀ Φ, (∀ μ, Below (t i) (holeLaws ((C i).box (wf i) (C i).blank)) μ → Φ μ) → s.qalg.Returns (u i) (x i) Φ) ∧
      s.qalg.Behaves (u i) (x i) (((t i).subst (Hole.given (C i))).Shown jobDisplay) :=
  have ⟨brisk, formed⟩ := h.prompt hN hC wf
  have ⟨s, H⟩ := Common.exists_behaves (.of_any brisk) fun i => (formed i).occurs
  ⟨s, fun i => ⟨fun Φ hΦ => (H i).1 Φ fun μ hμ =>
    hΦ μ fun f => (hμ f).trans ((StandsFor.hole_given (wf i)).wp_subst (h.wf i) f), (H i).2⟩⟩

end Closing

end QL

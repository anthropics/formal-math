/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Read.Requests
public import QL.Quantum.Listing.Units.Stepwise
public import QL.Quantum.Texts.Calls.Serves
import QL.Quantum.Uniform.Calls.QTrial
public import QL.Given.Programs.Stopped
import QL.Given.Programs.Clock
import QL.Run.Texts.Hosted
import QL.Quantum.Listing.Read.Kinds
public import QL.Quantum.Texts.Gates.Kit
public import QL.Quantum.Listing.Written.Fresh
public import QL.Quantum.Uniform.Template.Stg
public import QL.Text.Alg.Hosted.Budget

/-! # The program of an algorithm with coherent calls is run inside another algorithm and stopped at its time bound -/

public section

namespace QL

open Alg Common Machine

/-! ## A text that is stopped when its calls have cost too much -/

section
variable {S : Interface} {α : Type} {price : S.Query → ℕ} {N : ℕ} {t : Alg S (Option α)} {ans : AllowedAnswers S}

/-- The call is made if it can be paid. -/
private abbrev cashier (price : S.Query → ℕ) : Host S S ℕ := fun q left => tick.bind fun _ =>
  (note (enc left)).bind fun _ => if left < price q then .pure none else
    (ask q).bind fun y => .pure (some (y, left - price q))

private theorem serves_cashier {β : Type} {t : Alg S β} : Serves ans t ans (cashier price) (· ≤ N) := by
  rintro q left - le _ ⟨_, -, _, -, out⟩ r rfl
  split_ifs at out
  · cases out
  · obtain ⟨y, answer, ⟨⟩⟩ := out
    exact ⟨answer, (Nat.sub_le ..).trans le⟩

/-- The stopped text makes only calls of the text, each of price at most `N`. -/
theorem Alg.asks_paying : (t.paying price N).Asks ans fun q => price q ≤ N ∧ t.Asked ans q := by
  refine .bind (asks_hosted serves_cashier le_rfl fun q left asked le => .bind (fun _ h => (not_asked_tick h).elim)
    fun _ _ => .bind nofun fun _ _ => ?_) fun _ _ => .pure
  split_ifs with short
  exacts [.pure, .bind (.ask ⟨(not_lt.1 short).trans le, asked⟩) fun _ _ => .pure]

/-- The stopped text spends no more than the text. -/
theorem Alg.cost_paying_le {L : Laws S} {p} : (t.paying price N).wp (L.fn p) 0 0 ≤ t.wp (L.fn p) 0 0 := by
  refine wp_hosted_le (serves_cashier (N := N)) le_rfl (L.good p) (L.good_top p) (fun _ _ _ _ => le_rfl)
    fun q left k _ _ => ?_
  by_cases short : left < price q <;> simp [wp_tick, short]

/-- A text whose calls cost at most `N` is not stopped. -/
theorem Alg.wp_paying_le {E : Fn S} (hE : E.Good ans) (total : t.total ans price ≤ N) (f) :
    (t.paying price N).wp E 0 f ≤ t.wp E 0 f := by
  refine wp_hosted_paid (h := cashier price) hE (fun q n g paid => wp_tick_le.trans ?_) total fun _ _ _ => le_rfl
  rw [zero_add, wp_bind, wp_note, ite_eq_right paid.not_gt]
  rfl

end

/-- The bookkeeping of the prices takes polynomial time. -/
theorem Brisk.paying {Γ : Ctx} {I γ : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i, Enc.Injective (I i)]
    [∀ i x, Enc (O i x)] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] {bd price : ∀ i, I i → ℕ} {N : Γ.ι → ℕ}
    {t : ∀ i, Alg (Ask (I i) (O i)) (Option (γ i))} (h : Brisk Γ (fun i => askAns (bd i)) t)
    (hb : PBd (Γ.all I) fun p => bd p.1 p.2.1) (hN : Poly Γ N) (hp : Poly (Γ.all I) fun p => price p.1 p.2.1) :
    Brisk Γ (fun i => askAns (bd i)) fun i => (t i).paying (Sum.elim 0 (price i)) (N i) := by
  let asked i := (t i).Asked (askAns (bd i))
  let Δ := Γ.query (fun i => Ask (I i) (O i)) asked
  have call : Brisk Δ (fun p => askAns (bd p.1)) fun p => .ask p.2.1 :=
    .query_cases (S := fun _ => coinSig) (S' := fun i => askSig (I i) (O i)) (T := fun i => Ask (I i) (O i))
      (h := fun _ => .ask) (ans := fun i => askAns (bd i)) (P := asked) (QuickCoins.query quick_ask)
      (feas_query .var (hb.le Ctx.Le.refl.all))
  have query : Poly Δ fun p => Sum.map UnaryNumber.mk id p.2.1 :=
    (@Poly.var _ _ (fun _ => ⟨InterfaceCode.q⟩) _).of_enc (by rintro ⟨_, _ | _, _⟩ <;> rfl)
  have up : Δ.Le Γ (·.1) := @Ctx.Le.ext _ _ _ (fun _ => ⟨InterfaceCode.q⟩) _ _ .refl
  let fee (p : Δ.ι) : ℕ := Sum.elim 0 (price p.1) p.2.1
  have cost : Poly Δ fee :=
    (Poly.sum_elim (Γ := Δ) (f := fun _ _ => 0) (g := fun p => price p.1) query (.const 0)
      (hp.le up.all)).congr (by rintro ⟨_, _ | _, _⟩ <;> rfl)
  let Θ := Δ.ext (fun _ => ℕ) fun p left => left ≤ N p.1
  have left : Poly Θ (·.2.1) := .var
  have tested : Feas Θ (fun p => askAns (bd p.1.1)) fun p => if p.2.1 < fee p.1 then .pure none else
      (ask p.1.2.1).bind fun y => .pure (some (y, p.2.1 - fee p.1)) := by
    let Ξ := Θ.ext (fun _ => ℕ) fun p c => c = fee p.1
    have due : Poly Ξ (·.2.1) := .var
    have paid : Feas Ξ (fun p => askAns (bd p.1.1.1)) fun p => (ask p.1.1.2.1).bind fun y =>
        .pure (some (y, p.1.2.1 - p.2.1)) :=
      call.feas.weaken.weaken.bind (.pure (Poly.var.mk (left.weaken.nat_sub due).weaken).some)
    have once : Feas Ξ (fun p => askAns (bd p.1.1.1)) fun p => if p.1.2.1 < p.2.1 then .pure none else
        (ask p.1.1.2.1).bind fun y => .pure (some (y, p.1.2.1 - p.2.1)) :=
      .ite (left.weaken.nat_lt due) (.pure .none) paid.weakenSub
    exact once.le (φ := fun p => ⟨p, fee p.1, rfl⟩) (Ctx.Le.refl.cut cost.weaken _)
  refine .bind (h.hosted (I := fun i => (· ≤ N i)) (T := fun _ => 2) (fun _ => serves_cashier)
    (fun _ => le_rfl) hN ((PBd.const 2).mul hN.leafCount) (fun i q n asked le => (serves_cashier q n asked le).mono
      fun _ h r e => le_add_left (leafCount_nat_mono (h r e).2))
    (by poly) (fun _ _ _ => trivial) (.const 2) fun i q n _ _ => wp_tick_le.trans ?_)
    (.pure (Poly.var.option_bind Poly.var.fst))
  rw [wp_bind, wp_note, Nat.cast_two, ← one_add_one_eq_two]
  split_ifs
  exacts [add_le_add_right zero_le _, add_le_add_right (events_ask ..) _]

/-! ## The program that generates the templates -/

namespace P03

variable (H : Type) [Gates H]

variable {H} in
/-- The size of the outcome of a template. -/
abbrev outcomeBd (T : Template H) : ℕ := T.qubits * 2 + 1

/-- Coins, and runs of templates over `H`. -/
abbrev templateSig : Interface := Ask (Template H) fun _ => List Bool

/-- Templates over `H` are run as jobs, among boxes that carry out the gates of `H` as `E` says. -/
class Hosting [Gates.Matrices H] [Spelling H] (E : outParam HEnv) [mode : HMode] [Phase] [Among] : Prop where
  /-- Jobs may test and exchange hidden registers. -/
  allow : mode.allow
  /-- The meaning `E` of the foreign gates is admitted. -/
  env : Among.ok E
  /-- Admitted boxes carry out the gates of `H`. -/
  knows {a o} (β : HBox a o) : Among.ok β.env → β.Knows H
  /-- Admitted meanings agree with `E` on the foreign gates that jobs may contain. -/
  agree {E'} : Among.ok E' → ∀ f, mode.ext f → E.V f = E'.V f

/-- The gates of the machine: there are no foreign gates. -/
instance : @Hosting Crypto.Gate _ _ _ .trivial .all .all .any :=
  @Hosting.mk _ _ _ _ _ .all .all .any trivial trivial
    (fun β _ _ _ g ψ y h => by simpa [circuitOperator] using applies_native β [g] ψ y h) fun _ => nofun

/-- The gates of `H` are the foreign gates, with their own meaning. -/
theorem hosting_over [Gates.Matrices H] [Gates.Lawful H] [Enc H] [Letters H] [Gates.Equipped H] :
    @Hosting H _ _ _ (Letters.env H) (HMode.all.gates H) .none (.only (Letters.env H)) :=
  @Hosting.mk _ _ _ _ _ (HMode.all.gates H) .none (.only _) trivial rfl
    (fun β env _ _ g ψ y h => g.act_hgates β ψ y h env) fun env _ _ => env ▸ rfl

variable [Enc H] {α γ : Type} [Enc α] [Enc γ] {a o u N c : ℕ} {x : α} {t : Alg holeSig (Option γ)}

noncomputable instance [Enc.Injective H] : Dec (Template H) := decOr ⟨0, 0, []⟩

variable (γ) in
/-- The program, stopped at the bound for its steps. -/
noncomputable abbrev timed (P : PolyOracleProgram) (u : ℕ) (x : α) : Alg (templateSig H) (Option γ) := P.clocked _ γ u x

variable (γ) in
/-- The program with both clocks. -/
noncomputable abbrev stopped (P : PolyOracleProgram) (u : ℕ) (x : α) (N : ℕ) : Alg (templateSig H) (Option γ) :=
  (timed H γ P u x).paying (Sum.elim 0 Template.size) N

variable [Spelling H]

variable (γ) in
/-- The jobs of its templates are run. -/
@[expose] noncomputable def controlled (P : PolyOracleProgram) (u : ℕ) (x : α) (N : ℕ) : Alg holeSig (Option γ) :=
  (stopped H γ P u x N).via outcomeBd fun T => T.job.run some

variable [HMode] [Phase]

/-- The program writes the jobs of `t` as templates, of size at most `N` in all and with at most `c` calls. -/
structure Controls (κ : Guest) (u : ℕ) (x : α) (a o N c : ℕ) (t : Alg holeSig (Option γ)) : Prop where
  plays : κ.Plays u x outcomeBd (t.subst (Hole.trusted · H))
  wf : t.Asks holeAns (HJob.WF a o)
  size : 3 * t.total holeAns HJob.cost ≤ N
  calls : t.total holeAns HJob.calls ≤ c

/-- A fast text with jobs has a program that writes them as templates. -/
theorem exists_controls [Enc.Injective H] [Spelling.Polys H] {ι : Type} {a o N c : ι → ℕ} {α γ : ι → Type}
    [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] {x : ∀ i, α i} {t : ∀ i, Alg holeSig (Option (γ i))}
    (h : HFast (told 0 x) a o N c t) : ∃ᵈ (κ : Guest) (e : ℕ), ∀ i,
      Controls H κ 0 (x i) (a i) (o i) (N i * (bitSize (x i) + 2) ^ e) (c i) (t i) :=
  have ⟨κ, plays⟩ := h.fast.exists_guest
  have ⟨e, size⟩ := h.exists_cost_le
  ⟨κ, e, fun i => ⟨plays i, h.wf i, (size i).trans (Nat.cast_le.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right (leafCount_le_length_bitsOf _) 2) e))), h.calls i⟩⟩

variable {H} [Gates.Matrices H] [Hosts H] {E : HEnv} [Spelling.Sound H E]

namespace Controls

variable [Enc.Injective H] [Enc.Injective γ] {κ : Guest} (h : Controls H κ u x a o N c t)
include h

omit [Gates.Matrices H] [Hosts H] in
private theorem asked {ans} {T : Template H} (asked : (stopped H γ κ.s.oalg u x N).Asked ans (Sum.inr T)) :
    T.WellFormed a o ∧ T.size ≤ N :=
  have written : (t.subst (Hole.trusted · H)).Asks (askAns outcomeBd) (Sum.elim ⊤ (·.WellFormed a o)) :=
    .subst sure_trusted h.wf fun _ wf => .bind (.ask wf.template) fun _ _ => .pure
  ⟨h.plays.carries.echoes.asks_all written _ (asks_paying _ asked).2, (asks_paying _ asked).1⟩

omit [Gates.Matrices H] [Hosts H] in
private theorem total_le (p : Template H → ℕ) : (timed H γ κ.s.oalg u x).total (askAns outcomeBd) (Sum.elim 0 p) ≤
    t.total holeAns fun J => p (J.template H) := by
  refine le_trans (le_of_eq ?_) ((h.plays.carries.echoes.wp_on (ans' := askAns outcomeBd) (fun _ _ => trivial)
    (fun _ _ _ => id) (fun _ _ => id) (fun T => p T) 0).trans (spends_trusted p))
  unfold total
  congr 2
  ext (_ | _) <;> simp

omit h [Enc.Injective H] [Enc.Injective γ] in
/-- The program on its own: at most `c` coherent calls to `C`, in templates of size at most `N` in all. -/
theorem coherent {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] {C : Common.QuantumCircuit G}
    (h : Controls H κ u x C.inputQubits C.outputQubits N c t) (wf : C.WellFormed)
    {Φ} (hΦ : ∀ μ, Below t (holeLaws (C.box wf C.blank E)) μ → Φ μ) :
    κ.s.oalg.Coherent u x C c N Φ H :=
  have := Common.QuantumCircuit.total_spec wf H
  ⟨h.plays.carries.runs_trusted h.wf rfl (answers_box wf) hΦ fun _ _ => HJob.WF.template,
    h.plays.carries.spends _ _ _ ((spends_trusted _).trans (by simpa only [HJob.calls_template] using h.calls)),
    h.plays.carries.spends _ _ _ ((spends_trusted _).trans (total_size_template_le.trans h.size))⟩

variable [Among] [hosting : Hosting H E]
include hosting

omit [Spelling.Sound H E] in
/-- The jobs follow the printed text that runs the program with its clocks. -/
theorem follows [Gates.Lawful H] : Follows a o (.clocked γ κ.s.oalg u x N H) (controlled H γ κ.s.oalg u x N) := by
  intro 𝓑 ready
  let V : Server (templateSig H) := ⟨Sum.elim (fun n => .ofJob (coinJob n)) Template.job,
    Sum.rec (fun _ l i => l.getD i false) fun T l => clip (outcomeBd T) (some l)⟩
  refine ⟨_, V, rfl, .subst (t := stopped H γ κ.s.oalg u x N) (H := serve _ _) (ans := ⊤) (fun _ _ _ => trivial) ?_⟩
  rintro (n | T) asked
  · exact .ask ⟨HJob.wf_ofJob (wf_coinJob n), .ofJob (runs_coinJob n) (wf_coinJob n)⟩
  have wf := (h.asked asked).1
  refine (Server.Serves.ask (V := V) (q := Sum.inr T) ⟨wf.job hosting.allow, ?_⟩).congr fun _ _ hD _ _ shown =>
    (shown.of_tick hD).map_map
  have short (y : Fin T.qubits → Bool) : leafCount (List.ofFn y) ≤ outcomeBd T :=
    (leafCount_bits_le _).trans (by simp [mul_comm])
  exact ((Template.tries ready.good (hosting.knows _ ready.good.env) wf hosting.allow).map some).congr fun y =>
    clip_of_le (o := some (List.ofFn y)) (by rintro _ ⟨⟩; exact short y)

/-- The clocks do not stop the run. -/
theorem prob_le {β : HBox a o} (one : β.Single) (env : Among.ok β.env) (P) :
    (controlled H γ κ.s.oalg u x N).prob (holeLaws β) P ≤ t.prob (holeLaws β) P := by
  let 𝒪 : RandomFunction (Template H) fun _ => List Bool := fun T => (T.job.law β).map some
  let L := askLaws outcomeBd 𝒪.spec
  have answers : (β.over E).Answers 𝒪.spec := by
    refine ⟨one, ?_⟩
    rintro J wf _ rfl y
    rw [(wf.template.job hosting.allow).law_over (hosting.agree env), PMF.map_apply]
    exact (tsum_eq_single _ fun _ e => ite_eq_right fun e' => e (Option.some.inj e').symm).trans (ite_eq_left rfl)
  have written : StandsFor (askAns outcomeBd) L (Hole.trusted · H) holeAns (holeLaws β) (HJob.WF a o) := by
    refine ⟨holeAns_of_laws, sure_trusted, fun J wf f => ((refines_trusted rfl answers).wp J wf f).trans_eq ?_⟩
    simp only [Laws.fn, holeLaws, wf.law_over (hosting.agree env)]
  have sizes : (timed H γ κ.s.oalg u x).total (askAns outcomeBd) (Sum.elim 0 Template.size) ≤ N :=
    (h.total_le _).trans (total_size_template_le.trans h.size)
  have run (T : Template H) : (T.job.run some).Dist (holeLaws β) (𝒪 T) :=
    (Law.ask (S := holeSig) (q := T.job) rfl).map _
  have plugs : Plugs outcomeBd (stopped H γ κ.s.oalg u x N) (fun T => T.job.run some) (holeLaws β) 𝒪.spec :=
    ⟨fair_hole β, fun T _ => .of_dist (run T) rfl⟩
  calc _ ≤ (stopped H γ κ.s.oalg u x N).prob L P := plugs.prob_le P
    _ ≤ (timed H γ κ.s.oalg u x).prob L P :=
        wp_paying_le (Laws.good_of (fun q μ hμ y hy => askAns_of_laws q y ⟨μ, hμ, hy⟩) 0) sizes _
    _ ≤ (t.subst (Hole.trusted · H)).prob L P := h.plays.carries.echoes.prob_le (fun q _ => askAns_of_laws q) P
    _ ≤ _ := written.prob_subst h.wf P

end Controls

omit [Spelling.Sound H E] in
/-- The code of the program is played with its clocks, and each template is read and run as a job. -/
theorem hfast_controlled [Enc.Injective H] [Gates.Readable H] [Spelling.Polys H] [Among] [hosting : Hosting H E]
    {Γ : Ctx} {α γ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Dec (γ i)]
    [∀ i, Enc.Injective (γ i)] {u a o N c : Γ.ι → ℕ} {x : ∀ i, α i} {t : ∀ i, Alg holeSig (Option (γ i))} (κ : Guest)
    (h : ∀ i, Controls H κ (u i) (x i) (a i) (o i) (N i) (c i) (t i)) (hu : PolyU Γ u) (hx : Poly Γ x)
    (hγ : PolyDec Γ γ) (ha : PBd Γ a) (ho : PBd Γ o) (hN : PolyU Γ N) :
    HFast Γ a o (fun _ => 1) c fun i => controlled H (γ i) κ.s.oalg (u i) (x i) (N i) := by
  have outcome : Readable Γ (fun _ (_ : Template H) => List Bool) (fun _ => outcomeBd) fun _ _ => True :=
    ⟨by poly [polyU_template_w], PolyDec.list .bool⟩
  have empty {Δ : Ctx} : Poly Δ fun _ => (⟨0, 0, []⟩ : Template H) :=
    (Poly.const (⟨0, 0, []⟩ : Template)).of_enc fun _ => rfl
  have read : PolyDec Γ fun _ => Template H := polyDec_decOr reads_template empty
  have clocked := κ.fast_clocked hu hx read hγ outcome fun i => (h i).plays
  have control := Fast.of_brisk (clocked.brisk.paying (price := fun _ => Template.size) outcome.bound.bd hN.toPoly
    (poly_template_size .var)) outcome
  let Δ := Γ.ext (fun _ => Template H) fun i T =>
    (stopped H (γ i) κ.s.oalg (u i) (x i) (N i)).Asked (askAns outcomeBd) (Sum.inr T)
  have wf (p : Δ.ι) : p.2.1.WellFormed (a p.1) (o p.1) := ((h _).asked p.2.2).1
  have small (p : Δ.ι) : p.2.1.size ≤ N p.1 := ((h _).asked p.2.2).2
  have cost (p : Δ.ι) : p.2.1.job.cost ≤ 1 * (N p.1 * (a p.1 + o p.1 + 2)) :=
    (cost_job_le (wf p)).trans ((Nat.mul_le_mul_right _ (small p)).trans_eq (one_mul _).symm)
  have run : HFast Δ (fun p => a p.1) (fun p => o p.1) (fun _ => 1) (·.2.1.calls) fun p => p.2.1.job.run some :=
    .run (by poly [poly_template_job]) (.some .var) (fun p => (wf p).job hosting.allow)
      (hN.bd.mul ((ha.add ho).add (.const 2))).weaken cost
      fun p => ((congrArg _ (flags_job _)).trans (length_directions _)).le
  refine (HFast.via_price (N := fun _ => 1) (p := fun _ => Template.calls) control run fun i => ?_).mono (.const 2)
    (fun _ => le_rfl) fun _ => le_rfl
  exact cost_paying_le.trans (((h i).total_le _).trans (by simpa only [HJob.calls_template] using (h i).calls))

end P03

end QL

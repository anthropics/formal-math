/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Uniform.Calls.QTrial
import QL.Quantum.Listing.Units.Templates
public import QL.Quantum.Texts.Calls.Trusted
public import QL.Quantum.Texts.Calls.Typed
public import QLStatement.Base.Tie.Given.Scripts
public import QL.Quantum.Listing.Units.Single
import QL.Text.Alg.Records.Queries

/-! # An algorithm with coherent calls executes a text whose calls are printed circuits -/

public section

namespace QL

open Common Alg

variable {S S' : Interface} {E α β γ : Type} {a o a' o' : ℕ}

/-! ## Rules for `Shown` -/

theorem Display.starts_ask {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] (bd : I → ℕ) (W : ℕ) :
    (askDisplay (O := O) bd W).Starts :=
  ⟨Sum.rec (fun _ => ⟨[], [], rfl, nofun, [], rfl, zero_le, nofun⟩) fun _ => ⟨[], [], rfl, nofun, .inl ⟨rfl, rfl⟩⟩,
    fun _ => ⟨[], [], rfl, nofun, .inl ⟨rfl, rfl⟩⟩⟩

namespace Alg

variable {D : Display S E} {l : List E}

theorem Shown.of_calls {B B' : ∀ q, Behavior E (S'.Answer q)} {t : Alg S' α} {y} (h : t.Shown (D.withCalls B) l y)
    (calls : ∀ q l y, B q l y → B' q l y) : t.Shown (D.withCalls B') l y :=
  Shown.mono (D := D.withCalls B) calls (fun _ _ _ => id) h

theorem Shown.map_map {t : Alg S α} {f : α → β} {g : β → γ} {y}
    (h : ((t.bind fun x => pure (f x)).bind fun x => pure (g x)).Shown D l y) :
    (t.bind fun x => pure (g (f x))).Shown D l y := by
  obtain ⟨⟨h, -⟩ | ⟨_, x, _, h, ⟨rfl, -⟩, rfl⟩, rfl⟩ | ⟨_, _, _, h, ⟨rfl, last⟩, rfl⟩ := h
  · exact .inl ⟨h, rfl⟩
  · exact .inr ⟨_, x, [], h, ⟨rfl, nofun⟩, rfl⟩
  · obtain ⟨x, first, rfl⟩ := shown_map.1 h
    exact .inr ⟨_, x, [], first, ⟨rfl, last⟩, rfl⟩

theorem Shown.out_map {t : Alg S α} {f : α → β} {y} (h : (t.bind fun x => pure (f x)).Shown D l (some y)) :
    ∃ x, y = f x := (shown_map.1 h).imp fun _ => And.right

theorem Shown.of_tick {t : Alg S α} {y} (hD : D.Starts) (h : (tick.bind fun _ => t).Shown D l y) : t.Shown D l y := by
  obtain ⟨h, rfl⟩ | ⟨_, _, _, h, rest, rfl⟩ := h
  · exact shown_tick h ▸ .start hD t
  · exact shown_tick h ▸ rest

/-- A call begins with a mark. -/
private def _root_.QL.Display.marked (D : Display S E) : Display S (Option E) :=
  ⟨fun q l y => l = [] ∧ y = none ∨ ∃ l', l = none :: l'.map some ∧ D.call q l' y,
    fun v l y => ∃ l', l = l'.map some ∧ D.note v l' y⟩

private theorem _root_.QL.Display.Answers.marked {ans : AllowedAnswers S} (hD : D.Answers ans) :
    D.marked.Answers ans := by
  rintro q _ _ (⟨-, ⟨⟩⟩ | ⟨_, -, call⟩)
  exact hD q _ _ call

private theorem Shown.mark {t : Alg S α} {y} (h : t.Shown D l y) : ∃ l', t.Shown D.marked l' y ∧ l = l'.reduceOption :=
  h.exists_rel (D' := D.marked) (R := fun l l' => l = l'.reduceOption) (ans := ⊤) (fun _ _ _ _ => trivial) rfl
    (by rintro _ _ _ _ rfl rfl; exact List.filterMap_append.symm)
    (fun _ _ l _ call => ⟨_, .inr ⟨l, rfl, call⟩, by simp [List.reduceOption]⟩)
    fun _ l _ noted => ⟨_, ⟨l, rfl, noted⟩, by simp [List.reduceOption]⟩

/-- The marks count the calls. -/
private theorem Shown.countP_marks {ans : AllowedAnswers S} (hD : D.Answers ans) {t : Alg S α} {l y}
    (h : t.Shown D.marked l y) :
    l.countP Option.isNone ≤ t.wp ((Laws.on ans).fn 1) 0 0 := by
  refine le_self_add.trans (h.le_wp (μ := fun l => l.countP Option.isNone) hD.marked (by simp) (by simp) ?_ ?_)
  · rintro _ _ _ (⟨rfl, -⟩ | ⟨_, rfl, -⟩) <;> simp [Function.comp_def]
  · rintro _ _ _ ⟨_, rfl, -⟩
    simp

/-- A clock for at least as many calls as there are marks. -/
private theorem Shown.left {D' : Display S (Option E)}
    (calls : ∀ q l y, D'.call q l y → l = [] ∧ y = none ∨ none ∈ l ∧ D.call q l.reduceOption y)
    (notes : ∀ v l y, D'.note v l y → D.note v l.reduceOption y) {t : Alg S α}
    {l y} (h : t.Shown D' l y) (n : ℕ) (few : l.countP Option.isNone ≤ n) : ∃ n', n ≤ n' + l.countP Option.isNone ∧
      (t.hosted callsLeft n).Shown D l.reduceOption (y.map fun x => some (x, n')) := by
  have mapped {α β : Type} {t : Alg S α} {f : α → β} {l y} (h : t.Shown D l y) :
      (t.bind fun x => pure (f x)).Shown D l (y.map f) := by
    cases y
    exacts [.inl ⟨h, rfl⟩, shown_map.2 ⟨_, h, rfl⟩]
  induction t generalizing l n with
  | pure x => exact ⟨n, Nat.le_add_right .., congrArg _ h.1, by simpa using h.2⟩
  | note v => exact ⟨n, Nat.le_add_right .., mapped (t := note v) (notes _ _ _ h)⟩
  | ask q =>
    obtain ⟨rfl, rfl⟩ | ⟨mark, call⟩ := calls _ _ _ h
    · exact ⟨n, le_rfl, .inl ⟨.within ⟨rfl, nofun⟩, rfl⟩⟩
    · have pos : 0 < l.countP Option.isNone := List.countP_pos_iff.2 ⟨none, mark, rfl⟩
      refine ⟨n - 1, by omega, .inr ⟨[], (), _, .last ⟨rfl, fun _ e => (Option.some.inj e).symm⟩, ?_, rfl⟩⟩
      rw [ite_eq_right (by omega)]
      exact mapped (t := ask q) call
  | bind t k ih ih' =>
    obtain ⟨h, rfl⟩ | ⟨l₁, x, l₂, first, rest, rfl⟩ := h
    · exact (ih h n few).imp fun _ h => ⟨h.1, .inl ⟨h.2, rfl⟩⟩
    · rw [List.countP_append] at few ⊢
      obtain ⟨m, le₁, run₁⟩ := ih first n (by omega)
      obtain ⟨m', le₂, run₂⟩ := ih' x rest m (by omega)
      exact ⟨m', by omega, .inr ⟨_, _, _, run₁, run₂, List.filterMap_append⟩⟩
  | loop b s ih =>
    replace h : Behavior.Rounds (fun s => (b s).Shown D') s l y := h
    induction h generalizing n with
    | within h => exact (ih _ h n few).imp fun _ h => ⟨h.1, .within (mapped h.2)⟩
    | last h => exact (ih _ h n few).imp fun _ h => ⟨h.1, .last (mapped h.2)⟩
    | ended h => exact (ih _ h n few).imp fun _ h => ⟨h.1, .ended (mapped h.2)⟩
    | more h _ ih' =>
      rw [List.countP_append] at few ⊢
      obtain ⟨m, le₁, run₁⟩ := ih _ h n (by omega)
      obtain ⟨m', le₂, run₂⟩ := ih' m (by omega)
      rw [List.reduceOption, List.filterMap_append]
      exact ⟨m', by omega, .more (mapped run₁) run₂⟩

end Alg

/-! ## Jobs for the calls of a text -/

/-- For each call a job, and how the answer is read off the outcome. -/
structure Server (S : Interface) : Type where
  job : S.Query → HJob
  out : ∀ q, List Bool → S.Answer q

namespace Server

variable (V : Server S)

/-- The call is answered by a run of the job. -/
@[expose] def run (q : S.Query) : Alg holeSig (S.Answer q) := (V.job q).run (V.out q)

/-- The jobs with copies of `T`. -/
@[expose] def fill (T : HUnit a' o') : Server S := ⟨fun q => (V.job q).fill T, fun q l => V.out q (l.take (V.job q).w)⟩

variable [HMode] [Phase] (𝓑 : Plug) (a o) (R : ∀ q, Trial (S.Answer q))

/-- The job for `q` carries out `R q`. -/
@[expose] def Tries (q : S.Query) : Prop := (V.job q).WF a o ∧ (V.job q).Tries 𝓑 a o (V.out q) (R q)

/-- The calls are runs of jobs that carry out the circuits `R q`. -/
@[expose] def display (D : Display holeSig E) : Display S E :=
  D.withCalls fun q l y => V.Tries a o 𝓑 R q ∧ (V.run q).Shown D l y

/-- `T` executes `t`, the call `q` being a run of the job for `q`, which carries out `R q`. -/
structure Serves (t : Alg S α) (T : Alg holeSig α) : Prop where
  shows : ∀ (E : Type) (D : Display holeSig E), D.Answers holeAns → D.Starts → ∀ l y, T.Shown D l y →
    t.Shown (V.display a o 𝓑 R D) l y

variable {V a o 𝓑 R} {t : Alg S α} {T : Alg holeSig α}

namespace Serves

theorem pure (x : α) : V.Serves a o 𝓑 R (.pure x) (.pure x) := ⟨fun _ _ _ _ _ _ => id⟩

theorem step [Enc α] (line : List ℕ) (x : α) : V.Serves a o 𝓑 R (.step line x) (.step line x) :=
  ⟨fun _ _ _ _ _ _ => id⟩

theorem ask {q : S.Query} (h : V.Tries a o 𝓑 R q) : V.Serves a o 𝓑 R (.ask q) (V.run q) :=
  ⟨fun _ _ _ _ _ _ shown => ⟨h, shown⟩⟩

theorem bind {k : α → Alg S β} {K : α → Alg holeSig β} (h : V.Serves a o 𝓑 R t T)
    (h' : ∀ x, T.Out holeAns x → V.Serves a o 𝓑 R (k x) (K x)) : V.Serves a o 𝓑 R (t.bind k) (T.bind K) where
  shows := by
    rintro E D hD hD' _ _ (⟨run, rfl⟩ | ⟨_, x, _, first, rest, rfl⟩)
    exacts [.inl ⟨h.shows E D hD hD' _ _ run, rfl⟩,
      (h.shows E D hD hD' _ _ first).bind ((h' x (first.out hD)).shows E D hD hD' _ _ rest)]

/-- `T'` shows what `T` does. -/
theorem congr {T' : Alg holeSig α} (h : V.Serves a o 𝓑 R t T)
    (shows : ∀ (E : Type) (D : Display holeSig E), D.Starts → ∀ l y, T'.Shown D l y → T.Shown D l y) :
    V.Serves a o 𝓑 R t T' := ⟨fun E D hD hD' l y run => h.shows E D hD hD' l y (shows E D hD' l y run)⟩

/-- A clock for `n` calls does not stop an algorithm that runs at most `n` jobs. -/
theorem budget (h : V.Serves a o 𝓑 R t T) {n : ℕ} (count : T.total holeAns 1 ≤ n) :
    V.Serves a o 𝓑 R (t.budget n) (T.bind fun x => .pure (some x)) where
  shows E D hD hD' l y run := by
    obtain ⟨y', run, last⟩ : ∃ y', T.Shown D l y' ∧ ∀ z ∈ y, some z = y'.map some := by
      obtain ⟨run, rfl⟩ | ⟨_, x, _, run, ⟨rfl, last⟩, rfl⟩ := run
      exacts [⟨none, run, nofun⟩, ⟨some x, (List.append_nil _).symm ▸ run, fun z hz => congrArg _ (last z hz)⟩]
    obtain ⟨l, marked, rfl⟩ := run.mark
    have few : l.countP Option.isNone ≤ n :=
      Nat.cast_le.1 ((marked.countP_marks hD).trans (by simpa [total, Pi.one_def] using count))
    have calls q l y (call : (V.display a o 𝓑 R D.marked).call q l y) :
        l = [] ∧ y = none ∨ none ∈ l ∧ (V.display a o 𝓑 R D).call q l.reduceOption y := by
      obtain ⟨tried, ⟨⟨rfl, -⟩ | ⟨l, rfl, call⟩, rfl⟩ | ⟨_, b, _, ⟨-, ⟨⟩⟩ | ⟨l, rfl, call⟩, ⟨rfl, last⟩, rfl⟩⟩ := call
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨.head _, tried, .inl ⟨by simpa [List.reduceOption, Shown] using call, rfl⟩⟩
      · exact .inr ⟨by simp, tried, .inr ⟨l, b, [], call, ⟨rfl, last⟩, by simp [List.reduceOption]⟩⟩
    have notes v l y (note : D.marked.note v l y) : D.note v l.reduceOption y := by
      obtain ⟨l, rfl, note⟩ := note
      simpa [List.reduceOption] using note
    obtain ⟨_, -, hosted⟩ := (h.shows _ D.marked hD.marked ⟨fun _ => .inl ⟨rfl, rfl⟩, fun v => ⟨[], rfl, hD'.2 v⟩⟩ _ _
      marked).left calls notes n few
    cases y'
    · exact .inl ⟨hosted, Option.eq_none_iff_forall_not_mem.2 fun z hz => nomatch last z hz⟩
    · exact .inr ⟨_, _, [], hosted, ⟨rfl, fun z hz => Option.some.inj (last z hz)⟩, (List.append_nil _).symm⟩

/-- The calls of `u` are carried out by texts `h q` and by algorithms `H q` that execute them. -/
theorem under {u : Alg S' α} {h : ∀ q, Alg S (S'.Answer q)} {H : ∀ q, Alg holeSig (S'.Answer q)}
    {ans : AllowedAnswers S'} (sure : ∀ q, (H q).Sure holeAns (ans q))
    (serves : u.Asks ans fun q => V.Serves a o 𝓑 R (h q) (H q)) :
    V.Serves a o 𝓑 R (u.subst h) (u.subst H) where
  shows E D hD hD' l y run := by
    have inner : u.Shown (D.withCalls fun q l y => (H q).Shown D l y ∧ (h q).Shown (V.display a o 𝓑 R D) l y) l y :=
      Shown.of_subst (h := H) rfl (fun q _ _ shown => sure q _ (shown.1.out hD)) (fun q hq _ _ shown =>
        ⟨shown, (serves q hq).shows E D hD hD' _ _ shown⟩) run
    rw [shown_subst]
    exact inner.of_calls fun _ _ _ => And.right

/-- The calls are carried out by algorithms `H q`. -/
theorem subst {H : ∀ q, Alg holeSig (S.Answer q)} {ans : AllowedAnswers S} (sure : ∀ q, (H q).Sure holeAns (ans q))
    (serves : t.Asks ans fun q => V.Serves a o 𝓑 R (.ask q) (H q)) : V.Serves a o 𝓑 R t (t.subst H) := by
  simpa only [subst_ask] using under sure serves

/-- The calls are made by texts `H q` in another interface. -/
theorem rename {V' : Server S'} {R'} {H : ∀ q, Alg S' (S.Answer q)} (h : V.Serves a o 𝓑 R t T)
    (each : ∀ q, V.Tries a o 𝓑 R q → V'.Serves a o 𝓑 R' (H q) (V.run q)) : V'.Serves a o 𝓑 R' (t.subst H) T where
  shows E D hD hD' l y run := by
    rw [shown_subst]
    exact (h.shows E D hD hD' l y run).of_calls fun q _ _ shown => (each q shown.1).shows E D hD hD' _ _ shown.2

/-- The runs of jobs are carried out by texts `H J`. -/
theorem through {H : HJob → Alg S' (List Bool)} {D : Display S' E} {B : ∀ q, Behavior E (S.Answer q)} {l y}
    (h : V.Serves a o 𝓑 R t T) (run : (T.subst H).Shown D l y) (hD : D.Starts)
    (len : ∀ J l bits, (H J).Shown D l (some bits) → bits.length = J.w)
    (calls : ∀ q l y, V.Tries a o 𝓑 R q → ((H (V.job q)).bind fun l => .pure (V.out q l)).Shown D l y → B q l y) :
    t.Shown (D.withCalls B) l y :=
  (h.shows E (D.withCalls fun J => (H J).Shown D) len ⟨fun _ => .start hD _, hD.2⟩ l y (shown_subst ▸ run)).of_calls
    fun q l y shown => calls q l y shown.1 shown.2

/-- The jobs are run with copies of `U`. -/
theorem fill {U : HUnit a' o'} {hU : U.WF a o} {𝓢 e he} (h : V.Serves a' o' (HUnit.plug 𝓑 hU 𝓢 e he) R t T) :
    (V.fill U).Serves a o 𝓑 R t (T.subst (Hole.fill U)) := by
  refine ⟨fun _ _ hD hD' _ _ run => h.through run hD' (fun J _ _ shown => ?_)
    fun q _ _ tried shown => ⟨⟨tried.1.fill hU, tried.2.fill tried.1⟩, shown.map_map⟩⟩
  exact (StandsFor.hole_fill hU (𝓑.box a o)).sure J _ (shown.out hD)

/-- `fill` with the repetitions of the jobs written out. -/
theorem fill' {U : HUnit a' o'} {hU : U.WF a o} {𝓢 e he} (h : V.Serves a' o' (HUnit.plug 𝓑 hU 𝓢 e he) R t T) :
    (Server.fill ⟨fun q => (V.job q).flat, V.out⟩ U).Serves a o 𝓑 R t (T.subst fun J : HJob => Hole.fill U J.flat) := by
  refine ⟨fun _ _ hD hD' _ _ run => h.through run hD' (fun J _ _ shown => ?_)
    fun q _ _ ⟨wf, lay, carries, reads⟩ shown => ⟨⟨wf.flat.fill hU, HJob.Tries.fill ⟨lay, ?_, reads⟩ wf.flat⟩,
      shown.map_map⟩⟩
  · exact (StandsFor.hole_fill hU (𝓑.box a o)).sure J.flat _ (shown.out hD)
  · unfold Plug.Carries Plug.list HJob.flat
    rw [HCirc.unroll_of]
    exact carries

/-- In the model of the papers. -/
theorem templates {G G' : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Gates G'] [Gates.Matrices G'] [Enc G']
    [Spelling G'] {E : HEnv} [Spelling.Sound G' E] [Hosts G'] {C : QuantumCircuit G} {hC : C.WellFormed} {φ : C.Advice}
    (h : V.Serves C.inputQubits C.outputQubits (.single (C.box hC φ E)) R t T) {W l y}
    (run : (T.subst (Hole.trusted · G')).Shown (askDisplay (fun T : Template G' => T.qubits * 2 + 1) W) l y) :
    t.Shown (templateDisplay G' C R (fun q l => V.out q (.ofFn (padTo (V.job q).w l))) W) l y := by
  refine h.through run (Display.starts_ask ..)
    (fun _ _ _ shown => shown.out_map.elim fun _ e => e ▸ List.length_ofFn)
    fun q _ _ ⟨wf, tries⟩ shown => ⟨_, ⟨wf.template, ?_⟩, shown.map_map⟩
  obtain ⟨lay, carries, reads⟩ := tries.template (G' := G') wf
  exact ⟨lay, carries, fun t y hy => (congrArg _ (ofFn_padTo_ofFn (HJob.le_w_template _))).trans (reads t y hy)⟩

end Serves

end Server

/-- On the machine, which is given the circuit; `run K` runs the job `K`, which has no calls. -/
theorem Server.Serves.givenBy [HMode] {V : Server S} {R} {t : Alg S α} {T} {C : QuantumCircuit} {hC : C.WellFormed}
    (h : V.Serves C.inputQubits C.outputQubits (.single (C.box hC C.blank)) R t T) :
    ∃ (K : S.Query → HJob) (out : ∀ q, List Bool → S.Answer q), ∀ {S' : Interface} (run : HJob → Alg S' (List Bool))
      (D : Display S' E), D.Starts → ∀ l y,
      (T.subst fun J : HJob => (run (J.expand.fill C.unit)).bind fun l => .pure (List.ofFn (padTo J.w l))).Shown
        D l y →
        t.Shown (D.withCalls fun q l y => (K q).toJob.WF ∧ (K q).toJob.Runs (out q) (R q) ∧
          ((run (K q)).bind fun l => .pure (out q l)).Shown D l y) l y := by
  refine ⟨fun q => (V.job q).expand.fill C.unit, fun q l => V.out q (.ofFn (padTo (V.job q).w l)),
    fun _ D hD l y run => ?_⟩
  refine h.through run hD (fun _ _ _ shown => shown.out_map.elim fun _ e => e ▸ List.length_ofFn)
    fun q _ _ ⟨wf, tries⟩ shown => ⟨(wf.expand.fill (hC.unit 0 0)).toJob, ?_, shown.map_map⟩
  obtain ⟨lay, carries, reads⟩ := (tries.expand wf).given wf.expand
  refine ⟨lay, carries, fun t y hy => (congrArg _ ?_).trans (reads t y hy)⟩
  rw [List.take_take, min_eq_left HJob.le_w_expand]
  exact ofFn_padTo_ofFn (HJob.le_w_expand.trans HJob.le_w_fill)

/-- The jobs are run as lists of gates. -/
theorem Server.Serves.given [HMode] {V : Server S} {R} {t : Alg S α} {T} {C : QuantumCircuit} {hC : C.WellFormed}
    (h : V.Serves C.inputQubits C.outputQubits (.single (C.box hC C.blank)) R t T) :
    ∃ (J : S.Query → Job) (out : ∀ q, List Bool → S.Answer q), ∀ D : Display circSig E, D.Starts → ∀ l y,
      (T.subst (Hole.given C)).Shown D l y →
        t.Shown (D.withCalls fun q l y => (J q).Runs (out q) (R q) ∧ ((J q).run (out q)).Shown D l y) l y :=
  have ⟨K, out, jobs⟩ := h.givenBy (E := E)
  ⟨fun q => (K q).toJob, out, fun D hD l y run =>
    (jobs (fun K => .ask (S := circSig) K.toJob) D hD l y run).of_calls fun _ _ _ => And.right⟩

/-! ## Printed algorithms -/

/-- The operators carry out the text, there is no advice, and finitely many qubits of the register are seen. -/
structure Plug.Ready [Among] (𝓑 : Plug) (a o : ℕ) : Prop where
  good : 𝓑.Good a o
  plain : (𝓑.box a o).Plain
  finite : Finite 𝓑.Bit

theorem Plug.Ready.any [Among] {𝓑 : Plug} (h : 𝓑.Ready a o) : @Ready .any 𝓑 a o :=
  @Ready.mk .any _ _ _ h.good.any h.plain h.finite

theorem Plug.ready_single [Among] {β : HBox a o} (plain : β.Plain) (env : Among.ok β.env := by trivial) :
    (single β).Ready a o :=
  ⟨good_single env, box_single (β := β) ▸ plain, inferInstanceAs (Finite Empty)⟩

theorem HJob.map_padTo_once (β : HBox a o) (x : Fin a → Bool) : ((once o (.ofFn x)).law β).map (padTo o) = β.law x := by
  have bits := congrArg (PMF.map (padTo o)) (law_once β x)
  rw [PMF.map_comp, PMF.map_comp] at bits
  convert bits using 2
  · exact funext fun l => funext fun k => by simp [padTo]
  · exact .symm ((congrArg (PMF.map · _) (funext fun y => funext fun k => by simp [padTo])).trans (PMF.map_id _))

variable [HMode] [Phase] {P : Printed α} {T : Alg holeSig α}

theorem Plug.Ready.plug [Among] {𝓑 : Plug} (h : 𝓑.Ready a o) {U : HUnit a' o'} (hU : U.WF a o) {𝓢 e}
    (carries : U.Carries 𝓑 a o 𝓢 e) : (HUnit.plug 𝓑 hU 𝓢 e carries.1).Ready a' o' :=
  have := h.finite
  ⟨HUnit.good_plug 𝓑 hU 𝓢 e carries h.good.env, HUnit.box_plug .. ▸ HUnit.plain_box hU h.plain,
    inferInstanceAs (Finite (_ ⊕ _ × 𝓑.Bit))⟩

variable (a o P T) in
/-- With `𝓑` in the calls, `T` follows the printed algorithm `P` for the circuit `𝓢`. -/
@[expose] def FollowsAt (𝓑 : Plug) {a₁ o₁ : ℕ} (𝓢 : Socket a₁ o₁) : Prop :=
  ∃ (s : Script α) (V : Server s.S), P 𝓢 s ∧ V.Serves a o 𝓑 s.circuit s.text T

variable (a o P T) in
/-- `FollowsAt` for whatever circuit without advice stands in the calls. -/
@[expose] def Follows [Among] : Prop := ∀ 𝓑 : Plug, 𝓑.Ready a o → FollowsAt a o P T 𝓑 (𝓑.socket a o)

/-- Whatever circuit without advice stands in the calls, the unit `U` is a circuit of the construction `B`. -/
@[expose] def Builds (a o : ℕ) [Among] (B : Construction) (U : HUnit a' o') : Prop := ∀ 𝓑 : Plug, 𝓑.Ready a o →
  ∃ (𝓢 : Socket a' o') (e : _), U.Carries 𝓑 a o 𝓢 e ∧ B (𝓑.socket a o) 𝓢

namespace FollowsAt

variable {𝓑 : Plug} {a₁ o₁ : ℕ} {𝓢 : Socket a₁ o₁}

theorem within {f : ∀ {S}, Alg S α → Alg S β} (h : FollowsAt a o P T 𝓑 𝓢)
    (rule : ∀ {S} {V : Server S} {𝓑 R t}, V.Serves a o 𝓑 R t T → V.Serves a o 𝓑 R (f t) (f T)) :
    FollowsAt a o (P.within f) (f T) 𝓑 𝓢 :=
  have ⟨s, V, hs, serves⟩ := h
  ⟨⟨s.S, f s.text, s.circuit⟩, V, ⟨s, hs, rfl⟩, rule serves⟩

theorem congr {T' : Alg holeSig α} (h : FollowsAt a o P T 𝓑 𝓢)
    (shows : ∀ (E : Type) (D : Display holeSig E), D.Starts → ∀ l y, T'.Shown D l y → T.Shown D l y) :
    FollowsAt a o P T' 𝓑 𝓢 := have ⟨s, V, hs, serves⟩ := h; ⟨s, V, hs, serves.congr shows⟩

theorem after {B : Construction} {𝓓 : Socket a' o'} (h : FollowsAt a o P T 𝓑 𝓓) (built : B 𝓢 𝓓) :
    FollowsAt a o (P.after B) T 𝓑 𝓢 := have ⟨s, V, hs, serves⟩ := h; ⟨s, V, ⟨_, _, 𝓓, built, hs⟩, serves⟩

theorem tick (h : FollowsAt a o P T 𝓑 𝓢) : FollowsAt a o P (Alg.tick.bind fun _ => T) 𝓑 𝓢 :=
  h.congr fun _ _ starts _ _ shown => shown.of_tick starts

theorem alone (t : Alg noInterface α) : FollowsAt a o (.alone t) (t.subst fun q : Empty => q.elim) 𝓑 𝓢 :=
  ⟨_, ⟨fun q : Empty => q.elim, fun q : Empty => q.elim⟩, rfl,
    .subst (ans := ⊤) (fun _ _ _ => trivial) fun q : Empty => q.elim⟩

theorem toss (n : ℕ) : FollowsAt a o (.toss n) (Hole.toss n) 𝓑 𝓢 :=
  let V : Server coinSig := ⟨fun n => .ofJob (coinJob n), fun _ l i => l.getD i false⟩
  ⟨_, V, rfl, .ask (V := V) (q := n) ⟨HJob.wf_ofJob (wf_coinJob n), .ofJob (runs_coinJob n) (wf_coinJob n)⟩⟩

theorem calling {u : Alg S α} {P : ∀ q, Printed (S.Answer q)} {H : ∀ q, Alg holeSig (S.Answer q)}
    {ans : AllowedAnswers S} (sure : ∀ q, (H q).Sure holeAns (ans q))
    (h : u.Asks ans fun q => FollowsAt a o (P q) (H q) 𝓑 𝓢) :
    FollowsAt a o (.calling u P) (u.subst H) 𝓑 𝓢 := by
  have each q : ∃ (s : Script (S.Answer q)) (V : Server s.S), (P q 𝓢 s ∨ s = .stuck) ∧
      (u.Asked ans q → V.Serves a o 𝓑 s.circuit s.text (H q)) := by
    by_cases asked : u.Asked ans q
    · obtain ⟨s, V, printed, serves⟩ := h q asked
      exact ⟨s, V, .inl printed, fun _ => serves⟩
    · exact ⟨.stuck, ⟨fun q : Empty => q.elim, fun q : Empty => q.elim⟩, .inr rfl, fun h => (asked h).elim⟩
  choose r V printed serves using each
  let V' : Server ⟨Σ q, (r q).S.Query, fun q => (r q.1).S.Answer q.2⟩ :=
    ⟨fun q => (V q.1).job q.2, fun q => (V q.1).out q.2⟩
  exact ⟨_, V', ⟨r, printed, rfl⟩, .under sure fun q asked =>
    (serves q asked).rename fun q' tried => .ask (V := V') (q := ⟨q, q'⟩) tried⟩

theorem via {I : Type} {O : I → Type} [∀ x, Enc (O x)] {P : ∀ x, Printed (Option (O x))}
    {T : ∀ x, Alg holeSig (Option (O x))} {bd : I → ℕ} {t : Alg (Ask I O) α}
    (h : ∀ x, t.Asked (askAns bd) (.inr x) → FollowsAt a o (P x) (T x) 𝓑 𝓢) :
    FollowsAt a o (.via bd t P) (t.via bd T) 𝓑 𝓢 := by
  refine .calling (ans := askAns bd) sure_serve ?_
  rintro (n | x) asked
  · exact .toss n
  · have clipped := (h x asked).within (f := fun s => s.bind fun y => .pure (clip (bd x) y))
      fun serves => serves.bind fun _ _ => .pure _
    exact clipped.congr fun _ _ hD _ _ shown => shown.of_tick hD

end FollowsAt

namespace Follows

/-- What holds for all meanings of the foreign gates holds for some. -/
theorem among (h : Follows a o P T) [Among] : Follows a o P T := fun 𝓑 ready => h 𝓑 ready.any

variable [Among]

theorem mono {P' : Printed α} (h : Follows a o P T) (le : ∀ (𝓢 : Socket a o) s, P 𝓢 s → P' 𝓢 s) : Follows a o P' T :=
  fun 𝓑 ready => have ⟨s, V, hs, serves⟩ := h 𝓑 ready; ⟨s, V, le _ _ hs, serves⟩

theorem within {f : ∀ {S}, Alg S α → Alg S β} (h : Follows a o P T)
    (rule : ∀ {S} {V : Server S} {𝓑 R t}, V.Serves a o 𝓑 R t T → V.Serves a o 𝓑 R (f t) (f T)) :
    Follows a o (P.within f) (f T) := fun 𝓑 ready => (h 𝓑 ready).within rule

/-- The copies of `U` carry out the circuit `𝓢`. -/
theorem seen {U : HUnit a' o'} (h : Follows a' o' P T) {𝓑 : Plug} (ready : 𝓑.Ready a o) (hU : U.WF a o) {𝓢 e}
    (carries : U.Carries 𝓑 a o 𝓢 e) : FollowsAt a o P (T.subst (Hole.fill U)) 𝓑 𝓢 :=
  have ⟨s, V, hs, serves⟩ := h _ (ready.plug hU carries)
  ⟨s, V.fill U, HUnit.socket_plug 𝓑 hU 𝓢 e carries.1 ▸ hs, serves.fill⟩

theorem after {B : Construction} {U : HUnit a' o'} (h : Follows a' o' P T) (hU : U.WF a o)
    (builds : Builds a o B U) : Follows a o (P.after B) (T.subst (Hole.fill U)) := fun 𝓑 ready =>
  have ⟨_, _, carries, built⟩ := builds 𝓑 ready
  (h.seen ready hU carries).after built

theorem after' {B : Construction} {U : HUnit a' o'} (h : Follows a' o' P T) (hU : U.WF a o)
    (builds : Builds a o B U) : Follows a o (P.after B) (T.subst fun J : HJob => Hole.fill U J.flat) := by
  intro 𝓑 ready
  obtain ⟨𝓢, e, carries, built⟩ := builds 𝓑 ready
  obtain ⟨s, V, hs, serves⟩ := h _ (ready.plug hU carries)
  exact ⟨s, .fill ⟨fun q => (V.job q).flat, V.out⟩ U, ⟨_, _, 𝓢, built, HUnit.socket_plug 𝓑 hU 𝓢 e carries.1 ▸ hs⟩,
    serves.fill'⟩

theorem toss (n : ℕ) : Follows a o (.toss n) (Hole.toss n) := fun _ _ => .toss n

theorem calling {u : Alg S α} {P : ∀ q, Printed (S.Answer q)} {H : ∀ q, Alg holeSig (S.Answer q)}
    {ans : AllowedAnswers S} (sure : ∀ q, (H q).Sure holeAns (ans q))
    (h : u.Asks ans fun q => Follows a o (P q) (H q)) :
    Follows a o (.calling u P) (u.subst H) := fun 𝓑 ready => .calling sure (h.mono fun _ h => h 𝓑 ready)

variable {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [∀ x, Dec (O x)]

theorem asking (bd : I → ℕ) (t : Alg (Ask I O) α) : Follows a o (.asking bd t) (t.subst (Hole.query a o bd)) := by
  intro 𝓑 ⟨good, _, _⟩
  let read (x : I) (l : List Bool) : Option (O x) := if (enc x).prefixCode.length ≤ a then readOut (l.take o) else none
  let V : Server (Ask I O) :=
    ⟨Sum.elim (fun n => .ofJob (coinJob n)) fun x => .once o (.ofFn (padTo a (enc x).prefixCode)),
    Sum.rec (fun _ l i => l.getD i false) fun x l => clip (bd x) (read x l)⟩
  refine ⟨_, V, rfl, .subst (ans := ⊤) (fun _ _ _ => trivial) ?_⟩
  rintro (n | x) -
  · exact .ask ⟨HJob.wf_ofJob (wf_coinJob n), .ofJob (runs_coinJob n) (wf_coinJob n)⟩
  · refine (Server.Serves.ask (V := V) (q := Sum.inr x) ⟨?_, ?_⟩).congr fun _ _ hD _ _ shown => ?_
    · have wf := HJob.wf_once o (.ofFn (padTo a (enc x).prefixCode))
      rwa [List.length_ofFn] at wf
    · refine (((HJob.Runs.once good _).tries.map _).map _).congr fun y => ?_
      have first : (List.ofFn y).take o = .ofFn (padTo o (.ofFn y)) :=
        (ofFn_padTo_ofFn (Nat.le_add_right ..)).symm
      simp only [V, read, first, readOut_eq, Socket.answer, Caller.map, bitsOf_eq]
      rfl
    · exact Shown.map_map (g := fun l => clip (bd x) (if (enc x).prefixCode.length ≤ a then readOut l else none))
        (Shown.map_map (shown.of_tick hD))

omit [Enc I] [∀ x, Dec (O x)] in
theorem via {P : ∀ x, Printed (Option (O x))} {T : ∀ x, Alg holeSig (Option (O x))} {bd : I → ℕ} {t : Alg (Ask I O) α}
    (h : ∀ x, t.Asked (askAns bd) (.inr x) → Follows a o (P x) (T x)) : Follows a o (.via bd t P) (t.via bd T) :=
  fun 𝓑 ready => .via fun x asked => h x asked 𝓑 ready

/-- In the model of the papers. -/
theorem templates {G : Type} (G' : Type) [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Gates G'] [Gates.Matrices G']
    [Enc G'] [Spelling G'] {E : HEnv} [Spelling.Sound G' E] [Hosts G'] {C : QuantumCircuit G} (hC : C.WellFormed)
    (h : Follows C.inputQubits C.outputQubits P T) (env : Among.ok E := by trivial) : ∃ s out, P C.socket s ∧ ∀ W l y,
      (T.subst (Hole.trusted · G')).Shown (askDisplay (fun T : Template G' => T.qubits * 2 + 1) W) l y →
        s.text.Shown (templateDisplay G' C s.circuit out W) l y :=
  have ⟨s, _, printed, serves⟩ := h _ (Plug.ready_single (β := C.box hC C.blank E) (QuantumCircuit.plain_box hC) env)
  ⟨s, _, Plug.socket_single hC C.blank E ▸ printed, fun _ _ _ => serves.templates⟩

omit [HMode] in
/-- More circuits are allowed. -/
theorem widen {mode mode' : HMode} (h : @Follows _ a o mode _ P T _) (le : mode.Le mode') :
    @Follows _ a o mode' _ P T _ := by
  intro 𝓑 ready
  obtain ⟨s, V, hs, ⟨shows⟩⟩ := h 𝓑 ready
  refine ⟨s, V, hs, ⟨fun _ D fair starts l y run => (shows _ D fair starts l y run).mono ?_ fun _ _ _ => by exact id⟩⟩
  exact fun _ _ _ ⟨⟨wf, tries⟩, run⟩ => ⟨⟨wf.mono le, tries⟩, run⟩

end Follows

namespace Builds

variable {U : HUnit a' o'}

omit [HMode] [Phase] in
theorem among {B : Construction} (h : Builds a o B U) [Among] : Builds a o B U := fun 𝓑 ready => h 𝓑 ready.any

variable [Among]

omit [HMode] [Phase] in
theorem mono {B B' : Construction} (h : Builds a o B U)
    (le : ∀ (𝓢 : Socket a o) (𝓢' : Socket a' o'), B 𝓢 𝓢' → B' 𝓢 𝓢') : Builds a o B' U :=
  fun 𝓑 ready => have ⟨𝓢, e, carries, built⟩ := h 𝓑 ready; ⟨𝓢, e, carries, le _ _ built⟩

/-- The subroutine of `T` is the unit `U`, a circuit of the construction `A`. -/
theorem fill {a'' o'' : ℕ} {A B : Construction} {T : HUnit a'' o''} (h : Builds a' o' B T) (hT : T.WF a' o')
    (hU : U.WF a o) (made : Builds a o A U) :
    Builds a o (fun _ _ 𝓥 _ _ 𝓢 => ∃ 𝓣 : Socket a' o', A 𝓥 𝓣 ∧ B 𝓣 𝓢) (T.fill U) := by
  intro 𝓑 ready
  obtain ⟨𝓣, e, carries, inner⟩ := made 𝓑 ready
  obtain ⟨𝓢, _, filled, outer⟩ := h _ (ready.plug hU carries)
  exact ⟨𝓢, _, filled.fill hT, 𝓣, inner, HUnit.socket_plug 𝓑 hU 𝓣 e carries.1 ▸ outer⟩

theorem purification {R : ∀ ⦃a o⦄ (𝓢 : Socket a o), (Fin a' → Bool) → Caller 𝓢.W U.r (Fin o' → Bool)} (hU : U.WF a o)
    (runs : ∀ 𝓑 : Plug, 𝓑.Good a o → U.Runs 𝓑 a o (R (𝓑.socket a o))) : Builds a o (purification R) U := by
  intro 𝓑 ready
  have := ready.finite
  obtain ⟨V, carries, implements⟩ := (runs 𝓑 ready.good).purify (hT := hU)
  exact ⟨_, _, carries, rfl, rfl, _, _, .rfl, Prod.ext rfl (funext fun _ => 𝓑.emb_blank), implements⟩

end Builds

end QL

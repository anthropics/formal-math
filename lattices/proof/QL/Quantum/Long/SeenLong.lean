/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Heed.Heard
public import QL.Quantum.Player.Branches.Seen
public import QL.Quantum.Staged.Long.StreamSolve
public import QL.Quantum.Long.Guest
import QL.Quantum.Uniform.Calls.QTrial
import Batteries.Data.BitVec.Lemmas
import QL.Quantum.Listing.Units.Single
import QL.Poly.Tactic.Reuse.Unpack

/-! # What the host for streams and the programs for long circuits show -/

public section

namespace QL

open Crypto Crypto.Lang Crypto.Comp ITree Machine QL.BinaryTree Banks

variable {Ω γ : Type} {ar : Arity Ω Empty} {fair : Exchange ar.inLen ar.outLen → Prop}

/-- The events `l` are a run, with the answer `s`, of every circuit that the orders carry out; if `τ` remains of the
stream when the input has been written, the plan is among `plans τ`. -/
@[expose] def Stream.Shows (J : Stream) (plans : Stream.Rest → Set QAct.Plan) (s : List Bool) (l : List (Sight ar)) :
    Prop :=
  ∀ ⦃Y : Type⦄ ⦃out : List Bool → Y⦄ ⦃R : InputTrial Y⦄,
    (J.RunsOn out R → R.behavior (fun x : BitVec J.b => out (bitList x)) l (some (out s))) ∧
      ∀ τ, J.RunsAfter τ out R → R.following (plans τ) (fun x : BitVec J.b => out (bitList x)) l (some (out s))

/-- A run of the stream gives an answer that is possible. If the stream sees its outcomes, the run is one of its
ways. -/
@[expose] def Stream.following (plans : Stream.Rest → Set QAct.Plan) (J : Stream) : Behavior (Sight ar) (List Bool) :=
  .once fun s l => J.law s ≠ 0 ∧ J.Shows plans s l ∧ ((∃ M μ, J.Reacts M μ) → J.Heard s l)

/-- … by any plan. -/
abbrev Stream.behavior (J : Stream) : Behavior (Sight ar) (List Bool) := J.following fun _ => .univ

namespace Long

variable {M R T K : ℕ} {g : Heap} {m : Mem.Val M} {J : Stream} {plans : Stream.Rest → Set QAct.Plan}

open Classical in
/-- The plan of the host for what remains of a stream. -/
noncomputable def planAt (R K : ℕ) (τ : Stream.Rest) : QAct.Plan :=
  ((K + 1) * ((R + 1) * 3) + (K + 1) * ((R + 1) * 3), 0, 3, if h : ∃ l b, Stream.Yields b τ.1 τ.2 l then
    h.choose.flatMap (Order.plan (limit (R + 1) ((R + 1) * 3) (K + 1))) else [])

private theorem traced_answer (fits : J.Fits (R + 1) T K) (h : Good m g) {c : Fin M → Word} (hc : g.Pts c J.code)
    (room : g.top + 15 * (R + 1) + 3 ≤ M) (planned : ∀ τ, planAt R K τ ∈ plans τ) {record : _ → Comp (Rec ar) γ}
    (records : ∀ x p c, (record x).Path p c → ∀ ρ top, eventsOf top (Trace.rename ρ p) =
      (toWords (BitVec.ofFnLE fun i : Fin (answerOf J.reports J.b x).length =>
        (answerOf J.reports J.b x)[i])).map .note)
    (φ : noOracle.Hom (Rec ar)) :
    Traced fair 0 ((mapNames φ (⟦sample M (R + 1) T (K + 1) (coreOf M R T K)⟧
      ((), (), (), (), c, m.top, m.A, m.B, fun _ => (1 : Word), ())
      (spelt (R + 1) J.state, mask (R + 1) J.state.length, fun _ => (0 : Word), ()))).bind record)
      fun l c => ∃ x p, (record x).Path p c ∧ J.following plans l (some (answerOf J.reports J.b x)) := by
  have length (x) : (answerOf (n := R + 1) J.reports J.b x).length = J.b :=
    (length_answerOf x).trans (min_eq_left fits.1)
  let word (x) : BitVec J.b := .ofFnLE fun i => (answerOf J.reports J.b x)[i.1]'(i.2.trans_eq (length x).symm)
  have same (x) : bitList (word x) = answerOf J.reports J.b x :=
    List.ext_getElem (by simp [bitList, length]) (by simp +contextual [bitList, word])
  have noted x p (y : _ × γ) (path : ((record x).map (x, ·)).Path p y) : word y.1 = word x ∧
      ∀ ρ top, eventsOf top (Trace.rename ρ p) = (toWords (word x)).map .note := by
    obtain ⟨c, recorded, rfl⟩ := path_map.1 path
    exact ⟨rfl, fun ρ top => (records x p c recorded ρ top).trans (congrArg _ (words_eq (length x)))⟩
  obtain ⟨ι, _, amp, w, acts, law⟩ := acts_sample fits h hc room
  obtain ⟨t, grows, tidy, -⟩ := fits.exists_plot
  have hb := fits.1
  obtain ⟨low, wide, near, den⟩ :=
    den_sample_of_grows (Θ := noOracle) (n := R + 1) (K := K + 1) R.succ_pos K.succ_pos h hc
    room hb grows (tidy.mono (by gcongr; omega))
  have any {Y out S write l} (lists : J.Lists (write ++ l)) (run : Order.Run (Y := Y) write l J.b out S) :
      Traced fair 0 ((mapNames φ (⟦sample M (R + 1) T (K + 1) (coreOf M R T K)⟧
        ((), (), (), (), c, m.top, m.A, m.B, fun _ => (1 : Word), ())
        (spelt (R + 1) J.state, mask (R + 1) J.state.length, fun _ => (0 : Word), ()))).bind
          fun x => (record x).map (x, ·)) fun p y => S.following {((K + 1) * ((R + 1) * 3) + (K + 1) * ((R + 1) * 3),
            0, 3, l.flatMap (Order.plan (limit (R + 1) ((R + 1) * 3) (K + 1))))}
            (fun x : BitVec J.b => out (bitList x)) p (some (out (bitList (word y.1)))) := by
    obtain ⟨s, played, leads⟩ := fits.play_eq (Θ := noOracle) grows lists
    rw [den, played, map_map]
    refine run.traced (Θ := noOracle) (by omega) wide (by omega) (b := R + 1)
      (fun o ho => (lists.yields.fits o ho).imp_left (·.mono hb)) (leads near) (fun _ => mem_finalReads)
      (r := (spelt (R + 1) s, mask (R + 1) s.length, fun _ : Fin ((R + 1) * 3) => (0 : Word), ()))
      (f := fun a l => (a.1, a.2.1, fun i : Fin ((R + 1) * 3) => bitW (l.getD i false), ())) (read := bitList)
      (record := fun x => (record x).map (x, ·)) (word := fun c => word c.1) (fun u => ?_) noted φ
    rw [same, answerOf_eq hb (y := fun w => u.getLsbD w.2) _ _ _ fun k hk => getD_finalReads (by omega)]
    simp [Stream.answer, lists.silent, Stream.outs]
  have among {τ write l} (begins : J.Begins write τ) (lists : J.Lists (write ++ l)) :
      {((K + 1) * ((R + 1) * 3) + (K + 1) * ((R + 1) * 3), 0, 3,
        l.flatMap (Order.plan (limit (R + 1) ((R + 1) * 3) (K + 1))))} ⊆ plans τ := by
    have rest := begins.code ▸ begins.leads.rest lists.yields
    have some : ∃ l b, Stream.Yields b τ.1 τ.2 l := ⟨l, _, rest⟩
    rw [Set.singleton_subset_iff, rest.flatMap_eq some.choose_spec.choose_spec rfl]
    simpa only [planAt, dite_eq_left some] using planned τ
  have heard (reports : J.reports) top ρ (hρ : IsPlacement 0 top ρ) p (y : _ × γ) l (events : l.map Prod.fst =
      eventsOf top p) (path : (rename ρ ((mapNames φ (⟦sample M (R + 1) T (K + 1) (coreOf M R T K)⟧
        ((), (), (), (), c, m.top, m.A, m.B, fun _ => (1 : Word), ())
        (spelt (R + 1) J.state, mask (R + 1) J.state.length, fun _ => (0 : Word), ()))).bind
          fun x => (record x).map (x, ·))).Path p y) :
      J.Heard (answerOf J.reports J.b y.1) l := by
    rw [den, rename_bind] at path
    obtain ⟨_, x, _, run, renamed, rfl⟩ := path_bind.1 path
    obtain ⟨_, paired, rfl⟩ := path_rename.1 renamed
    obtain ⟨_, recorded, rfl⟩ := path_map.1 paired
    obtain ⟨way, last, found, real, rfl, clears, seen⟩ :=
      Plot.exists_events (by omega) wide near (by omega) (fun _ => mem_finalReads.1) hρ run
    refine ⟨limit (R + 1) ((R + 1) * 3) (K + 1), (K + 1) * ((R + 1) * 3) + (K + 1) * ((R + 1) * 3), top, _, last, _,
      by omega, by omega, grows.way way, ?_, real, clears,
      by rw [events, eventsOf_append, seen, records _ _ _ recorded]⟩
    exact (answerOf_eq hb (y := fun w => found.getD w.2 false) _ _ _ fun _ _ => rfl).trans
      (by simp [Stream.answer, reports])
  refine (traced_bind_of_acts acts ((sample M (R + 1) T (K + 1) (coreOf M R T K)).isScoped _ _ :)
    (X := fun l x => J.Shows plans (bitList (word x)) l ∧
    ((∃ M μ, J.Reacts M μ) → J.Heard (answerOf J.reports J.b x) l)) fun top ρ hρ T hT p c path live =>
      ⟨fun Y out S => ⟨fun ⟨_, _, lists, run⟩ => InputTrial.following_mono (Set.subset_univ _)
        (any lists run top ρ hρ T hT p c path live), fun τ ⟨_, _, begins, lists, run⟩ =>
          InputTrial.following_mono (among begins lists) (any lists run top ρ hρ T hT p c path live)⟩,
      fun ⟨_, _, reacts⟩ => heard reacts.reports top ρ hρ p c _ (map_fst_annotate ..) path⟩).mono ?_
  rintro l c ⟨i, q, ne, recorded, all, way⟩
  refine ⟨_, q, recorded, .inr ⟨_, ⟨fun zero => ne ?_, same _ ▸ all, way⟩,
    fun _ e => (Option.some.inj e).symm⟩⟩
  have total := law (Pi.single (answerOf J.reports J.b (w i)) 1)
  rw [tsum_eq_single _ fun _ other => mul_eq_zero_of_right _ (Pi.single_eq_of_ne other _), zero, zero_mul, eq_comm,
    Finset.sum_eq_zero_iff] at total
  have none : amp i = 0 := by simpa using total i (Finset.mem_univ _)
  ext
  simp [none]

/-- The host runs a stream that fits, and its answer is recorded. -/
theorem traced_host (fits : J.Fits R T K) (h : Good m g) {s : Fin M → Word} (hs : g.Pts s J.raw)
    (room : g.top + (400 * R + 400) ≤ M + 1) (planned : ∀ τ, planAt R K τ ∈ plans τ) (out : Fin M → Word)
    (φ : noOracle.Hom (Rec ar))
    {record : Ctx.Val (.vec M :: Mem M) → Comp (Rec ar) γ}
    (records : ∀ y g' o, Good y.2 g' → g'.Pts y.1 (BinaryTree.bits o) → o.length ≤ R →
      ∀ p c, (record y).Path p c → ∀ ρ top,
      eventsOf top (Trace.rename ρ p) = (toWords (BitVec.ofFnLE fun i : Fin o.length => o[i])).map .note) :
    Traced fair 0 ((mapNames φ (⟦hostWith M (R + 1) T (K + 1) (coreOf M R T K)⟧ ((), (), (), (), s, ())
      (out, m))).bind record) fun l c => ∃ y g' o p, (record y).Path p c ∧
        Good y.2 g' ∧ g.Ext (400 * R + 400) g' ∧ g'.Pts y.1 (BinaryTree.bits o) ∧ J.following plans l (some o) := by
  obtain ⟨_, ψ, code, den, stored⟩ := den_hostWith (S := coreOf M R T K) h hs (by omega) out
  simp only [Stream.raw, hd_cons, tl_cons, unbits_bits, un_bits, un_ofUnary, raised_enc] at code den stored
  rw [den, mapNames_map, bind_map]
  refine (traced_answer (plans := plans) (fits.mono R.le_succ le_rfl le_rfl) h code (by omega) planned
    (fun x p c recorded => ?_) φ).mono ?_
  · obtain ⟨g', good, -, points⟩ := stored x
    exact records _ g' _ good points ((length_answerOf _).trans_le (min_le_of_left_le fits.1)) p c recorded
  · rintro l c ⟨x, p, recorded, shown⟩
    obtain ⟨g', good, ext, points⟩ := stored x
    exact ⟨_, g', _, p, recorded, good, ext.mono (by omega), points, shown⟩

end Long

/-! ## What the programs for long circuits show -/

/-- A call of a stream that carries out `R`, and the computation of the output, are a run of `R`. -/
theorem Stream.RunsOn.shown {Y : Type} {J : Stream} {out : List Bool → Y} {R : InputTrial Y} (h : J.RunsOn out R)
    {plans} {D : Display runSig (Sight ar)} (call : D.call J = (J.following plans).framed) {l o}
    (run : (J.run out).Shown D l o) :
    (R.within (fun x : BitVec J.b => out (bitList x)) (· ∈ (J.law.map out).support)).framed l o :=
  InputTrial.shown_run call (fun s _ shown => ⟨(PMF.mem_support_map_iff ..).2 ⟨s, shown.1, rfl⟩, shown.2.1.1 h⟩) run

/-- … by one of the plans for what remains when the input has been written. -/
theorem Stream.RunsAfter.shown {Y : Type} {J : Stream} {τ} {out : List Bool → Y} {R : InputTrial Y}
    (h : J.RunsAfter τ out R) {plans} {D : Display runSig (Sight ar)} (call : D.call J = (J.following plans).framed)
    {l o} (run : (J.run out).Shown D l o) :
    (R.within (fun x : BitVec J.b => out (bitList x)) (· ∈ (J.law.map out).support) (plans τ)).framed l o :=
  InputTrial.shown_run call (fun s _ shown => ⟨(PMF.mem_support_map_iff ..).2 ⟨s, shown.1, rfl⟩, shown.2.1.2 τ h⟩) run

/-- A call of a stream that sees its outcomes, and the computation of the output, are a way of the stream. -/
theorem Stream.Reacts.shown {Y : Type} {J : Stream} {M μ} (h : J.Reacts M μ) {out : List Bool → Y} {plans}
    {D : Display runSig (Sight ar)} (call : D.call J = (J.following plans).framed) {l o}
    (run : (J.run out).Shown D l o) :
    (Behavior.once fun y l => ∃ s, y = out s ∧ J.law s ≠ 0 ∧ J.Heard s l).framed l o := by
  simp only [Stream.run, Alg.Shown, call] at run
  obtain ⟨⟨first, l, rfl, idle, run⟩, rfl⟩ | ⟨_, s, _, ⟨first, l, rfl, idle, run⟩, ⟨rfl, result⟩, rfl⟩ := run
  · refine ⟨first, l, rfl, idle, ?_⟩
    obtain ⟨rfl, -⟩ | ⟨s, run, -⟩ := run
    exacts [.inl ⟨rfl, rfl⟩, .inr ⟨_, ⟨s, rfl, run.1, run.2.2 ⟨M, μ, h⟩⟩, nofun⟩]
  · obtain ⟨-, ⟨⟩⟩ | ⟨s', run, same⟩ := run
    obtain rfl := same s rfl
    exact ⟨first, l, List.append_nil _, idle, .inr ⟨_, ⟨s, rfl, run.1, run.2.2 ⟨M, μ, h⟩⟩, result⟩⟩

/-- Two computations after the call are one. -/
theorem Stream.shown_run_map {Y Z : Type} {J : Stream} {out : List Bool → Y} {f : Y → Z} {E : Type}
    {D : Display runSig E} {l o} (run : ((J.run out).bind fun y => .pure (f y)).Shown D l o) :
    (J.run fun s => f (out s)).Shown D l o := by
  obtain ⟨⟨run, -⟩ | ⟨l₁, s, _, run, ⟨rfl, -⟩, rfl⟩, rfl⟩ | ⟨_, y, _, first, ⟨rfl, result⟩, rfl⟩ := run
  · exact .inl ⟨run, rfl⟩
  · exact .inr ⟨l₁, s, [], run, ⟨rfl, nofun⟩, rfl⟩
  · obtain ⟨-, ⟨⟩⟩ | ⟨l₁, s, _, run, ⟨rfl, same⟩, rfl⟩ := first
    obtain rfl := same y rfl
    exact .inr ⟨l₁, s, [], run, ⟨rfl, result⟩, by simp⟩

/-- The fair bits come from Hadamard gates and measurements. -/
theorem Coins.shown {t} (h : Coins t) (n : ℕ) : ∃ (m : ℕ) (read : BitVec m → Fin n → Bool),
    ∀ {plans} {D : Display runSig (Sight ar)}, (∀ J, D.call J = (J.following plans).framed) → ∀ {l o},
      (t n).Shown D l o →
      ((Trial.coins n).closed.within read ⊤).framed l o :=
  have ⟨K, _, e, runs⟩ := h.follows n
  ⟨K.b, _, fun call _ _ run =>
    have ⟨first, l, e, idle, h, _⟩ := (runs (runs_coinJob n)).shown (call K) (Stream.shown_run_map (e ▸ run))
    ⟨first, l, e, idle, h, fun _ _ => trivial⟩⟩

theorem Stream.ans_of_behavior {J : Stream} {plans} {l : List (Sight ar)} {a} (h : J.following plans l (some a)) :
    runLaws.ans J a := by
  obtain ⟨-, ⟨⟩⟩ | ⟨s, shown, same⟩ := h
  exact ⟨_, rfl, same a rfl ▸ shown.1⟩

private theorem shown_stuck {S : Interface} {E α : Type} {D : Display S E} {l} {o : Option α}
    (run : Alg.stuck.Shown D l o) :
    l = [] ∧ o = none := by
  change Behavior.Rounds _ () l o at run
  generalize () = s at run
  induction run with
  | within h => exact ⟨h.1, rfl⟩
  | last h | ended h => cases h.2 _ rfl
  | more h _ ih => exact ⟨by rw [h.1, ih.1, List.append_nil], ih.2⟩

/-- `t q` is a run of a circuit in `R q`, or it does not halt. What remains of the stream after the writing of the input
is fixed by the kind of the circuit and the contents of the input register. -/
@[expose] def AnswersOn {S : Interface} (R : ∀ q, Set (InputTrial (S.Answer q))) (t : ∀ q, Alg runSig (S.Answer q))
    (kind : S.Query → ℕ := 0) : Prop :=
  ∃ τ : ℕ → Set (List Bool) → Stream.Rest, ∀ q, ∃ m read, ∀ plans l o,
    (t q).Shown (Long.display (Stream.following plans)) l o → Behavior.framed (fun l o => l = [] ∧ o = none ∨
      ∃ T ∈ R q, T.following (T.lookUp fun s => plans (τ (kind q) s)) (m := m) read l o) l o

namespace AnswersOn

variable {S S' : Interface} {R : ∀ q, Set (InputTrial (S.Answer q))} {R' : ∀ q, Set (InputTrial (S'.Answer q))}
  {t : ∀ q, Alg runSig (S.Answer q)} {t' : ∀ q, Alg runSig (S'.Answer q)} {kind : S.Query → ℕ} {kind' : S'.Query → ℕ}

/-- Each query is answered by a stream that carries out a circuit in `R q`, or not at all. -/
theorem of_runs [∀ q, Nonempty (S.Answer q)] {τ}
    (h : ∀ q, t q = .stuck ∨ ∃ T ∈ R q, ∃ J out, t q = Stream.run J out ∧ J.RunsUnder τ out T) : AnswersOn R t := by
  refine ⟨fun _ => τ, fun q => ?_⟩
  obtain e | ⟨T, mem, J, out, e, runs⟩ := h q <;> rw [e]
  · exact ⟨0, fun _ => Classical.ofNonempty, fun _ l _ run => ⟨[], l, rfl, nofun, .inl (shown_stuck run)⟩⟩
  · exact ⟨_, _, fun _ _ _ run =>
      have ⟨first, l, e, idle, shown, _⟩ := runs.shown rfl run
      ⟨first, l, e, idle, .inr ⟨T, mem, InputTrial.following_mono (fun _ => .inr) shown⟩⟩⟩

/-- More circuits and more plans are allowed. -/
private theorem widen {Y : Type} {A A' : Set (InputTrial Y)} (le : A ⊆ A') {page page'} (more : ∀ s, page s ⊆ page' s)
    {m} {read : BitVec m → Y} {l : List (Sight ar)} {o}
    (h : Behavior.framed (fun l o => l = [] ∧ o = none ∨ ∃ T ∈ A, T.following (T.lookUp page) read l o) l o) :
    Behavior.framed (fun l o => l = [] ∧ o = none ∨ ∃ T ∈ A', T.following (T.lookUp page') read l o) l o :=
  have ⟨first, l, e, idle, shown⟩ := h
  ⟨first, l, e, idle, shown.imp_right fun ⟨T, mem, seen⟩ =>
    ⟨T, le mem, InputTrial.following_mono (fun _ => .imp_right (more _ ·)) seen⟩⟩

/-- If there is only one kind of circuit, it may have any number. -/
theorem numbered (h : AnswersOn R t) (n : ℕ) : AnswersOn R t fun _ => n :=
  have ⟨τ, shows⟩ := h
  ⟨fun _ => τ 0, shows⟩

theorem add (h : AnswersOn R t kind) (h' : AnswersOn R' t' kind') (apart : ∀ q q', kind q ≠ kind' q') :
    AnswersOn (S := S ⊞ S') (Sum.rec R R') (Alg.either t t') (Sum.elim kind kind') := by
  classical
  obtain ⟨τ, shows⟩ := h
  obtain ⟨τ', shows'⟩ := h'
  let both := (Set.range kind).piecewise τ τ'
  have left q : τ (kind q) = both (kind q) := (Set.piecewise_eq_of_mem _ _ _ (Set.mem_range_self q)).symm
  have right q : τ' (kind' q) = both (kind' q) :=
    (Set.piecewise_eq_of_notMem _ _ _ (Set.mem_range.not.2 (not_exists.2 (apart · q)))).symm
  simp only [left, right] at shows shows'
  exact ⟨both, Sum.rec shows shows'⟩

theorem mono {R' : ∀ q, Set (InputTrial (S.Answer q))} {kind'} (h : AnswersOn R t kind) (le : ∀ q, R q ⊆ R' q)
    (same : ∀ q, kind q = kind' q := by exact fun _ => rfl) : AnswersOn R' t kind' :=
  funext same ▸ h.imp fun _ shows q => (shows q).imp fun _ => .imp fun _ h plans l o run =>
    widen (le q) (fun _ => subset_rfl) (h plans l o run)

/-- An execution with the answering procedures is one in which the calls are runs of the circuits. -/
theorem shown (h : AnswersOn R t kind) : ∃ (τ : ℕ → Set (List Bool) → Stream.Rest) (m : _) (read : _),
    ∀ {plans page} {α : Type} {u : Alg S α}, (u.Asks ⊤ fun q => ∀ s, plans (τ (kind q) s) ⊆ page q s) →
      ∀ {l o}, (u.subst t).Shown (Long.display (Stream.following plans)) l o →
        u.Shown (.onInputs R (m := m) read page) l o := by
  obtain ⟨τ, h⟩ := h
  choose m read shows using h
  exact ⟨τ, m, read, fun {plans _ _ _} listed _ _ run =>
    .of_subst (D := Long.display (Stream.following plans)) (ans' := ⊤) rfl (fun _ _ _ _ => trivial)
      (fun q asked l o run => widen subset_rfl (listed q asked) (shows q plans l o run)) run⟩

/-- Random bits come from Hadamard gates. -/
theorem coins {t} (h : Coins t) : AnswersOn (S := coinSig) (fun n => {(Trial.coins n).closed}) t :=
  ⟨default, fun n =>
    have ⟨_, _, shown⟩ := h.shown n (ar := .empty)
    ⟨_, _, fun _ _ _ run =>
      have ⟨first, l, e, idle, shown, _⟩ := shown (fun _ => rfl) run
      ⟨first, l, e, idle,
        .inr ⟨_, rfl, InputTrial.following_mono (fun _ _ => .inl (Set.range_const (ι := Unit))) shown⟩⟩⟩⟩

end AnswersOn

namespace Long

/-- Streams that are `ok` are seen as runs of the circuits that they carry out. -/
abbrev view (ok : Stream → Prop) (plans : Stream.Rest → Set QAct.Plan := fun _ => .univ) : View .empty runSig :=
  ⟨fun J => (J.following plans).framed, ⊤, runLaws.ans, ok⟩

theorem shownBy_host {L M R T K B : ℕ} (hB : B ≤ R) {plans : Stream.Rest → Set QAct.Plan}
    (planned : ∀ τ, planAt R K τ ∈ plans τ) :
    (view (Stream.Fits B T K) plans).ShownBy (noting.served L M R T K) ((), (), (), (), ()) 0 (400 * R + 400) :=
  View.shownBy_echo (Q := Stream) (H := host L M R T K) (B := Stream.following plans)
    (d := fun s => ⟦hostWith (Θ := noOracle) M (R + 1) T (K + 1)
    (coreOf M R T K)⟧ ((), (), (), (), s, ())) Stream.raw_injective (fun _ _ => enc_bits _) rfl le_rfl
    (fun w => by unpack w; run_proc [coreOf, host, hostOf])
    (fun _ _ _ _ _ fits good points room _ _ => traced_host (fits.mono hB le_rfl le_rfl) good points room planned _ _)
    fun _ _ _ shown => ⟨Stream.ans_of_behavior shown, Behavior.to_framed shown⟩

/-- The plan of the programs that run at the level `Λ`. -/
noncomputable def planOf (Λ : ℕ) : Stream.Rest → QAct.Plan :=
  planAt (mid.eval Λ) (width.eval Λ)

/-- The program with the recorder shows an execution of the text that its code carries out. -/
private theorem traced_den {plans : Stream.Rest → Set QAct.Plan} {t : Alg runSig (List Bool)} {c : BinaryTree}
    {a b j L K E : ℕ} (planned : ∀ τ, planOf (packed a b j L) τ ∈ plans τ) (h : Packs a b j L)
    (hc : 3 * textSize (hosted c) + 5 ≤ 2 ^ j) {μ : ℕ → Word} {input : List Word} (hμ : ∀ i < L, μ i = input.getD i 0)
    (sim : Sim runLaws.ans c (start L input) t K) (hn : 2 * (6 + K + (K + 1) * E) ≤ 2 ^ j)
    (asks : t.Asks runLaws.ans (Stream.Fits (2 ^ j) (2 ^ a) (2 ^ b))) :
    Traced ⊤ 0 (noting.den (hosted c) (packed a b j L) μ) fun l y => ∃ o,
      (t.Shown (.onMachine (Stream.following plans))).stopped.loose l (some o) ∧
      y = o.elim (fun _ => 0) (fun o => outWords _ (BinaryTree.bits o)) ∧
        (t.events (.on runLaws.ans) ≤ E → o ≠ none) := by
  obtain ⟨acts, cells, rounds, words⟩ := h.eval
  have shown := shownBy_host (L := low.eval (packed a b j L)) (M := rows (mid.eval (packed a b j L)))
    (R := mid.eval (packed a b j L)) (T := (Machine.lead .var).eval (packed a b j L)) (K := width.eval (packed a b j L))
    (B := 2 ^ j) (by omega) planned
  refine (View.matches_den (D := device) shown (by omega) (words.symm ▸ hμ)).mono ?_
  rw [acts, cells, words]
  rintro l y ⟨o, run, rfl⟩
  have ends := sim.shows (closed_withCalls fun _ => closed_framed (closed_once _)) (by omega) asks run
  obtain _ | v := o
  · exact ⟨none, Behavior.to_loose ends, rfl, fun events _ => sim.completes (by omega) asks events (by omega) run⟩
  · obtain ⟨s, rfl, -, shown⟩ := ends
    exact ⟨some s, Behavior.to_loose shown, by rw [enc_bits]; rfl, fun _ => nofun⟩

theorem sees_streams : Sees Stream.behavior :=
  ⟨fun _ _ _ => Stream.ans_of_behavior, fun packs code _ _ read sim rounds fits _ =>
    traced_den (fun _ => Set.mem_univ _) packs code read sim rounds fits⟩

/-- The plan is known from the level and from what remains of the stream when the input has been written. -/
theorem sees_planned (levels : Set ℕ) : Sees (Stream.following fun τ => (planOf · τ) '' levels) levels :=
  ⟨fun _ _ _ => Stream.ans_of_behavior, fun packs code _ _ read sim rounds fits level =>
    traced_den (fun τ => Set.mem_image_of_mem (planOf · τ) level) packs code read sim rounds fits⟩

end Long

end QL

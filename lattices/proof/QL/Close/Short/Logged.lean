/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Stacks.Given
import QL.Text.Alg.Compare.Costed
public import QL.Close.Short.WordView
public import QL.Host.Device.Source
public import QL.Host.Rounds.Resume
public import QL.Text.Alg.Cost.Spaced
import QL.Machine.Recorded.TraceSide
public import QL.Host.Stacks.Ready
import QL.Data.Basic.Prefix
import QL.Machine.Events.Occurs

/-! # The events of a classical run as the state of a valuation -/

public section

open scoped ENNReal

namespace QL.Tape

open Crypto Crypto.Comp ITree Machine

theorem _root_.QL.Machine.Agrees.says {β : Type} [Enc β] {m : ℕ} {r : BitVec m} {y : β}
    (h : Agrees (true :: Enc.bitsOf y) r) (lt : bitSize y < m) : Says r y := by
  refine List.prefix_iff_getElem.2 ⟨by simpa using lt, fun j hj => ?_⟩
  rw [List.getElem_ofFn, h j ((Nat.le_of_lt_succ hj).trans_lt lt) hj, List.getD_eq_getElem _ _ hj]

variable {Ω α β : Type} {ar : Arity Ω Empty} (on : List (Sight ar) → Prop)
  (T : Set (List (Event ar)))

/-- The events `μ`, then the event `e`, among the runs `T`. -/
@[expose] def sighted (μ : List (Sight ar)) (e : Event ar) : List (Sight ar) := μ ++ [(e, {r | μ.map (·.1) ++ r ∈ T})]

/-- The worst answer that keeps the events `on` counts, and is added to them; acts on qubits are not valued. -/
@[expose] noncomputable def logging : FnT (effSig (Rec ar)) (List (Sight ar))
  | ⟨.call o, q⟩, f, μ => ⨆ (a) (_ : on (sighted T μ (.ofExchange ⟨o, q, a⟩))),
      f a (sighted T μ (.ofExchange ⟨o, q, a⟩))
  | ⟨.abort, _⟩, _, _ => 0
  | _, _, _ => ⊤

variable {on T} {goal : Transcript ar} {t : Comp (Rec ar) α} {f : α → List (Sight ar) → ℝ≥0∞}
  {μ l : List (Sight ar)} {c : ℝ≥0∞}

theorem _root_.QL.Toward.mem (h : Toward goal (μ ++ l)) {e} (he : .call e ∈ l.map (·.1)) : e ∈ goal :=
  h.subset (mem_exchanges.2 (by rw [List.map_append]; exact List.mem_append_right _ he))

theorem good_logging : (logging on T).Good ⊤ := .of_apply fun ⟨e, q⟩ f g c le μ => by
  cases e
  case call o =>
    refine iSup₂_le fun a h => (le a trivial _).trans (add_le_add_right ?_ _)
    exact le_iSup₂_of_le a h le_rfl
  case abort => exact zero_le
  all_goals exact le_top.trans_eq (add_top _).symm

private theorem annotate_eq (es : List (Event ar)) : annotate T es = es.foldl (sighted T) [] := by
  induction es using List.reverseRecOn with
  | nil => rfl
  | append_singleton es e ih =>
    rw [List.foldl_concat, ← ih, annotate_append, sighted, map_fst_annotate]
    simp [annotate]

/-- A path toward the goal counts. -/
private theorem le_val_logging {p a top} (path : t.Path p a) (h : exchanges (μ.map (·.1) ++ eventsOf top p) <+: goal) :
    f a ((eventsOf top p).foldl (sighted T) μ) ≤ val (logging (Toward goal) T) t f μ := by
  induction path generalizing μ top with
  | done => rfl
  | @ask e q k r p _ _ ih =>
    cases e with
    | call o =>
      have later : exchanges ((sighted T μ (.ofExchange ⟨o, q, r⟩)).map (·.1) ++ eventsOf top p) <+: goal := by
        rwa [sighted, List.map_append, List.append_assoc]
      exact le_iSup₂_of_le r (((List.prefix_append ..).filterMap _).trans later) (ih later)
    | abort => exact r.elim
    | _ => exact le_top

/-- Only these paths count, with their events. -/
theorem val_logging_le (classical : t.Classical) (h : ∀ p a l, t.Path p a → l.map (·.1) = eventsOf 0 p →
    (on μ → on (μ ++ l)) → f a (μ ++ l) ≤ c) : val (logging on T) t f μ ≤ c := by
  induction t, classical using Classical.effect_induction generalizing μ with
  | done a => simpa using h [] a [] (.done _) rfl (by simp)
  | abort => exact zero_le
  | call _ _ _ _ ih =>
    refine iSup₂_le fun a ok => ih a fun p b l path events toward => ?_
    rw [sighted, List.append_assoc] at toward ⊢
    exact h _ b _ (.ask a path) (by exact congrArg (List.cons _) events) fun _ => toward ok

/-- A classical computation that does not call the recorder shows its calls. -/
theorem calls_heard {u : Comp ar.qsig α} (classical : u.Classical) {p a} (path : (mapNames (beside ar) u).Path p a) :
    ∃ p', u.Path p' a ∧ eventsOf 0 p = (Trace.exchanges p').map .call := by
  induction u, classical using Classical.effect_induction generalizing p with
  | done => cases path; exact ⟨_, .done _, rfl⟩
  | abort => exact (not_path_abort path).elim
  | call _ _ _ _ ih =>
    obtain ⟨r, p, rfl, rest⟩ := path_ask.1 path
    obtain ⟨_, inner, calls⟩ := ih r rest
    exact ⟨_, .ask _ inner, congrArg (List.cons _) calls⟩

/-- Each coin is shown with its word. -/
theorem coins_heard {n p ws} (path : (mapNames (beside ar.withCoin) (coinWords ar n)).Path p ws) :
    eventsOf 0 p = ws.map (fun x => .call ⟨none, (0 : BitVec 0), x⟩) ∧ ws.length = n := by
  induction n generalizing p ws with
  | zero => cases path; exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨r, p, rfl, rest⟩ := path_ask.1 path
    beta_reduce at rest
    rw [mapNames_map] at rest
    obtain ⟨ws, inner, rfl⟩ := path_map.1 rest
    exact ⟨congrArg (List.cons _) (ih inner).1, congrArg (· + 1) (ih inner).2⟩

/-- The words of a value are a record. -/
theorem keeps_logging {S : Interface} {D : Display S (Sight ar)} (hD : D.Closed) (notes : D.note = Display.plain.note)
    {X : Outside ar.qsig} : @Keeps _ _ _ _ X.loud (logging on T) (hD.marking ⊤) := fun v f μ => by
  have sent (ws : List Word) μ : ∃ l, l.map (·.1) = ws.map .note ∧
      val (logging on T) (each X.loud.keep ws) (fun _ => f) μ ≤ f (μ ++ l) := by
    induction ws generalizing μ with
    | nil => exact ⟨[], rfl, by simp [each]⟩
    | cons a ws ih =>
      obtain ⟨l, events, le⟩ := ih (sighted T μ (.note a))
      exact ⟨(.note a, _) :: l, congrArg (List.cons _) events,
        iSup₂_le fun _ _ => le.trans_eq (congrArg f (List.append_assoc ..))⟩
  obtain ⟨l, events, le⟩ := sent (pack v.prefixCode) μ
  refine le.trans (le_iSup₂_of_le () l (le_iSup_of_le ⟨trivial, ?_⟩ le_add_self))
  exact notes ▸ ⟨[], l, rfl, idle_nil, .inr ⟨(), wordsOf_eq v ▸ events, fun _ _ => rfl⟩⟩

/-- The coins are shown as the trusted display says. -/
theorem coins_shown {n p ws} (path : (mapNames (beside ar.withCoin) (coinWords ar n)).Path p ws)
    {l : List (Sight ar.withCoin)} (events : l.map (·.1) = eventsOf 0 p) :
    Display.coin.call n l (some fun i : Fin n => (unpack ws).getD (64 * i) false) := by
  obtain ⟨seen, rfl⟩ := coins_heard path
  refine ⟨[], l, rfl, idle_nil, ws, events.trans seen, le_rfl, ?_⟩
  rintro _ ⟨⟩
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [List.getElem_ofFn, getD_unpack, List.getElem_map, Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod_right,
    List.getD_eq_getElem]

theorem val_logging_coins {on T} (n) {ok : (Fin n → Bool) → Prop} (any : ∀ a, ok a) (f μ) :
    val (logging on T) (mapNames (beside ar.withCoin) (coinWords ar n))
      (fun ws => f fun i : Fin n => (unpack ws).getD (64 * i) false) μ ≤ (Display.coin.call n).worth ok ⊤ f μ :=
  val_logging_le ((classical_coinWords _ n).mapNames _) fun _ _ l path events _ =>
    le_iSup₂_of_le _ l (le_iSup_of_le ⟨any _, coins_shown path events⟩ le_add_self)

/-- A record makes no exchange. -/
theorem toward_note (v : BinaryTree) (h : Toward goal μ) (note : (Display.plain (ar := ar)).note v l (some ())) :
    Toward goal (μ ++ l) := by
  obtain ⟨first, l, rfl, idle, ⟨-, ⟨⟩⟩ | ⟨_, words, -⟩⟩ := note
  have none : exchanges ((first ++ l).map (·.1)) = [] := by
    rw [exchanges_idle_append idle, words]
    simp [exchanges]
  rwa [Toward, exchanges_seen_append, none, List.append_nil]

/-- The value of a run bounds what each of its paths pays, with the events that it shows. -/
theorem Priced.path_le {P : Prog (Adjoin Ω) Empty} {ps input M τ F B n p l}
    (h : Priced P ps input M (logging (Toward (exchanges (eventsOf 0 p))) T) τ F [] B)
    (path : (P.tree (Rec ar) 0 0 (.start ps input) n).Path p l) :
    pay M τ F (some l.1, l.2) (annotate T (eventsOf 0 p)) ≤ B :=
  annotate_eq _ ▸ (le_val_logging (top := 0) (path_tree_iff.1 path) (by exact List.prefix_rfl)).trans (h n)

variable [DecidableEq Ω] [Enc β] {fair : Exchange ar.inLen ar.outLen → Prop} {P : Prog (Adjoin Ω) Empty} {ps : List ℕ}
  {input : List Word} {m : ℕ} {B : Behavior (Sight ar) β}

/-- No fair run ends with events that `B` does not allow, unless its exchanges are `Z`; an output is read if it fits. -/
theorem Priced.executes_fitting [Withheld none P] {Z}
    (h : ∀ T goal, (∀ e ∈ goal, fair e) → ¬Z goal → ∃ M, Priced P ps input M (logging (Toward goal) T) 0
      (fun l μ => said (fun y => fine (B μ (some y))) l) [] 0) :
    Executes ar fair ps input (QL.silence P) (B.unless Z) (m := m) fun r o => ∀ y ∈ o, bitSize y < m → Says r y := by
  refine Exhibits.executes ?_
  rintro T - p r ⟨fuel, path⟩ live
  by_cases out : Z (exchanges (eventsOf 0 p))
  · exact ⟨_, [], none, (List.append_nil _).symm, idle_nil, .inr ⟨rfl, by rwa [map_fst_annotate]⟩, nofun⟩
  obtain ⟨_, run, rfl⟩ := path_map.1 path
  obtain ⟨M, priced⟩ := h T (exchanges (eventsOf 0 p)) (fun e he => live.fair e (mem_exchanges.1 he)) out
  have paid := pay_lt ((priced.path_le run).trans_lt zero_lt_one)
  obtain ⟨y, shows, good⟩ := exists_shows (le_add_self.trans_lt paid.2)
  have shown := by_contra fun bad => not_top_lt (fine_of_not bad ▸ good)
  exact ⟨_, [], some y, (List.append_nil _).symm, idle_nil, .inl ⟨y, rfl, shown⟩,
    fun _ e => Option.some.inj e ▸ shows.says⟩

/-- The same if all outputs fit. -/
theorem Priced.executes_unless [Withheld none P] {Z}
    (h : ∀ T goal, (∀ e ∈ goal, fair e) → ¬Z goal → ∃ M, Priced P ps input M (logging (Toward goal) T) 0
      (fun l μ => said (fun y => fine (B μ (some y) ∧ bitSize y < m)) l) [] 0) :
    Executes ar fair ps input (QL.silence P) (B.unless Z) (m := m) fun r o => ∀ y ∈ o, Says r y := by
  refine (Priced.executes_fitting (B := fun l o => B l o ∧ ∀ y ∈ o, bitSize y < m) (Z := Z) fun T goal good right =>
    by simpa using h T goal good right).mono ?_
  rintro l _ r (⟨y, ⟨⟩, shown, short⟩ | ⟨⟨⟩, out⟩) spelt
  · exact ⟨_, Behavior.to_loose (.inl ⟨y, rfl, shown⟩), fun _ e => spelt _ e (short _ e)⟩
  · exact ⟨_, Behavior.to_loose (.inr ⟨rfl, out⟩), nofun⟩

theorem _root_.QL.Executes.of_unless {P : Prog Ω Empty}
    (h : Executes ar fair ps input P (B.unless ⊥) (m := m) fun r o => ∀ y ∈ o, Says r y) :
    Executes ar fair ps input P B (m := m) Says := h.mono <| by
  rintro l _ r (⟨y, ⟨⟩, shown⟩ | ⟨-, ⟨⟩⟩) spelt
  exact ⟨y, ⟨l, [], by simp, idle_nil, shown⟩, spelt y rfl⟩

theorem Priced.executes [Withheld none P]
    (h : ∀ T goal, (∀ e ∈ goal, fair e) → ∃ M, Priced P ps input M (logging (Toward goal) T) 0
    (fun l μ => said (fun y => fine (B μ (some y) ∧ bitSize y < m)) l) [] 0) :
    Executes ar fair ps input (QL.silence P) B (m := m) Says :=
  (Priced.executes_unless fun T goal good _ => h T goal good).of_unless

variable {S : Interface} [Enc α] (fair) (D : Display S (Sight ar)) (ans : AllowedAnswers S)

/-- Given `x`, the program executes `u`, and every text that differs from it by costs only. -/
@[expose] def Performs (P : Prog Ω Empty) (x : α) (u : Alg S β) : Prop :=
  ∀ t, Alg.Mimics ans u t → BehavesOn fair P x (t.Shown D)

/-- The same as `Performs`, as long as no call shows `bad` events. -/
@[expose] def Obeys (bad : S.Query → List (Sight ar) → Prop) (P : Prog Ω Empty) (x : α) (u : Alg S β) : Prop :=
  ∀ t, Alg.Mimics ans u t → ∃ m, Executes ar fair [(wordsOf x).length] (wordsOf x) P
    ((t.Shown (D.within ans)).unless (Misled fair D ans bad t)) (m := m) fun r o => ∀ y ∈ o, Says r y

variable {D} in
/-- What is worth nothing for `u` under `E goal` is worth nothing for the runs of `P` toward `goal`. -/
@[expose] def Traced (closed : D.Closed) (P : Prog (Adjoin Ω) Empty) (x : α) (u : Alg S β)
    (E : Transcript ar → FnT S (List (Sight ar))) : Prop :=
  ∀ T goal, (∀ e ∈ goal, fair e) → ∀ f, @Alg.wp _ _ _ _ (closed.marking ⊤) (E goal) 0 _ u f [] = 0 →
    ∃ M, Priced P [(wordsOf x).length] (wordsOf x) M (logging (Toward goal) T) 0 (fun l μ => said (f · μ) l) [] 0

/-- The calls of `t`, answered by `h` through the outside `X`, are shown as `D` says; `E` values them. -/
structure Displays [SigBig S] {G : Type} (X : Outside ar.qsig) (t : Alg S β) (h : ∀ q, Alg (rawSig G) (S.Answer q))
    (rans : AllowedAnswers (rawSig G)) (a : ℕ) (E : Transcript ar → FnT S (List (Sight ar)) := fun _ => D.fn ans ⊤) :
    Prop where
  closed : D.Closed
  notes : D.note = Display.plain.note
  worth : ∀ T goal, (∀ e ∈ goal, fair e) →
    @Worth _ _ _ _ _ _ _ _ X.loud (logging (Toward goal) T) 0 ans t h rans a (E goal) (closed.marking ⊤)

section
variable {fair ans} {S' : Interface} {D} {D' : Display S' (Sight ar)} {ans : AllowedAnswers (S ⊞ S')}
  {P : Prog Ω Empty} {x : α} {u : Alg S β} {told : List ℕ}

omit [Enc β] in
/-- What is known of the answers is forgotten. -/
theorem _root_.QL.Executes.of_within {ans : AllowedAnswers S} {input m spells}
    (run : Executes ar fair told input P (u.Shown (D.within ans)) (m := m) spells) :
    Executes ar fair told input P (u.Shown D) (m := m) spells := run.mono fun _ o _ shown spelt =>
  ⟨o, Behavior.to_loose (shown.mono (D := D.within ans) (fun _ _ _ => And.left) fun _ _ _ => id), spelt⟩

/-- A text that makes calls of the first kind only. -/
theorem Performs.of_inl (h : Performs fair (D.add D') ans P x u.inl) :
    Performs fair D (fun q => ans (.inl q)) P x u := fun t same =>
  (h t.inl (same.subst (fun _ _ _ => id) fun _ _ => .refl)).imp fun _ run => run.mono fun _ a _ shown spelt =>
    ⟨a, Behavior.to_loose (shown.of_subst (D := D.add D') (ans' := ⊤) rfl (fun _ _ _ _ => trivial) fun _ _ _ _ => id),
      spelt⟩

end

end QL.Tape

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Texts.Compose
public import QL.Algo.Problems.Reduction
import QL.Run.Texts.Repeat
public import QL.Close.Words.Shapes
public import QL.P02.PartTwo.Texts
import QL.Close.Format.Until
import QL.Close.Short.ToPoly
import QL.Text.Alg.Value.Compute

/-! # Paper 2, Corollary 17.5: probabilistic reductions and their composition -/

public section

namespace QL.P02.Five

open Common Alg Machine
open scoped ENNReal

/-- A reduction for solvers whose answers are read up to `solBd g`. -/
abbrev Rdx (Γ : Ctx) {I J V W : Γ.ι → Type} [∀ i, Enc (I i)] [∀ i, Enc (J i)] [∀ i, Enc (V i)] [∀ i, Enc (W i)]
    (A : ∀ i, Search (I i) fun _ => V i) (B : ∀ i, Search (J i) fun _ => W i) (g : Γ.ι → ℕ)
    (r : ∀ i, I i → Alg (Ask (J i) fun _ => W i) (Option (V i))) : Prop := Reduction Γ A B (fun i => solBd (g i)) r

variable {Γ : Ctx} {I I' J K V V' W X : Γ.ι → Type} [∀ i, Enc (I i)] [∀ i, Enc (I' i)] [∀ i, Enc (J i)] [∀ i, Enc (K i)]
  [∀ i, Enc (V i)] [∀ i, Enc (V' i)] [∀ i, Enc (W i)] [∀ i, Enc (X i)] {A : ∀ i, Search (I i) fun _ => V i}
  {A' : ∀ i, Search (I' i) fun _ => V' i} {B : ∀ i, Search (J i) fun _ => W i} {C : ∀ i, Search (K i) fun _ => X i}
  {g g' : Γ.ι → ℕ} {r : ∀ i, I i → Alg (Ask (J i) fun _ => W i) (Option (V i))}
  {s : ∀ i, J i → Alg (Ask (K i) fun _ => X i) (Option (W i))}

/-! ## What the runs show -/

section
variable {J W α β : Type} {ok : J → Prop} {t : Alg (Ask J fun _ => W) α}
  {r : ∀ {E}, Display (Ask J fun _ => W) E → Behavior E α}

variable (ok t r) in
/-- The complete executions of `t` are executions in `r`, also if the calls with queries in `ok` show more. -/
@[expose] def Plays : Prop := ∀ {E} (D D' : Display (Ask J fun _ => W) E), D.Closed → D.note = D'.note →
  (∀ q, Sum.elim ⊤ ok q → ∀ l a, D.call q l (some a) → D'.call q l (some a)) →
    ∀ l a, t.Shown D l (some a) → r D' l (some a)

namespace Plays

/-- A text plays its own executions. -/
theorem text (asks : t.Asks ⊤ (Sum.elim ⊤ ok)) : Plays ok t t.Shown := fun _ _ _ notes calls _ _ run =>
  Shown.of_subst_some (g := .ask) notes (fun _ _ _ _ => trivial) (fun q asked => calls q (asks q asked))
    (by rwa [subst_ask])

theorem map (h : Plays ok t r) (f : α → β) :
    Plays ok (t.bind fun a => .pure (f a)) fun D => (r D).mapOut f := fun D D' closed notes calls l _ run =>
  have ⟨a, run, e⟩ := shown_map.1 run
  ⟨some a, h D D' closed notes calls l a run, congrArg some e⟩

/-- The calls of a text are served by texts that play. -/
theorem via {J' W' : Type} [Enc W'] {ok' : J' → Prop} {t : Alg (Ask J' fun _ => W') α} {bd : J' → ℕ}
    {r : ∀ {E}, Display (Ask J' fun _ => W') E → Behavior E α} {s : J' → Alg (Ask J fun _ => W) (Option W')}
    {s' : J' → ∀ {E}, Display (Ask J fun _ => W) E → Behavior E (Option W')} (h : Plays ok' t r)
    (hs : ∀ x, ok' x → Plays ok (s x) (s' x)) : Plays ok (t.via bd s) fun D => r (served D bd (s' · D)) := by
  intro E D D' closed notes calls l a run
  refine h _ (served D' bd _) (closed.carried (serve bd s)) notes ?_ l a
    (Shown.of_subst_some (D := D) (g := serve bd s) rfl (fun _ _ _ _ => trivial) (fun _ _ _ _ => id) run)
  rintro (k | x) hq l a run
  · exact calls (.inl k) trivial l a run
  · obtain ⟨_, _, _, ticked, rest, rfl⟩ := shown_bind.1 run
    cases ticked with
    | more round => cases round.2 _ rfl
    | last round =>
    obtain rfl := round.1
    exact map (hs x hq) (clip (bd x)) D D' closed notes calls _ a rest

end Plays

end

/-! ## Deterministic reductions that are stopped at a bound -/

section
variable {α I J V W : Type} {N g : ℕ} {test : I → W → Bool} {cost : I → W → ℚ} {s : I → J}
  {A : Search I fun _ => W} {B : Search J fun _ => W} {p : ℝ}

/-- The answers on which a run that is stopped at `N` goes on. -/
@[expose] def Within [Enc I] [Enc W] (N : ℕ) (test : I → W → Bool) : AllowedAnswers (askSig I fun _ => W) :=
  fun q o => leafCount q ≤ N ∧ ∃ y ∈ o, leafCount y ≤ N ∧ test q y

/-- Solutions. -/
@[expose] def Right (A : Search I fun _ => W) : AllowedAnswers (askSig I fun _ => W) :=
  fun q o => A.IsInstance q ∧ ∃ y ∈ o, A.IsSolution q y

/-- The call `q` to `A` is answered by solutions of `B` for `s q`, which can be ranked. -/
structure Answers (A : Search I fun _ => W) (B : Search J fun _ => W) (s : I → J) (test : I → W → Bool)
    (cost : I → W → ℚ) : Prop where
  inst : ∀ q, A.IsInstance q → B.IsInstance (s q)
  sol : ∀ q y, A.IsInstance q → B.IsSolution (s q) y → A.IsSolution q y
  ranked : A.Ranked test cost

/-- No answer, or a short one that passes the test. -/
@[expose] def Passes [Enc W] (N : ℕ) (test : I → W → Bool) : AllowedAnswers (askSig I fun _ => W) :=
  fun q o => ∀ y ∈ o, leafCount y ≤ N ∧ test q y

variable {ans ans' : AllowedAnswers (askSig I fun _ => W)}

private theorem passes_clip [Enc W] {q o} (passes : ∀ y ∈ o, test q y) : Passes N test q (clip N o) := fun y clipped =>
  have ⟨given, short⟩ := Option.filter_eq_some_iff.1 clipped
  ⟨of_decide_eq_true short, passes y given⟩

private theorem asks_inr {t : Alg (askSig I fun _ => W) V} {ok : I → Prop} {p : ℕ → Prop} (asks : t.Asks ans ok) :
    t.inr.Asks (AllowedAnswers.add (S := coinSig) ⊤ ans) (Sum.elim p ok) :=
  .subst (fun _ _ => id) asks fun _ h => .ask h

/-- The answers in `ans` to the queries of at most `N` bits; the other queries are not answered. -/
private def Guarded [Enc I] (N : ℕ) (ans : AllowedAnswers (askSig I fun _ => W)) :
    AllowedAnswers (askSig I fun _ => W) :=
  fun q o => if N < leafCount q then o = none else ans q o

private theorem Guarded.some [Enc I] {q y} (h : Guarded N ans q (some y)) : leafCount q ≤ N ∧ ans q (some y) := by
  unfold Guarded at h
  split_ifs at h with long
  exact ⟨not_lt.1 long, h⟩

private theorem sure_guarded [Enc I] (q : I) : (tick.bind fun _ =>
    if N < leafCount q then .pure none else ask (S := askSig I fun _ => W) q).Sure ans (Guarded N ans q) := by
  rintro _ ⟨_, -, out⟩
  unfold Guarded
  dsimp only at out
  split_ifs at out ⊢ <;> exact out

private theorem within_of_passes [Enc I] [Enc W] (q y) (h : Guarded N (Passes N test) q (some y)) :
    Within N test q (some y) :=
  ⟨h.some.1, y, rfl, h.some.2 y rfl⟩

private theorem asks_halting [Enc I] {t : Alg (askSig I fun _ => W) (Option V)} {ok : I → Prop}
    (le : ∀ q y, Guarded N ans q (some y) → ans' q (some y)) (asks : t.Asks ans' ok) :
    (halting t N).Asks ans fun q => ok q ∧ leafCount q ≤ N := by
  refine .subst sure_guarded (asks_answered le asks) fun q h =>
    .bind (fun _ h => (not_asked_tick h).elim) fun _ _ => ?_
  split_ifs with long
  exacts [.pure, .ask ⟨h, not_lt.1 long⟩]

private theorem sure_relayed [Enc W] (le : ∀ q o, ans q o → ans' q (clip N o)) :
    ∀ q, (relayed N q).Sure ans (AllowedAnswers.add (S := coinSig) ⊤ ans' q) := by
  rintro (_ | q) _ ⟨_, -, out⟩
  · trivial
  obtain ⟨o, answer, rfl⟩ := out
  exact le q o answer

private theorem asks_relayed [Enc W] {ok : I → Prop} : ∀ q, Sum.elim ⊤ ok q → (relayed (W := W) N q).Asks ans ok := by
  refine fun q h => .bind (fun _ h => (not_asked_tick h).elim) fun _ _ => ?_
  obtain _ | q := q
  exacts [.pure, .bind (.ask h) fun _ _ => .pure]

variable [Enc I] [Enc W] [Enc α] [Enc V] {Q : Timed} {a : α} {t : Alg (askSig I fun _ => W) (Option V)}

/-- A call takes a step. -/
private theorem calls_run :
    (Q.run V W I a).wp ((Laws.on ans).fn 1) 0 0 ≤ (Q.prog.time (wordsOf a).length 0 + 1 : ℕ) := by
  refine le_trans (wp_subst_le_on (T := 1) (good_on ..)
    (fun q _ => sure_relayed (ans' := ⊤) (fun _ _ _ => trivial) q) (fun q _ => ?_) _)
    ((PolyOracleProgram.wp_clocked_le fun _ => le_rfl).trans_eq (mul_one _))
  refine wp_tick_le.trans ((zero_add _).trans_le ?_)
  obtain _ | q := q
  exacts [zero_le, wp_ask_le ..]

variable (Q a t A test) in
/-- The program carries out `t` up to the stop, and solutions are short and pass the test. -/
structure Stops : Prop where
  carries : CarriesOn Q.prog 0 a (fun _ => Q.bound a) (AllowedAnswers.add (S := coinSig) ⊤ (Passes (Q.bound a) test))
    (halting t (Q.bound a)).inr false
  sizes : t.Asks (Right A) fun q => leafCount q ≤ Q.bound a ∧ ∀ y, A.IsSolution q y → leafCount y ≤ Q.bound a ∧ test q y

theorem Stops.of_ranked (carries : CarriesOn Q.prog 0 a (fun _ => Q.bound a)
      (AllowedAnswers.add (S := coinSig) ⊤ (Passes (Q.bound a) test)) (halting t (Q.bound a)).inr false)
    (sizes : t.Asks (Right A) fun q => A.IsInstance q ∧ leafCount q ≤ Q.bound a ∧
      ∀ y, A.IsSolution q y → leafCount y ≤ Q.bound a) (ranked : A.Ranked test cost) : Stops test A Q a t :=
  ⟨carries, sizes.mono fun q ⟨inst, short, small⟩ => ⟨short, fun y sol => ⟨small y sol, (ranked q y inst sol).1⟩⟩⟩

theorem Stops.reduces (stops : Stops test A Q a t) : Q.Reduces a t A test := by
  have : OracleClass.Total (O := fun _ : I => W) fun q => {μ | ∀ o ∈ μ.support, ∀ y ∈ o, test q y} :=
    ⟨fun _ => ⟨.pure none, by simp⟩⟩
  refine ⟨stops.carries.noCoin rfl, stops.carries.echoes.halts, stops.carries.executes ?_, stops.sizes⟩
  rintro (_ | q) - o ho
  · trivial
  obtain ⟨μ, passes, o, mem, rfl⟩ := askLaws_ans_inr.1 ho
  exact passes_clip (passes o mem)

section
variable [Enc.Injective I] [Enc.Injective V] (stops : Stops test A Q a t)
  (passes : ∀ q o, ans' q o → Passes (Q.bound a) test q o)
include stops passes

private theorem Stops.asks {ok} (asks : (halting t (Q.bound a)).Asks ans' ok) :
    (Q.prog.clocked (fun _ : I => W) V 0 a).Asks (AllowedAnswers.add (S := coinSig) ⊤ ans') (Sum.elim ⊤ ok) :=
  stops.carries.echoes.asks (fun _ _ => trivial) (fun q _ => passes q) (fun q o ho y hy => (passes q o ho y hy).1)
    (asks_inr asks)

private theorem Stops.asks_run {ok} (le : ∀ q o, ans q o → ans' q (clip (Q.bound a) o))
    (asks : (halting t (Q.bound a)).Asks ans' ok) : (Q.run V W I a).Asks ans ok :=
  .subst (sure_relayed le) (stops.asks passes asks) asks_relayed

private theorem Stops.sure_run {P} (le : ∀ q o, ans q o → ans' q (clip (Q.bound a) o))
    (sure : (halting t (Q.bound a)).Sure ans' P) : (Q.run V W I a).Sure ans P :=
  .subst (sure_relayed le) (stops.carries.echoes.sure (fun _ _ => trivial) (fun q _ => passes q)
    (fun q o ho y hy => (passes q o ho y hy).1) (.subst (fun _ _ => id) sure))

omit passes

/-- If the answers pass the test, then the queries are short queries of `t`. -/
private theorem Stops.asks_tested {ok} (passes : ∀ q o, ans q o → ∀ y ∈ o, test q y)
    (asks : t.Asks (Within (Q.bound a) test) ok) : (Q.run V W I a).Asks ans fun q => ok q ∧ leafCount q ≤ Q.bound a :=
  stops.asks_run (fun _ _ => id) (fun q o answer => passes_clip (passes q o answer))
    (asks_halting within_of_passes asks)

/-- If all answers are solutions, then the run is that of `t`. -/
private theorem Stops.right (tested : ∀ q y, A.IsInstance q → A.IsSolution q y → test q y) :
    (Q.run V W I a).Sure (Right A) (t.Out (Right A)) ∧ (Q.run V W I a).Asks (Right A) (t.Asked (Right A)) := by
  let read : AllowedAnswers (askSig I fun _ => W) := fun q o => ∃ o', Right A q o' ∧ clip (Q.bound a) o' = o
  have passes q o : read q o → Passes (Q.bound a) test q o := by
    rintro ⟨_, ⟨inst, y, rfl, sol⟩, rfl⟩
    exact passes_clip fun _ e => Option.some.inj e ▸ tested q y inst sol
  have right q y (h : Guarded (Q.bound a) read q (some y)) : Right A q (some y) :=
    have ⟨_, right, clipped⟩ := h.some.2
    (Option.filter_eq_some_iff.1 clipped).1 ▸ right
  have given q (asked : t.Asked (Right A) q) : ¬Guarded (Q.bound a) read q none := by
    obtain ⟨fits, small⟩ := stops.sizes q asked
    rw [Guarded, ite_eq_right fits.not_gt]
    rintro ⟨_, ⟨-, y, rfl, sol⟩, clipped⟩
    exact (small y sol).1.not_gt (by simpa [clip] using clipped)
  exact ⟨stops.sure_run passes (fun _ o right => ⟨o, right, rfl⟩)
      (.subst sure_guarded (sure_answered right given fun _ => id)),
    stops.asks_run passes (fun _ o right => ⟨o, right, rfl⟩) ((asks_halting right fun _ => id).mono fun _ => And.left)⟩

end

/-- CONSISTENCY of `Timed.Reduces`: what the host writes for an answer that passes the test, or for no answer, is an
exchange on which the program is bound to its text, whatever the word for the query holds. -/
theorem fair_writeAns [Enc.Injective I] [Enc.Injective W] {w : ℕ} (word : BitVec w) {o : Option W}
    (passes : ∀ q, IsQuery word q → ∀ y ∈ o, test q y) :
    OracleClass.Fair (O := fun _ : I => W) (fun q => {μ | ∀ o ∈ μ.support, ∀ y ∈ o, test q y}) w
      ⟨some none, word, writeAns w o⟩ := fun q spelt =>
  ⟨.pure o, by simpa using passes q spelt, o, by simp, fun _ => holds_writeAns.trans and_comm⟩

omit [Enc I] [Enc W] [Enc V] in
theorem Right.solves {q o} (h : Right A q o) : A.ans q o := fun _ => h.2

omit [Enc I] [Enc V] in
/-- All `T` repetitions of a call fail with probability at most `(1 - p)^T`. -/
private theorem prob_repeated [Enc J] {T q} (h : Answers A B s test cost) (fits : B.Fits (solBd g))
    (hq : A.IsInstance q) :
    ((best T (test q) (cost q) (query (s q))).prob (askLaws (solBd g) (B.spec p)) (¬Right A q ·)) ≤
      .ofReal (1 - p) ^ T := by
  have one : ((query (s q)).prob (askLaws (solBd g) (B.spec p)) fun o => ¬∃ y ∈ o, A.IsSolution q y) ≤
      .ofReal (1 - p) :=
    le_trans (prob_mono fun _ _ => mt fun ⟨y, hy, sol⟩ => ⟨y, hy, h.sol q y hq sol⟩)
      (prob_query_le (h.inst q hq) fun y => fits _ y (h.inst q hq))
  exact le_trans (prob_mono fun _ _ => mt (And.intro hq))
    (prob_best (fun y _ hy => (h.ranked q y hq hy).1) (fun y y' _ _ hy => (h.ranked q y hq hy).2 y') one)

variable [Enc J] [Enc.Injective I] [Enc.Injective V] (stops : Stops test A Q a t)
include stops

/-- Whatever the oracle answers, the queries are `ok`. -/
theorem asks_stopped {ok : J → Prop} {ans} (asks : t.Asks (Within (Q.bound a) test) fun q => ok (s q)) :
    (stopped V Q a s test cost).Asks ans (Sum.elim ⊤ ok) := by
  refine .step_bind (Asks.subst (ans := fun q (o : Option W) => ∀ y ∈ o, test q y) ?_
    (stops.asks_tested (fun _ _ => id) asks) fun q hq => ?_)
  · exact fun q => .step_bind sure_best
  · exact .step_bind (.best (.ask (S := Ask J fun _ => W) hq.1))

/-- With probability at least `p` all answers are solutions, and then the output is as that of `t`. -/
theorem prob_stopped {P : V → Prop} (hp : 2 / 3 ≤ p) (hp' : p ≤ 1)
    (sound : t.Abides A.ans A.IsInstance fun o => ∃ y ∈ o, P y) (h : Answers A B s test cost)
    (fits : B.Fits (solBd g)) :
    ((stopped V Q a s test cost).prob (askLaws (solBd g) (B.spec p)) fun o => ¬∃ y ∈ o, P y) ≤ .ofReal (1 - p) := by
  obtain ⟨outputs, queries⟩ := stops.right fun q y inst sol => (h.ranked q y inst sol).1
  rw [stopped, prob_step_bind]
  exact le_trans (prob_subst_le_of_good (fun q => prob_repeated h fits)
    (queries.mono fun q asked => sound.asks q (asked.mono fun _ _ => Right.solves)) calls_run
    (outputs.mono fun o out => sound.sure o (out.mono fun _ _ => Right.solves))) (mul_pow_clog_le hp hp' _)

theorem plays_stopped {ok : J → Prop} (asks : t.Asks (Within (Q.bound a) test) fun q => ok (s q)) :
    Plays ok (stopped V Q a s test cost) (clocked Q a t A s test cost) := fun D D' closed notes calls l o run =>
  ⟨stops.reduces, Plays.text (asks_stopped stops asks) D D' closed notes calls l o run⟩

end

/-- The data of a program with a bound for the sizes. -/
structure MadeTimed : Type where
  s : Made
  e : ℕ × ℕ

/-- The program and the bound. -/
abbrev MadeTimed.timed (κ : MadeTimed) : Timed := ⟨κ.s.oalg, κ.e⟩

/-- If all answers are solutions, queries and answers have polynomial size. -/
theorem exists_sizes {ι : Type} {α I V W : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (I i)] [∀ i, Enc (V i)]
    [∀ i, Enc (W i)] {a : ∀ i, α i} {t : ∀ i, Alg (askSig (I i) fun _ => W i) (Option (V i))}
    {A : ∀ i, Search (I i) fun _ => W i} {g : ι → ℕ} (hg : PolyU (.given a) g) (fits : ∀ i, (A i).Fits (solBd (g i)))
    (asks : ∀ i, (t i).Asks (A i).ans (A i).IsInstance)
    (time : ∀ ans, Short (I := I) (.given a) ⊤ ans → (∀ i q o, ans i q o → (A i).ans q o) → Brisk (.given a) ans t) :
    ∃ᵈ e : ℕ × ℕ,
      ∀ i, (t i).Asks (Right (A i)) fun q => (A i).IsInstance q ∧ leafCount q ≤ roundsAt e (leafCount (a i)) ∧
      ∀ y, (A i).IsSolution q y → leafCount y ≤ roundsAt e (leafCount (a i)) := by
  have short : Short (I := I) (O := fun i _ => W i) (.given a) ⊤ fun i => Common.shortAns (solBd (g i)) :=
    .of_bd (Γ := .given a) (bd := fun i => solBd (g i)) (polyU_solBd hg.weaken .var).bd
  have fit i q o (right : Right (A i) q o) : Common.shortAns (O := fun _ => W i) (solBd (g i)) q o :=
    have ⟨inst, y, hy, sol⟩ := right
    fun _ hz => Option.mem_unique hy hz ▸ fits i q y inst sol
  have right : Short (I := I) (.given a) ⊤ fun i => Right (A i) := Small.mono (by exact short) fun _ => fit _ _
  obtain ⟨K, hK, queries⟩ := (time _ right fun _ _ _ => Right.solves).asks
  have answers : PBd (.given a) fun i => 32 * (K i + g i) ^ 3 := by poly [hg.bd]
  obtain ⟨e, sizes⟩ := (hK.max answers).exists_roundsAt
  refine ⟨e, fun i q asked => ?_⟩
  have le : leafCount q ≤ K i := queries i q asked
  have inst := asks i q (asked.mono fun _ _ => Right.solves)
  refine ⟨inst, le.trans (le_of_max_le_left (sizes i)), fun y sol => le_trans ?_ (le_of_max_le_right (sizes i))⟩
  refine (fits i q y inst sol).trans ?_
  unfold solBd
  gcongr

/-- A program carries out a reduction that is fast on short answers that pass the test, up to the stop. -/
theorem exists_carriesOn {ι : Type} {α I V W : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (I i)] [∀ i, Enc.Injective (I i)]
    [∀ i, Enc (V i)] [∀ i, Enc.Injective (V i)] [∀ i, Enc (W i)] [∀ i, Dec (W i)] {a : ∀ i, α i}
    {t : ∀ i, Alg (askSig (I i) fun _ => W i) (Option (V i))} {test : ∀ i, I i → W i → Bool} (e : ℕ × ℕ)
    (time : ∀ N, PolyU (told (fun _ => 0) a) N → Brisk (told (fun _ => 0) a) (fun i => Within (N i) (test i)) t)
    (hW : PolyDec (told (fun _ => 0) a) W) : ∃ᵈ s : Made, ∀ i, CarriesOn s.oalg 0 (a i)
      (fun _ => roundsAt e (leafCount (a i)))
      (AllowedAnswers.add (S := coinSig) ⊤ (Passes (roundsAt e (leafCount (a i))) (test i)))
      (halting (t i) (roundsAt e (leafCount (a i)))).inr false := by
  let Γ := told (fun _ => 0) a
  let N i := roundsAt e (leafCount (a i))
  have hN : PolyU Γ N := (poly_told (u := fun _ => 0) (x := a)).2.un_leafCount.roundsAt e
  have read : Short (I := I) (O := fun i _ => W i) Γ ⊤ fun i => Common.shortAns fun _ => N i :=
    .of_bd (Γ := Γ) (bd := fun i _ => N i) hN.bd.weaken
  have short : Short Γ ⊤ fun i => Passes (N i) (test i) :=
    Small.mono (by exact read) fun _ _ passes y hy => (passes y hy).1
  have guarded : Short Γ ⊤ fun i => Guarded (N i) (Passes (N i) (test i)) := by
    refine Small.mono (by exact read) ?_
    rintro _ _ passes y rfl
    exact (passes.some.2 y rfl).1
  have run : Brisk Γ (fun i => Passes (N i) (test i)) fun i => halting (t i) (N i) := by
    refine Feas.subst (pace := .brisk) (brisk_answered (time _ hN) (fun _ _ _ => trivial) guarded
      fun _ => within_of_passes) ?_ (fun _ q _ => sure_guarded q) fun _ _ => trivial
    exact .bind .tick (.ite (by poly) (.pure .none) (by poly [Short.ask]))
  exact FastOn.exists_oalg ⟨run.inr, ⟨hN.weaken, hW.weaken⟩, fun _ _ _ _ => trivial⟩ false
    fun _ => (asks_inr (p := ⊥) (ok := ⊤) fun _ _ => trivial).mono (by rintro (_ | _) <;> simp)

section
variable {test : ∀ i, I i → W i → Bool} {cost : ∀ i, I i → W i → ℚ} {N : Γ.ι → ℕ} {ok : ∀ i, I i → Prop}

theorem small_within (hN : PBd Γ N) : Small Γ (fun i => I i × W i) fun i p => Within (N i) (test i) p.1 (some p.2) :=
  ((Small.of_le hN fun _ _ => id).prod (Small.of_le hN fun _ _ => id)).mono
    fun _ _ ⟨short, _, e, small, _⟩ => ⟨short, Option.some.inj e ▸ small⟩

theorem short_within (hN : PBd Γ N) : Short (O := fun i _ => W i) Γ ok fun i => Within (N i) (test i) := by
  refine (Small.of_le (α := fun p : (Γ.ext I ok).ι => W p.1) hN.weaken fun _ _ => id).option.mono ?_
  rintro _ _ ⟨-, y, rfl, small, -⟩ _ ⟨⟩
  exact small

variable [∀ i, Dec (I i)] [∀ i, Enc.Injective (I i)] [∀ i, Dec (V i)] [∀ i, Enc.Injective (V i)] {α : Γ.ι → Type}
  [∀ i, Enc (α i)] {κ : MadeTimed} {a : ∀ i, α i} {t : ∀ i, Alg (askSig (I i) fun _ => W i) (Option (V i))}
  {A : ∀ i, Search (I i) fun _ => W i} (ha : Poly Γ a) (hI : PolyDec Γ I) (hV : PolyDec Γ V)
  (stops : ∀ i, Stops (test i) (A i) κ.timed (a i) (t i))
  (asks : ∀ i, (t i).Asks (Within (κ.timed.bound (a i)) (test i)) (ok i))
include ha hI hV stops asks

private theorem brisk_run {ans : ∀ i, AllowedAnswers (askSig (I i) fun _ => W i)} (short : Short Γ ok ans)
    (passes : ∀ i q o, ans i q o → ∀ y ∈ o, test i q y) :
    Brisk Γ ans fun i => κ.timed.run (V i) (W i) (I i) (a i) := by
  have hN : PolyU Γ fun i => κ.timed.bound (a i) := ha.un_leafCount.roundsAt _
  have program := (κ.s.brisk_clocked (O := fun i _ => W i) (.un_const 0) ha hI hV hN.bd.weaken).mono
    (ans' := fun i => AllowedAnswers.add (S := coinSig) ⊤ (Passes (κ.timed.bound (a i)) (test i))) fun
      | _, .inl _, _, _ => trivial
      | _, .inr _, _, answer => fun y hy => (answer y hy).1
  have call : Brisk (Γ.ext I ok) (fun p => ans p.1) fun p => relayed (κ.timed.bound (a p.1)) (.inr p.2.1) :=
    .bind .tick (.bind (short.weaken.weaken.ask Poly.var.weaken fun p => p.1.2.2) (by poly))
  have asked i := (stops i).asks (fun _ _ => id) (asks_halting within_of_passes (asks i))
  have run : Brisk Γ ans fun i => κ.timed.run (V i) (W i) (I i) (a i) := by
    refine Feas.subst (pace := .brisk) program (.query_add (S := fun _ => coinSig)
      (S' := fun i => askSig (I i) fun _ => W i) (h := fun i => relayed (κ.timed.bound (a i))) ?_
      (call.le (Ctx.Le.refl.ext.cut .var fun p => (asked _ (.inr _) p.2.2).1)))
      (fun i q _ => sure_relayed (fun q o answer => passes_clip (passes i q o answer)) q) fun _ _ => trivial
    have count {P} : PolyU (Γ.query (fun _ => coinSig) P) fun p => p.2.1 := @Poly.var _ _ (fun _ => ⟨InterfaceCode.q⟩) _
    poly [relayed]
  exact .mk (pace := .brisk) (run.program (pace := .brisk))
    ⟨_, hN.bd, fun i => ((stops i).asks_tested (passes i) (asks i)).mono fun _ => And.right⟩
    (run.records (pace := .brisk)) (run.timely (pace := .brisk))

private theorem brisk_stopped {s : ∀ i, I i → J i} (hg : PolyU Γ g) (hs : Poly (Γ.ext I ok) fun p => s p.1 p.2.1)
    (ranks : Ranks Γ (O := fun i _ => W i) ok test cost) :
    Brisk Γ (fun i => askAns (solBd (g i))) fun i => stopped (V i) κ.timed (a i) (s i) (test i) (cost i) := by
  have runs : PolyU Γ fun i => κ.timed.runs (a i) :=
    ((Poly.const 2).un_clog ((κ.s.oalg.poly_time ha.wordsOf.list_length (.const 0)).nat_add (.const 1))).un_succ
  have repeated : Brisk (Γ.ext I ok) (fun p => askAns (solBd (g p.1))) fun p =>
      (Alg.step [17, 5, 3] (s p.1 p.2.1)).bind fun x =>
        best (κ.timed.runs (a p.1)) (test p.1 p.2.1) (cost p.1 p.2.1) (query (O := fun _ => W p.1) x) := by
    let price (p : (Γ.ext I ok).ι) := cost p.1 p.2.1
    refine .step_share hs fun formed => .best_of_filter runs.weaken⁺
      (feas_query formed (polyU_solBd hg.weaken⁺ formed).bd) (ranks.test.le Ctx.Le.refl.ext.all) (.rat_lt ?_ ?_)
    · exact ranks.cost.feed (f := price) Ctx.Le.refl.ext.ext Poly.var.fst fun _ => trivial
    · exact ranks.cost.feed (f := price) Ctx.Le.refl.ext.ext Poly.var.snd fun _ => trivial
  have passes i q : ((Alg.step [17, 5, 3] (s i q)).bind fun x => best (κ.timed.runs (a i)) (test i q) (cost i q)
      (query (O := fun _ => W i) x)).Sure (askAns (solBd (g i))) fun o => ∀ y ∈ o, test i q y :=
    .step_bind sure_best
  refine .step_bind ha (brisk_subst_good (good := fun i q o => ∀ y ∈ o, test i q y)
    (fun _ short good => brisk_run ha hI hV stops asks short good) (fun i => ?_) repeated fun _ _ => trivial)
  exact ((stops i).asks_tested (fun _ _ => id) (asks i)).mono fun q hq => ⟨hq.1, passes i q⟩

end

/-! ## Reductions -/

/-- The oracle itself. -/
theorem Rdx.refl (hg : PolyU Γ g) (fits : ∀ i, (A i).Fits (solBd (g i))) : Rdx Γ A A g fun _ x => query x where
  brisk := feas_query .var (polyU_solBd hg.weaken .var).bd
  asks _ _ h _ := .ask h
  wins i x hx := .of_spec (prob_query_le hx fun y => fits i x y hx)

/-- A deterministic reduction `t` to `C`, stopped at a bound; of the repeated calls the best answer is kept. -/
theorem Rdx.ofBound [∀ i, Dec (K i)] [∀ i, Enc.Injective (K i)] [∀ i, Dec (V i)] [∀ i, Enc.Injective (V i)]
    {α : Γ.ι → Type} [∀ i, Enc (α i)] {κ : MadeTimed} {C : ∀ i, Search (K i) fun _ => W i} {a : ∀ i, I i → α i}
    {t : ∀ i, I i → Alg (askSig (K i) fun _ => W i) (Option (V i))} {s : ∀ i, K i → J i}
    {test : ∀ i, K i → W i → Bool} {cost : ∀ i, K i → W i → ℚ}
    (ha : Poly (Γ.ext I fun i => (A i).IsInstance) fun p => a p.1 p.2.1) (hK : PolyDec Γ K) (hV : PolyDec Γ V)
    (stops : ∀ i x, (A i).IsInstance x → Stops (test i) (C i) κ.timed (a i x) (t i x))
    (sound : ∀ i x, (A i).IsInstance x →
      (t i x).Abides (C i).ans (C i).IsInstance fun o => ∃ y ∈ o, (A i).IsSolution x y)
    (asks : ∀ i x N, (A i).IsInstance x → (t i x).Asks (Within N (test i)) (C i).IsInstance)
    (answers : ∀ i, Answers (C i) (B i) (s i) (test i) (cost i)) (hg : PolyU Γ g)
    (fits : ∀ i, (B i).Fits (solBd (g i))) (hs : Poly (Γ.ext K fun i => (C i).IsInstance) fun p => s p.1 p.2.1)
    (ranks : Ranks Γ (O := fun i _ => W i) (fun i => (C i).IsInstance) test cost) :
    Rdx Γ A B g fun i x => stopped (V i) κ.timed (a i x) (s i) (test i) (cost i) := by
  let Δ := Γ.ext I fun i => (A i).IsInstance
  have over : (Δ.ext (fun p => K p.1) fun p => (C p.1).IsInstance).Le (Γ.ext K fun i => (C i).IsInstance) fun p =>
      ⟨p.1.1, p.2⟩ :=
    Ctx.Le.refl.ext.ext.cut .var _
  have ranks' : Ranks Δ (O := fun p _ => W p.1) (fun p => (C p.1).IsInstance) (fun p => test p.1) fun p => cost p.1 :=
    ⟨ranks.test.le over.all, (ranks.cost.le over.all :)⟩
  exact
    { brisk := brisk_stopped ha hK.weaken hV.weaken (fun p => stops _ _ p.2.2) (fun p => asks _ _ _ p.2.2) hg.weaken
        (hs.le over) ranks'
      asks i x hx _ := asks_stopped (stops i x hx) ((asks i x _ hx).mono (answers i).inst)
      wins i x hx := .of_spec (prob_stopped (stops i x hx) le_rfl (by norm_num) (sound i x hx) (answers i) (fits i)) }

/-- A program carries out the reduction and solves `A` with every solver for `B`. -/
theorem Rdx.exists_finds {κ : Type} {β I J V W : κ → Type} [∀ k, Enc (β k)] [∀ k, Enc (I k)] [∀ k, Enc (J k)]
    [∀ k, Enc (V k)] [∀ k, Enc.Injective (V k)] [∀ k, Enc (W k)] [∀ k, Dec (W k)]
    {a : ∀ k, β k} {A : ∀ k, Search (I k) fun _ => V k} {B : ∀ k, Search (J k) fun _ => W k} {g : κ → ℕ}
    {r : ∀ k, I k → Alg (Ask (J k) fun _ => W k) (Option (V k))}
    (h : Rdx (posed (fun _ => 0) a A) (fun i => A i.1) (fun i => B i.1) (fun i => g i.1) fun i => r i.1)
    (hg : PolyU (posed (fun _ => 0) a A) fun i => g i.1) (hd : PolyDec (posed (fun _ => 0) a A) fun i => W i.1) :
    ∃ᵈ s : Made, (∀ k x, (A k).IsInstance x → Carries s.oalg 0 (a k, x) (solBd (g k)) (r k x)) ∧
      ∀ k, End.Finds s.oalg 0 (a k) {𝒪 | RandomFunction.Solves 𝒪 (B k) (2 / 3)} (A k) (2 / 3) := by
  have fast : Fast (posed (fun _ => 0) a A) (fun i => solBd (g i.1)) fun i => r i.1 i.2.1 :=
    h.fast ⟨polyU_solBd hg.weaken .var, hd.weaken⟩ poly_posed.2.2 fun i => i.2.2
  obtain ⟨s, carries⟩ := fast.exists_oalg
  refine ⟨s, fun k x hx => carries ⟨k, x, hx⟩, fun k => ?_⟩
  exact Rand.finds_of_rarely (t := r k) (bd := solBd (g k)) (by norm_num) (fun x hx => carries ⟨k, x, hx⟩)
    (fun _ _ x hx => h.wins ⟨k, x, hx⟩ x hx) fun _ _ _ => ⟨Rand.asks_top, by simp⟩

end QL.P02.Five

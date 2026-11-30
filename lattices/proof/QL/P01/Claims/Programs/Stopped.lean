/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Claims.Quick
public import QL.P01.Zero.Answers.Stop
public import QL.P01.Zero.Trusted.Filtration
public import QLStatement.P01.Performs
import QL.Text.Alg.Hosted.Shown
import QL.Quantum.Listing.Units.Single

/-! # What is seen of the algorithm of Corollary 9.9 -/

public section

namespace QL

open Alg Sampler

/-- The trusted expectation is the one of the library. -/
theorem Alg.expected_eq_wp {S : Interface} {α : Type} (L : Laws S) (t : Alg S α) (f) :
    t.expected L f = t.wp ((L.fn 1).restrict fun q => (L q).Nonempty) 1 f :=
  congrFun (mean_eq_wp ..) f

private theorem wp_stuck {S : Interface} {α : Type} (E : Fn S) (f) : (stuck : Alg S α).wp E 1 f = ⊤ := by
  refine top_unique (le_iInf₂ fun X round => top_le_iff.2 (by_contra fun finite => ?_))
  exact (ENNReal.lt_add_right finite one_ne_zero).not_ge (add_comm 1 (X ()) ▸ round ())

/-- The number `roomFor a x` is at most `2^(C log² m_*) β^C`. -/
theorem roomFor_le_steps (a : Pol) :
    ∃ C, ∀ x : FiltQuery, x.Valid → 1 ≤ x.k → roomFor a x ≤ ModuleLattices.steps C x.n x.k (bitSize x) := by
  let Γ : Ctx := .two ModLat (enc ·.1) (fun x => budget x.1.n x.1.k) fun x => bitSize x.1
  have given : Poly Γ (·.1) := ⟨.inp, PBd.two_of_two.of_le fun x => leafCount_le_length_bitsOf x.1⟩
  have room : Room Γ (·.1.n) (·.1.k) := .of_budget ((PBd.one_of_two.pow 100).of_le fun x => budget_max_two_le x.2.2)
  have pos (x : FiltQuery) : 1 ≤ bitSize x := (BinaryTree.size_pos _).trans_le (leafCount_le_length_bitsOf x)
  obtain ⟨C, le⟩ := (un_roomFor given room a).bd.exists_pow_mul (fun x => le_budget x.2.2) fun x => pos x.1
  refine ⟨stepsConst C, fun x hx hk => ?_⟩
  refine (Nat.cast_le.2 (le ⟨x, hx, hk⟩)).trans (ModuleLattices.budgetTime_le_steps ?_ (pos x) le_rfl)
  obtain ⟨e, power⟩ := hx.pow_two
  exact power ▸ Nat.one_le_two_pow

section Through
variable {S S' : Interface} {K : Type} {V : K → Type} {α β E : Type} {l : List E}

/-- The memory is not touched. -/
private theorem shown_inl_memHost {D : Display S E} {v : Alg S α} {s : List (Σ k, V k)} {o}
    (h : (v.inl.hosted memHost s).Shown D l (some o)) : ∃ a, o = some (a, s) ∧ v.Shown D l (some a) := by
  induction v generalizing l with
  | pure a => exact ⟨a, (shown_pure.1 h).2, shown_pure.2 ⟨(shown_pure.1 h).1, rfl⟩⟩
  | ask q => exact (shown_map.1 h).imp fun _ => And.symm
  | note v => exact (shown_map.1 h).imp fun _ => And.symm
  | bind v k ih ih' =>
    obtain ⟨_, _, _, first, rest, rfl⟩ := shown_bind.1 h
    obtain ⟨a, rfl, seen⟩ := ih first
    exact (ih' a rest).imp fun _ h => ⟨h.1, seen.bind h.2⟩
  | loop b x ih =>
    obtain ⟨a, run, e⟩ := h.simulate (c' := b) (R := fun p u => p = (u, s)) (Q := fun o a => o = some (a, s))
      (start := rfl) (by
        rintro _ u l y rfl round
        obtain ⟨o, hosted, rfl⟩ := shown_map.1 round
        obtain ⟨z, rfl, seen⟩ := ih u hosted
        exact ⟨z, seen, by cases z <;> constructor <;> rfl⟩)
    exact ⟨a, e, run⟩

/-- One call is taken from the budget `n`, then `v` is executed. -/
private def charged (v : Alg S α) (n : ℕ) : Alg S (Option (α × ℕ)) :=
  tick.bind fun _ => if n = 0 then .pure none else v.bind fun a => .pure (some (a, n - 1))

/-- Under every host, `v` uses up one call of a budget, at its start. -/
private def Single (v : Alg S α) : Prop := ∀ ⦃S' ρ E⦄ ⦃g : Host S S' ρ⦄ ⦃D : Display S' E⦄ ⦃n r l o⦄,
  ((v.hosted callsLeft n).hosted g r).Shown D l (some o) → ((charged v n).hosted g r).Shown D l (some o)

private theorem Single.ask (q : S.Query) : Single (Alg.ask q) := fun _ _ _ _ _ _ _ _ _ => id

private theorem Single.stuck : Single (Alg.stuck : Alg S α) := fun S' _ _ g D n r l o run => by
  obtain ⟨_, never, -⟩ := run.simulate (c' := fun _ : Unit => (.pure (.inl ()) : Alg S' (Unit ⊕ Unit))) (R := ⊤)
    (Q := fun _ _ => True) (u := ()) (start := trivial) (by
      rintro p _ l y - round
      obtain ⟨_, seen, rfl⟩ := shown_map.1 round
      obtain ⟨_, _, _, first, rest, rfl⟩ := shown_bind.1 seen
      obtain ⟨rfl, rfl⟩ := shown_pure.1 first
      obtain ⟨rfl, rfl⟩ := shown_pure.1 rest
      exact ⟨.inl (), shown_pure.2 ⟨rfl, rfl⟩, .inl trivial⟩)
  obtain ⟨_, -, ⟨⟩⟩ := never.out (ans := ⊤) fun _ _ _ _ => trivial

/-- The output may be rewritten. The cases: the host gives up during the tick; the budget is spent; `v` is executed. -/
private theorem Single.map {v : Alg S α} (h : Single v) (f : α → β) : Single (v.bind fun a => .pure (f a)) := by
  intro _ _ _ g D n r l o run
  obtain ⟨_, x, _, first, rest, rfl⟩ := shown_bind.1 run
  obtain ⟨_, z, _, ticked, call, rfl⟩ := shown_bind.1 (h first)
  rw [List.append_assoc]
  refine ticked.bind ?_
  rcases z with _ | z
  · obtain ⟨rfl, rfl⟩ := shown_pure.1 call
    exact rest
  by_cases spent : n = 0 <;> simp only [spent, ↓reduceIte] at call ⊢
  · obtain ⟨rfl, rfl⟩ := shown_pure.1 call
    exact rest
  · obtain ⟨l', y, _, seen, last, rfl⟩ := shown_bind.1 call
    have mapped : ((v.bind fun a => .pure (f a)).hosted g z.2).Shown D (l' ++ []) (some (y.map (Prod.map f id))) :=
      seen.bind (by cases y <;> exact shown_pure.2 ⟨rfl, rfl⟩)
    cases y <;> obtain ⟨rfl, rfl⟩ := shown_pure.1 last <;> exact shown_bind.2 ⟨_, _, _, mapped, rest, rfl⟩

/-- The calls of the first kind are answered by `w`, those to the memory are passed on. -/
private def beside (w : ∀ q, Alg S' (S.Answer q)) : ∀ q, Alg (S' ⊞ memSig K V) ((S ⊞ memSig K V).Answer q) :=
  Sum.rec (fun q => (w q).inl) fun q => .ask (S := S' ⊞ memSig K V) (.inr q)

private theorem inl_beside (w : ∀ q, Alg S' (S.Answer q)) (v : Alg S α) :
    v.inl.subst (beside (V := V) w) = (v.subst w).inl :=
  (subst_subst ..).trans (subst_subst v w _).symm

private theorem shown_remembering {D : Display S' E} {t : Alg (S ⊞ memSig K V) α} {w : ∀ q, Alg S' (S.Answer q)} {T o}
    (single : ∀ q, Single (w q).inl (S := S' ⊞ memSig K V))
    (run : (remembering (t.subst (beside w)) T).Shown D l (some o)) :
    ((remembering t T).subst w).Shown D l (some o) := by
  obtain ⟨x, whole, rfl⟩ := shown_map.1 run
  refine shown_map.2 ⟨x, ?_, rfl⟩
  have budget : (((t.budget T).subst (beside w)).hosted memHost []).Shown D l (some x) := by
    obtain ⟨_, _, _, first, rest, rfl⟩ := shown_bind.1 whole
    refine shown_bind.2 ⟨_, _, _, ?_, rest, rfl⟩
    rw [subst_hosted] at first
    rw [hosted_subst]
    refine first.hosted_hosted ?_
    rintro (q | q) (_ | n) r l o seen
    exacts [single q seen, single q seen, seen, seen]
  rw [subst_hosted] at budget
  rw [hosted_subst]
  refine budget.hosted ?_
  rintro (q | _ | _) s l o seen
  · obtain ⟨a, rfl, call⟩ := shown_inl_memHost seen
    exact shown_map.2 ⟨a, call, rfl⟩
  all_goals exact seen

end Through

/-- What is seen of the quantum algorithms `h` on valid queries is `ok`, for every book whose `pages` list the plans for
the rests of the streams. -/
@[expose] def SeenAs {S : Interface} (h : ∀ q, Alg runSig (S.Answer q)) (valid : S.Query → Prop)
    (ok : Book → ModuleLattices.Seen S → Prop) (pages : Set ℕ) : Prop :=
  ∃ τ : ℕ → Set (List Bool) → Stream.Rest, ∀ plans (book : Book),
    (∀ n ∈ pages, ∀ s, plans (τ n s) ⊆ book.1 n s) →
      ok book fun q l o => (h q).Shown (Long.display (Stream.following plans)) l o ∧ valid q

/-- The algorithm is one run of a long circuit that carries out the trial on its input; `τ` says what remains of the
stream after the writing of the input. -/
inductive OneRun (τ : Set (List Bool) → Stream.Rest) {Y : Type} : Alg runSig Y → InputTrial Y → Prop
  | run {J out T} (runs : Stream.RunsUnder J τ out T) : OneRun τ (J.run out) T
  | read {Z : Type} {J} {read : List Bool → Z} {f : Z → Y} {T} (runs : Stream.Runs J (fun l => f (read l)) T) :
    OneRun τ ((J.run read).bind fun z => .pure (f z)) T.closed

namespace OneRun

variable {Y : Type} {v : Alg runSig Y} {T : InputTrial Y} {τ : Set (List Bool) → Stream.Rest}

private theorem below {μ} (h : OneRun τ v T) (law : (T.R T.input).HasLaw μ) : v.Below runLaws μ := fun g => by
  obtain runs | @⟨_, J, read, f, _, runs⟩ := h
  · exact law.unique runs.runsOn.hasLaw ▸ le_add_self.trans_eq (Stream.wp_run ..).symm
  · exact law.unique (Stream.RunsOn.hasLaw runs) ▸ le_add_self.trans_eq (J.wp_run (fun l => f (read l)) 0 0 g).symm

private theorem exists_hasLaw (h : OneRun τ v T) : ∃ μ, (T.R T.input).HasLaw μ := by
  obtain runs | runs := h
  exacts [⟨_, runs.runsOn.hasLaw⟩, ⟨_, Stream.RunsOn.hasLaw runs⟩]

private theorem single (h : OneRun τ v T) : Single v.inl (S := LongStore) := by
  obtain @⟨J, out⟩ | @⟨_, J, read⟩ := h
  exacts [(Single.ask (S := LongStore) (.inl J)).map out, ((Single.ask (S := LongStore) (.inl J)).map read).map _]

theorem seen (h : OneRun τ v T) : ∃ m read, ∀ {plans page}, (∀ s, plans (τ s) ⊆ page s) → ∀ l o,
    v.Shown (Long.display (Stream.following plans)) l o →
      (T.following (T.lookUp page) (m := m) read).framed l o := by
  obtain runs | runs := h
  · exact ⟨_, _, fun lists _ _ run =>
      have ⟨first, l, e, idle, seen, _⟩ := runs.shown rfl run
      ⟨first, l, e, idle, InputTrial.following_mono (fun _ planned => .inr (lists _ planned)) seen⟩⟩
  · exact ⟨_, _, fun _ _ _ run =>
      have ⟨first, l, e, idle, seen, _⟩ := Stream.RunsOn.shown runs rfl (Stream.shown_run_map run)
      ⟨first, l, e, idle, InputTrial.following_mono (fun _ _ => .inl (Set.range_const (ι := Unit))) seen⟩⟩

end OneRun

theorem Coins.oneRun {u τ} (hu : Coins u) (n) : OneRun τ (u n) (Trial.coins n).closed :=
  have ⟨_, _, e, runs⟩ := hu.follows n
  e ▸ .read (runs (runs_coinJob n))

/-- The calls of the algorithms are answered by `w`. -/
@[expose] def Sampler.Texts.subst {S S' : Interface} (s : Texts S) (w : ∀ q, Alg S' (S.Answer q)) : Texts S' :=
  ⟨fun k => (s.prep k).subst w, fun I X => (s.draw I X).subst w, fun n => (s.coin n).subst w⟩

private theorem quantum_subst {S S' : Interface} {α : Type} (s : Texts S) (w : ∀ q, Alg S' (S.Answer q))
    (v : Alg SamplingAndCoins α) :
    (s.subst w).quantum v = (s.quantum v).subst (beside w) := by
  refine .trans (congrArg v.subst (funext ?_)) (subst_subst ..).symm
  rintro (I | n)
  · simp only [Texts.answer, Texts.stored, Texts.subst, memoized, subst, inl_beside]
    congr
    funext o
    cases o
    exacts [congrArg (Alg.bind · _) (inl_beside ..).symm, rfl]
  · exact congrArg (tick.bind fun _ => ·) (inl_beside ..).symm

section
variable [Supplier]

/-- The algorithm is one run of a stream, which is seen as an execution of the program for the call `q`. -/
@[expose] def OneExecution (q : Supplier.S.Query) (v : Alg runSig (Supplier.S.Answer q)) : Prop :=
  ∃ J out, v = Stream.run J out ∧ (Supplier.programLaws q).Nonempty ∧ ∀ plans l a,
    v.Shown (Long.display (Stream.following plans)) l (some a) → (Supplier.programSeen q).framed l (some a)

/-- The pair `s` consists of the algorithms of the oracle; `w` answers a call by one run of one of the circuits of the
oracle or by an execution of its program, or does not halt. -/
structure Sampler.Pair.Supplied (s : Pair) (w : ∀ q, Alg runSig (Supplier.S.Answer q))
    (τ : Set (List Bool) → Stream.Rest) : Prop where
  texts : ∀ B, s.texts B = (Supplier.texts B).subst w
  runs : ∀ q, (∃ T ∈ Supplier.circuits q, OneRun τ (w q) T) ∨
    (OneExecution q (w q) ∨ w q = stuck) ∧ Nonempty (Supplier.S.Answer q)
  laws : ∀ q, ∀ μ ∈ Supplier.programLaws q, (w q).Below runLaws μ
  returns : ∀ q, (Supplier.programSeen q).Returns

section
variable {s : Sampler.Pair} {w : ∀ q, Alg runSig (Supplier.S.Answer q)} {τ : Set (List Bool) → Stream.Rest}

variable (w τ) in
/-- The circuits of the oracle that `w` executes. -/
private def ranBy (q : Supplier.S.Query) : Set (InputTrial (Supplier.S.Answer q)) :=
  {T ∈ Supplier.circuits q | OneRun τ (w q) T}

variable (h : s.Supplied w τ)
include h

private theorem below_of_ranBy (q) : ∀ μ ∈ answerLaws (ranBy w τ) q, (w q).Below runLaws μ := by
  rintro μ (⟨_, ran, law⟩ | law)
  exacts [ran.2.below law, h.laws q μ law]

/-- A call that is answered is one event, and it has a law. -/
private theorem event_or_stuck (q) : (w q).Event ∧ (answerLaws (ranBy w τ) q).Nonempty ∨ w q = stuck := by
  obtain ⟨T, mem, run⟩ | ⟨⟨J, out, run, ⟨μ, law⟩, -⟩ | idle, -⟩ := h.runs q
  · obtain ⟨μ, law⟩ := run.exists_hasLaw
    refine .inl ⟨?_, μ, .inl ⟨T, ⟨mem, run⟩, law⟩⟩
    generalize w q = v at run
    cases run <;> trivial
  · exact .inl ⟨run ▸ trivial, μ, .inr law⟩
  · exact .inr idle

private theorem quantum_eq {α : Type} (v : Alg SamplingAndCoins α) (B : ℕ) :
    (s.texts B).quantum v = ((Supplier.texts B).quantum v).subst (beside w) := h.texts B ▸ quantum_subst ..

/-- The expected number of events of the text is at most that of the quantum algorithm over long circuits. -/
private theorem expected_le {α : Type} (v : Alg SamplingAndCoins α) (B : ℕ) :
    Sampler.expected (ranBy w τ) v B ≤ ((s.texts B).quantum v).events (s.laws B) := by
  let ans : AllowedAnswers Supplier.S := fun q => (w q).Out runLaws.ans
  have prepared k X (out : ((Supplier.texts B).prep k).Out ans X) : (s.prep B k).Out runLaws.ans X :=
    (show s.prep B k = _ from congrArg (·.prep k) (h.texts B)) ▸ out_subst.2 out
  have stores : ((Supplier.texts B).quantum v).Asks (ans.add (memAns (s.Prepared B))) (memOk ⊤ (s.Prepared B)) :=
    Texts.asks_quantum prepared
  rw [Sampler.expected, expected_eq_wp, quantum_eq h, events, wp_subst]
  refine wp_memHost_le stores ((Laws.good_of (fun q μ ran _ => (below_of_ranBy h q μ ran).out) 1).restrict _)
    ((Laws.good ..).subst _).top (fun q f => le_trans ?_ (wp_inl _).ge) (fun _ _ => le_rfl) fun _ _ => le_rfl
  obtain ⟨event, lawful⟩ | idle := event_or_stuck h q
  swap
  · exact le_top.trans_eq (idle ▸ wp_stuck ..).symm
  refine (iInf_le _ lawful).trans ((Laws.fn_le fun μ ran => below_of_ranBy h q μ ran f).trans ?_)
  have priced c : (runLaws.fn 0).price c = runLaws.fn fun _ => c := by
    funext J g
    exact (Laws.fn_eq _ (fun _ => c) J g).symm
  have first : 1 + (w q).wp _ 0 f ≤ (w q).wp _ (1 + 0) f := event.add_wp_le (runLaws.good 0)
  rwa [add_zero, priced, priced] at first

private theorem single (q) : Single (w q).inl (S := LongStore) := by
  obtain ⟨_, -, run⟩ | ⟨⟨J, out, run, -⟩ | idle, -⟩ := h.runs q
  exacts [run.single, run ▸ (Single.ask (S := LongStore) (.inl J)).map out, idle ▸ Single.stuck]

/-- The calls are runs of the circuits of the oracle, or executions of its programs. -/
private theorem exists_read (q : Supplier.S.Query) :
    ∃ m read, ∀ {plans page}, (∀ s, plans (τ s) ⊆ page s) → ∀ l a,
      (w q).Shown (Long.display (Stream.following plans)) l (some a) → Behavior.framed (fun l o => l = [] ∧ o = none ∨
        ∃ T ∈ ranBy w τ q, T.following (T.lookUp page) (m := m) read l o) l (some a) ∨
          (Supplier.programSeen q).framed l (some a) := by
  obtain ⟨T, mem, run⟩ | ⟨⟨_, _, -, -, seen⟩ | idle, ⟨a₀⟩⟩ := h.runs q
  · obtain ⟨m, read, seen⟩ := run.seen
    refine ⟨m, read, fun lists l a shown => ?_⟩
    obtain ⟨first, l, split, idle, trial⟩ := seen lists l _ shown
    exact .inl ⟨first, l, split, idle, .inr ⟨T, ⟨mem, run⟩, trial⟩⟩
  · exact ⟨0, fun _ => a₀, fun _ l a shown => .inr (seen _ l a shown)⟩
  · refine ⟨0, fun _ => a₀, fun _ l a shown => ?_⟩
    obtain ⟨_, -, ⟨⟩⟩ := (idle ▸ shown).out (ans := ⊤) fun _ _ _ _ => trivial

/-- The same for a text that makes the calls itself. -/
theorem Sampler.Pair.Supplied.seenAs : SeenAs w ⊤ (fun book F => ∃ (m : _ → ℕ) (read : ∀ q, BitVec (m q) → _),
    ∀ q l a, F q l (some a) →
      (orProgram (.onInputs Supplier.circuits read fun _ => book.1 1) .framed).call q l (some a)) {1} := by
  choose m read seen using exists_read h
  refine ⟨fun _ => τ, fun _ _ lists => ⟨m, read, fun q l a shown => (seen q (lists 1 rfl) l a shown.1).imp_left ?_⟩⟩
  rintro ⟨first, l, split, idle, run⟩
  exact ⟨first, l, split, idle, run.imp_right fun ⟨T, ran, trial⟩ => ⟨T, ran.1, trial⟩⟩

end

open ModuleLattices

/-- Nonzero module lattices. -/
abbrev Proper (x : FiltQuery) : Prop := x.Valid ∧ 1 ≤ x.k

/-- The settings of the library, with the bound `T`. -/
@[expose, reducible] noncomputable def settings (T : Stopping) : Settings := { quick := quickMethods, stopping := T }

variable {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))}

variable (stop) in
/-- `stop` is the algorithm of Corollary 9.9 with the bound `T`. -/
structure Budgeted (T : Stopping) : Prop where
  certifies : Certifies stop
  finding : SeenAs (S := certSig) stop Proper (@Finding _ (settings T)) {0}ᶜ
  returns : ∀ q, (Supplier.programSeen q).Returns

/-- Corollary 9.9, assuming (Sampler) of the pair `s`. -/
theorem Sampler.Pair.Supplied.exists_budgeted {s : Sampler.Pair} {w τ} (h : s.Supplied w τ) (good : s.Good) :
    ∃ stop T, Budgeted stop T := by
  obtain ⟨a, carried⟩ := exists_carried good
  have find_eq (x : FiltQuery) (hx : x.Valid) B : s.find B x = (s.texts B).quantum (x.find Approx.approxN) :=
    ite_eq_left hx
  have bounded x hx hk := (expected_le h _ _).trans (find_eq x hx _ ▸ carried x hx hk)
  choose m read seen using exists_read h
  refine ⟨_, ⟨ranBy w τ, fun _ => Set.sep_subset .., roomFor a,
      ⟨fun n k β => a.val [unitsA n k, restA n k, β], fun _ => rfl⟩, bounded, roomFor_le_steps a⟩,
    carried.certifies good, ⟨fun _ => τ, fun _ _ lists =>
      ⟨fun _ => m, fun _ => read, fun x l o ⟨run, hx, _⟩ => ⟨hx, ?_⟩⟩⟩, h.returns⟩
  rw [stopFind, find_eq x hx, quantum_eq h] at run
  refine (shown_subst ▸ shown_remembering (single h) run :).mono_some ?_ ?_
  exacts [fun q => seen q (lists 1 one_ne_zero), rfl]

end

/-- The algorithms of Corollary 1.5 over the sampler `t` of Proposition 7.3. -/
private theorem supplied_serverPair {t u} (ht : Sampler.Server t) (hu : Coins u) :
    (serverPair t u).Supplied (Alg.either t u) ht.runs.choose where
  texts B := by
    have prep k : (paper.prep k).subst (Alg.either t u) = (serverPair t u).prep B k :=
      (apply_ite (Alg.subst _) ..).trans (congrArg _ (subst_subst ..))
    have draw I X : (paper.draw I X).subst (Alg.either t u) = (serverPair t u).draw B I X :=
      (apply_ite (Alg.subst _) ..).trans (congrArg _ (subst_subst ..))
    exact congrArg₂ (Texts.mk · · u) (funext prep).symm (funext₂ draw).symm
  runs := by
    rintro (q | n)
    · by_cases valid : q.Valid
      · obtain ⟨_, mem, J, g, e, runs⟩ := ht.runs.choose_spec q valid
        exact .inl ⟨_, mem, (show Alg.either t u (.inl q) = _ from e) ▸ .run runs⟩
      · exact .inr ⟨.inr (ht.idle q valid), ⟨fun _ => 0⟩⟩
    · exact .inl ⟨_, rfl, hu.oneRun n⟩
  laws _ := nofun
  returns _ := nofun

/-- Corollary 9.9 for the algorithms of Corollary 1.5 (Lemma 9.6 (c)); nothing is assumed. -/
theorem exists_budgeted : ∃ stop T, Budgeted stop T :=
  have ⟨_, ht⟩ := exists_server
  have ⟨_, hu⟩ := exists_coins
  (supplied_serverPair ht hu).exists_budgeted (ht.good hu)

end QL

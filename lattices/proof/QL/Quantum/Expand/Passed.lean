/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Given.Interp.Proc
import Crypto.Machine.Paths
import QL.Machine.Recorded.TraceSide
public import QLStatement.Base.Tie.Run.Strays
public import QL.Close.Party.Next
import QL.Run.Party.Texts.Lines
public import QL.Host.Told.Counting
import QL.Text.Alg.Records.Queries
import QL.Machine.Events.Frames
import Crypto.Probability.Uniform
import QL.Machine.Recorded.Alike
import QL.Machine.Events.Occurs
public import QL.Text.Alg.Records.Shown

/-! # A host that passes each good query of its guest on: probabilities, paths, time, and what is shown -/

public section

namespace QL.Expand

open Crypto Crypto.Lang Crypto.Comp Crypto.Quantum Machine Tape
open scoped ENNReal

/-- The exchanges with the oracle among the events, the latest first. -/
@[expose] def logOf {W : ℕ} (es : List (QL.Event (oracleAndCoin W))) : List (BitVec W × BitVec W) :=
  Transcript.log (Transcript.base (ar := Arity.empty.adjoin ⟨W, W, 1⟩) (exchanges es).reverse)

/-! ## A handler that passes each good query on, in parts -/

section
variable {W W' : ℕ} {σ α : Type} {K₀ : AnswerLaw W} {K : AnswerLaw W'}
  {H : Handler (Rec (oracleAndCoin W)) (Rec (oracleAndCoin W')) σ} {Inv : σ → Prop} {ok : BitVec W → Prop}
  {link : BitVec W × BitVec W → List (BitVec W' × BitVec W') → Prop}

variable (link) in
/-- How an event is passed on: a record or a coin as it is, an exchange with the oracle as the exchanges that are linked
to it. -/
@[expose] def Passed : QL.Event (oracleAndCoin W) → List (QL.Event (oracleAndCoin W')) → Prop
  | .note x, l => l = [.note x]
  | .call ⟨none, q, x⟩, l => l = [.call ⟨none, q, x⟩]
  | .call ⟨some none, q, x⟩, l => ∃ es, link (q, x) es ∧ l = es.reverse.map fun e => .call ⟨some none, e.1, e.2⟩
  | _, _ => False

/-- If one exchange is linked to each exchange, one event is passed on for each event. -/
theorem Passed.single {s l} (h : Passed link s l) (one : ∀ e es, link e es → ∃ e', es = [e']) : ∃ s', l = [s'] := by
  unfold Passed at h
  split at h
  iterate 2 exact ⟨_, h⟩
  · obtain ⟨_, linked, rfl⟩ := h
    obtain ⟨_, rfl⟩ := one _ _ linked
    exact ⟨_, rfl⟩
  · exact h.elim

/-- The members of the first list stand for consecutive parts of the second one. -/
@[expose] def Grouped {β γ : Type} (R : β → List γ → Prop) (l : List β) (l' : List γ) : Prop :=
  ∃ parts, List.Forall₂ R l parts ∧ l' = parts.flatten

section
variable {β γ : Type} {R : β → List γ → Prop} {l : List β} {l' u : List γ} {b : β}

theorem Grouped.nil : Grouped R [] [] := ⟨[], .nil, rfl⟩

theorem Grouped.cons (h : R b u) (rest : Grouped R l l') : Grouped R (b :: l) (u ++ l') :=
  have ⟨_, each, same⟩ := rest
  ⟨_, .cons h each, congrArg _ same⟩

/-- Each part has one member. -/
theorem Grouped.forall₂ (h : Grouped R l l') (one : ∀ b u, R b u → ∃ c, u = [c]) :
    List.Forall₂ (fun b c => R b [c]) l l' := by
  obtain ⟨_, each, rfl⟩ := h
  induction each with
  | nil => exact .nil
  | cons head _ ih =>
    obtain ⟨_, rfl⟩ := one _ _ head
    exact .cons head ih

end

variable (Inv link) in
/-- After the exchanges `sent`, the latest first, further queries are asked; the answer to `q` is taken from the answer
to the last one and is linked to all of them. -/
inductive Sends (q : BitVec W) : List (BitVec W' × BitVec W') → Comp (Rec (oracleAndCoin W')) (BitVec W × σ) → Prop
  | last {sent} {Q : BitVec W'} {reply : BitVec W' → BitVec W} {s' : BitVec W' → σ} :
      (∀ a, link (q, reply a) ((Q, a) :: sent) ∧ Inv (s' a)) →
      Sends q sent (.ask (.call (some (some none))) Q fun a => .done (reply a, s' a))
  | more {sent} {Q : BitVec W'} {k : BitVec W' → _} : (∀ a, Sends q ((Q, a) :: sent) (k a)) →
      Sends q sent (.ask (.call (some (some none))) Q k)

/-- No qubit is named. -/
private theorem Sends.placed {q sent u ρ} (h : Sends Inv link q sent u) : Sends Inv link q sent (rename ρ u) := by
  induction h with
  | last each => exact .last each
  | more _ ih => exact .more ih

variable (H Inv ok link) in
/-- In the states `Inv`, records and coins are passed on, and a query that is `ok` is answered by exchanges that are
linked to it. -/
structure Hands : Prop where
  note : ∀ q s, Inv s → ∃ s' : BitVec 0 → σ, (∀ a, Inv (s' a)) ∧
    H.call none q s = .ask (.call none) q fun a => .done (a, s' a)
  coin : ∀ q s, Inv s → ∃ s' : Word → σ, (∀ a, Inv (s' a)) ∧
    H.call (some none) q s = .ask (.call (some none)) q fun a => .done (a, s' a)
  ask : ∀ q s, ok q → Inv s → Sends Inv link q [] (H.call (some (some none)) q s)

variable {ψ : Ket 0} {t : Comp (Rec (oracleAndCoin W)) α}
  {g : α → Transcript (oracleAndCoin W) → ℝ≥0∞} {f : α → Transcript (oracleAndCoin W') → ℝ≥0∞}

private theorem worth_eq_zero (ht : t.Classical) (hg : ∀ a x, g a x ≠ 0 → ∀ e ∈ x.base.log, ok e.1)
    {x : Transcript (oracleAndCoin W)} (bad : ¬∀ e ∈ x.base.log, ok e.1) : worth K₀.law (mute t) g x ψ = 0 := by
  induction t generalizing x with
  | done a => exact by_contra fun ne => bad (hg a x ne)
  | ask e q k ih =>
    rcases e with (_ | o) | o | o | _ | _ | _ | _ | _
    · exact ih _ (ht _) bad
    · rw [mute, worth_call]
      refine Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ (ih a (ht a) fun all => bad fun e he => all e ?_)
      rcases o with _ | _ | _ | _
      exacts [he, .tail _ he]
    all_goals first | exact o.elim | exact ht.elim | rfl

/-- A query that is not `ok` is worth nothing. -/
private theorem worth_ask_eq_zero {q : BitVec W} {k : BitVec W → Comp (Rec (oracleAndCoin W)) α}
    (ht : ∀ a, (k a).Classical) (hg : ∀ a x, g a x ≠ 0 → ∀ e ∈ x.base.log, ok e.1) (bad : ¬ok q) {x} :
    worth K₀.law (mute (.ask (.call (some (some none))) q k)) g x ψ = 0 := by
  rw [mute, worth_call]
  exact Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _
    (worth_eq_zero (x := ⟨some none, q, a⟩ :: x) (ht a) hg fun all => bad (all (q, a) (.head _)))

variable (K₀ K link) in
/-- After the other parts, `K` gives the answer to the guest the law that `K₀` gives it. -/
@[expose] def Matches : Prop := ∀ q Q (reply : BitVec W' → BitVec W) sent,
  (∀ a, link (q, reply a) ((Q, a) :: sent)) → ∀ x y rest, y.base.log = sent ++ rest → Grouped link x.base.log rest →
    (K y Q).map reply = K₀ x q

/-- The parts of one query. -/
private theorem Sends.worth_le {q sent u} (h : Sends Inv link q sent u) (law : Matches K₀ K link) {β : Type}
    {k : BitVec W × σ → Comp (Rec (oracleAndCoin W')) β} {f : β → Transcript (oracleAndCoin W') → ℝ≥0∞}
    {v : BitVec W → ℝ≥0∞} {x : Transcript (oracleAndCoin W)}
    (next : ∀ a s y, Inv s → Grouped link ((q, a) :: x.base.log) y.base.log → v a ≤ worth K.law (mute (k (a, s))) f y ψ)
    {y rest} (log : y.base.log = sent ++ rest) (linked : Grouped link x.base.log rest) :
    ∑ a, K₀ x q a * v a ≤ worth K.law (mute (u.bind k)) f y ψ := by
  induction h generalizing y with
  | @last sent Q reply s' each =>
    rw [← law q Q reply sent (fun a => (each a).1) x y rest log linked, ← tsum_fintype (L := .unconditional _),
      PMF.tsum_map_mul, tsum_fintype]
    refine Finset.sum_le_sum fun b _ => mul_le_mul_right (next _ _ (⟨some none, Q, b⟩ :: y) (each b).2 ?_) _
    change Grouped link _ ((Q, b) :: y.base.log)
    exact log ▸ linked.cons (each b).1
  | @more sent Q _ _ ih =>
    calc _ = ∑ b, K y Q b * ∑ a, K₀ x q a * v a := by
          rw [← Finset.sum_mul, ← tsum_fintype (L := .unconditional _) (K y Q), PMF.tsum_coe, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_right (ih b (y := ⟨some none, Q, b⟩ :: y) (congrArg _ log)) _

/-- If `K` gives the answers the law that `K₀` gives them, the host loses nothing of what good queries are worth. -/
theorem Hands.worth_le (h : Hands H Inv ok link) (law : Matches K₀ K link) (ht : t.Classical)
    (hg : ∀ a x, g a x ≠ 0 → ∀ e ∈ x.base.log, ok e.1)
    (le : ∀ a x y, Grouped link x.base.log y.base.log → g a x ≤ f a y) {x y s}
    (hs : Inv s) (linked : Grouped link x.base.log y.base.log) :
    worth K₀.law (mute t) g x ψ ≤ worth K.law (mute (simulate H 0 t s)) (fun r => f r.1) y ψ := by
  induction t generalizing x y s with
  | done a => exact le a x y linked
  | ask e q k ih =>
    rcases e with (_ | _ | _ | _ | _) | o | o | _ | _ | _ | _ | _
    · obtain ⟨s', inv, e⟩ := h.note q s hs
      rw [simulate, e]
      exact ih _ (ht _) (inv _) linked
    · obtain ⟨s', inv, e⟩ := h.coin q s hs
      simp only [simulate, e, rename_ask, renameQuery, rename_done, ITree.ask_bind, ITree.done_bind, mute, worth_call]
      refine Finset.sum_le_sum fun a _ => mul_le_mul' (le_of_eq ?_) (ih a (ht a) (inv a) linked)
      simp only [AnswerLaw.law, OracleLaw.withCoin]
    · by_cases good : ok q
      · rw [simulate, mute, worth_call]
        exact (h.ask q s good hs).placed.worth_le law
          (fun a s y inv linked => ih a (ht a) (x := ⟨some none, q, a⟩ :: x) inv linked) rfl linked
      · exact (worth_ask_eq_zero ht hg good).trans_le zero_le
    all_goals first | exact o.elim | exact ht.elim | exact zero_le

private theorem logOf_ask (q a : BitVec W) (es) : logOf (.call ⟨some none, q, a⟩ :: es) = logOf es ++ [(q, a)] := by
  simp [logOf, exchanges, Transcript.base, Transcript.log]

/-- The parts of one query on a path. -/
private theorem Sends.path {q sent u} (h : Sends Inv link q sent u) {β : Type}
    {k : BitVec W × σ → Comp (Rec (oracleAndCoin W')) β} {p r} (path : (u.bind k).Path p r) :
    ∃ a s es p', link (q, a) (es ++ sent) ∧ Inv s ∧ (k (a, s)).Path p' r ∧
      eventsOf 0 p = es.reverse.map (fun e => .call ⟨some none, e.1, e.2⟩) ++ eventsOf 0 p' ∧
      logOf (eventsOf 0 p) = logOf (eventsOf 0 p') ++ es := by
  induction h generalizing p with
  | @last sent Q reply s' each =>
    obtain ⟨a, p', rfl, rest⟩ := ITree.path_ask.1 path
    exact ⟨_, _, [(Q, a)], p', (each a).1, (each a).2, rest, rfl, logOf_ask ..⟩
  | @more sent Q _ _ ih =>
    obtain ⟨b, _, rfl, rest⟩ := ITree.path_ask.1 path
    obtain ⟨a, s, es, p', linked, inv, rest, events, log⟩ := ih b rest
    refine ⟨a, s, es ++ [(Q, b)], p', List.append_assoc .. ▸ linked, inv, rest, ?_,
      (logOf_ask ..).trans (log ▸ List.append_assoc ..)⟩
    rw [List.reverse_append]
    exact congrArg _ events

/-- If the queries are almost surely `ok`, a path of the host on which the exchanges up to each time are `fine` has the
events of a path of the guest. -/
theorem Hands.exists_path (h : Hands H Inv ok link) {fine : List (BitVec W' × BitVec W') → Prop}
    (possible : ∀ e es x rest, link e es → Grouped link x.base.log rest → fine (es ++ rest) → K₀ x e.1 e.2 ≠ 0)
    (ht : t.Classical) (hg : ∀ a x, g a x ≠ 0 → ∀ e ∈ x.base.log, ok e.1) (le : ∀ a x, g a x ≤ 1)
    {x y s} (hs : Inv s) (linked : Grouped link x.base.log y) (sure : 1 ≤ worth K₀.law (mute t) g x ψ) {p' r}
    (path : (simulate H 0 t s).Path p' r) (isFine : ∀ z, z <:+ logOf (eventsOf 0 p') ++ y → fine z) :
    ∃ p, t.Path p r.1 ∧ Grouped (Passed link) (eventsOf 0 p) (eventsOf 0 p') := by
  have still {x o q k a} (sure : 1 ≤ worth K₀.law (.ask (.call o) q k) g x ψ) (possible : K₀.law x o q a ≠ 0) :
      1 ≤ worth K₀.law (k a) g (⟨o, q, a⟩ :: x) ψ :=
    (PMF.eq_one_of_one_le_tsum (sure.trans_eq ((worth_call ..).trans (tsum_fintype _).symm))
      (fun _ => Tape.worth_le fun _ b _ => le b) possible).ge
  have tossed q a (es : List (QL.Event (oracleAndCoin W'))) : logOf (.call ⟨none, q, a⟩ :: es) = logOf es := by
    simp [logOf, exchanges, Transcript.base, Transcript.log]
  induction t generalizing x y s p' with
  | done a => cases path; exact ⟨[], .done _, .nil⟩
  | ask e q k ih =>
    rcases e with (_ | _ | _ | _ | _) | o | o | _ | _ | _ | _ | _
    · obtain ⟨s', inv, e⟩ := h.note q s hs
      rw [simulate, e] at path
      obtain ⟨a, p', rfl, rest⟩ := ITree.path_ask.1 path
      obtain rfl : a = 0 := Subsingleton.elim (α := BitVec 0) ..
      obtain ⟨p, run, same⟩ := ih _ (ht _) (inv _) linked sure rest isFine
      exact ⟨_, .ask _ run, same.cons (u := [_]) rfl⟩
    · obtain ⟨s', inv, e⟩ := h.coin q s hs
      rw [simulate, e] at path
      obtain ⟨a, p', rfl, rest⟩ := ITree.path_ask.1 path
      obtain ⟨p, run, same⟩ := ih a (ht a) (inv a) (x := ⟨none, q, a⟩ :: x) linked
        (still sure (by simp [AnswerLaw.law, OracleLaw.withCoin])) rest (tossed q a _ ▸ isFine :)
      exact ⟨_, .ask _ run, same.cons (u := [_]) rfl⟩
    · have good : ok q := by_contra fun bad => not_le.2 one_pos (sure.trans_eq (worth_ask_eq_zero ht hg bad))
      rw [simulate] at path
      obtain ⟨a, s', es, p', one, inv, rest, events, log⟩ := (h.ask q s good hs).placed.path path
      rw [List.append_nil] at one
      rw [log, List.append_assoc] at isFine
      obtain ⟨p, run, same⟩ := ih a (ht a) inv (x := ⟨some none, q, a⟩ :: x) (linked.cons one)
        (still sure (possible _ _ x _ one linked (isFine _ (List.suffix_append ..)))) rest isFine
      exact ⟨_, .ask _ run, events ▸ same.cons ⟨es, one, rfl⟩⟩
    all_goals first | exact o.elim | exact ht.elim | exact absurd sure (not_le.2 one_pos)

end

/-- If each path of `Q` whose exchanges are not `Z` has the events of a fair path of `A`, the records included, up to
`link`, then `Q` executes what `A` executes, up to `link`, unless its exchanges are `Z`. -/
theorem _root_.QL.Executes.unless_of_paths {Ω Ω' α : Type} [DecidableEq Ω] [DecidableEq Ω'] {ar : Arity Ω Empty}
    {ar' : Arity Ω' Empty} {fair Z} {ps ps' : List ℕ} {input input' : List Word} {m m' N N' : ℕ}
    {A : Prog Ω Empty} {Q : Prog (Adjoin Ω') Empty} [Withheld none Q] {B : Behavior (Sight ar) α}
    {spells : BitVec m → α → Prop} {spells' : BitVec m' → α → Prop}
    {link : List (QL.Event ar) → List (QL.Event ar') → Prop}
    {t : Comp (Rec ar') (BitVec m')} (h : Executes ar fair ps input A B spells) (hA : A.Classical)
    (output : ∀ T, N' ≤ T → Q.output (Rec ar') ps' 0 T input' m' = t)
    (paths : ∀ p' r', t.Path p' r' → ¬Z (exchanges (eventsOf 0 p')) → ∃ p r,
      ((louder A).output (Rec ar) ps 0 N input m).Path p r ∧ (∀ e, .call e ∈ eventsOf 0 p → fair e) ∧
        link (eventsOf 0 p) (eventsOf 0 p') ∧ ∀ a, spells r a → spells' r' a) :
    Executes ar' ⊤ ps' input' (silence Q)
      (Behavior.unless (fun l' o => ∃ l, link (l.map (·.1)) (l'.map (·.1)) ∧ B l o) Z)
      fun r o => ∀ a ∈ o, spells' r a := by
  refine Exhibits.executes fun T _ p' r' ⟨fuel, path'⟩ _ => ?_
  by_cases out : Z (exchanges (eventsOf 0 p'))
  · exact ⟨_, [], none, (List.append_nil _).symm, idle_nil, .inr ⟨rfl, by rwa [map_fst_annotate]⟩, nofun⟩
  obtain ⟨l', run', rfl⟩ := ITree.path_map.1 path'
  have whole : t.Path p' (l'.1.result m') := by
    rw [← output _ (le_max_right fuel N')]
    exact ITree.path_map.2 ⟨l', Prog.Control.path_tree_of_le run' (.inl (le_max_left ..)), rfl⟩
  obtain ⟨p, r, path, isFair, linked, spelt⟩ := paths p' _ whole out
  obtain ⟨seen, a, events, shown, said⟩ := h.of_path hA path isFair
  rw [← events, ← map_fst_annotate T (eventsOf 0 p')] at linked
  exact ⟨_, [], some a, (List.append_nil _).symm, idle_nil, .inl ⟨a, rfl, seen, linked, shown⟩,
    fun _ e => Option.some.inj e ▸ spelt a said⟩

/-- The same without exception. -/
theorem _root_.QL.Executes.of_paths {Ω Ω' α : Type} [DecidableEq Ω] [DecidableEq Ω'] {ar : Arity Ω Empty}
    {ar' : Arity Ω' Empty} {fair} {ps ps' : List ℕ} {input input' : List Word} {m m' N N' : ℕ}
    {A : Prog Ω Empty} {Q : Prog (Adjoin Ω') Empty} [Withheld none Q] {B : Behavior (Sight ar) α}
    {spells : BitVec m → α → Prop} {spells' : BitVec m' → α → Prop}
    {link : List (QL.Event ar) → List (QL.Event ar') → Prop}
    {t : Comp (Rec ar') (BitVec m')} (h : Executes ar fair ps input A B spells) (hA : A.Classical)
    (output : ∀ T, N' ≤ T → Q.output (Rec ar') ps' 0 T input' m' = t)
    (paths : ∀ p' r', t.Path p' r' → ∃ p r,
      ((louder A).output (Rec ar) ps 0 N input m).Path p r ∧ (∀ e, .call e ∈ eventsOf 0 p → fair e) ∧
        link (eventsOf 0 p) (eventsOf 0 p') ∧ ∀ a, spells r a → spells' r' a) :
    Executes ar' ⊤ ps' input' (silence Q) (fun l' o => ∃ l, link (l.map (·.1)) (l'.map (·.1)) ∧ B l o) spells' := by
  refine (h.unless_of_paths (Z := fun _ => False) hA output fun p' r' path _ => paths p' r' path).mono ?_
  rintro l _ r (⟨a, ⟨⟩, shown⟩ | ⟨-, ⟨⟩⟩) spelt
  exact ⟨a, Behavior.to_loose shown, spelt a rfl⟩

/-! ## A guest that executes a text whatever the oracle answers -/

section
variable {W m T : ℕ} {P : Prog (Adjoin (Adjoin Empty)) Empty} {ps : List ℕ} {input : List Word} {β : Type}
  {B : Behavior (Sight (oracleAndCoin W)) β} {spells : BitVec m → β → Prop}

/-- What holds of all executions has probability one. -/
theorem prob_of_executes (halts : HaltsWith (oracleAndCoin W) P ps T input)
    (h : Executes (oracleAndCoin W) ⊤ ps input P B spells) (K : AnswerLaw W)
    {A : BitVec m → List (BitVec W × BitVec W) → Prop}
    (all : ∀ l a r, B l (some a) → spells r a → A r (logOf (l.map (·.1)))) :
    (K.law.prob P ps T input fun r => A r.out r.side.base.log) = 1 := by
  classical
  rw [← Tape.mean_const (K := K.law) (m := m) halts 1, OracleLaw.prob, OracleLaw.mean, OracleLaw.mean]
  refine if_congr .rfl (tsum_congr fun x => congrArg _ (iSup_congr fun O => ?_)) rfl
  refine congrArg _ (List.map_congr_left fun r hr => if_congr .rfl ?_ rfl)
  by_cases weight : r.weight = 0
  · simp [weight]
  obtain ⟨l, a, run, out, side⟩ := h.side hr weight fun _ _ => trivial
  have holds := all l a _ run out
  rw [logOf, side, List.reverse_reverse] at holds
  exact congrArg _ (ite_eq_left holds)

/-- The time of a guest that makes `T` steps and `Q` queries, with the prices `p` for recorder, coin and oracle. -/
@[expose] def askingTime (T Q : ℕ) (p : Prices (Adjoin (Adjoin (Adjoin Empty))) Empty) : ℕ :=
  T * (1 + p (.inl none) + p (.inl (some none))) + Q * p (.inl (some (some none)))

/-- A call costs a step; a record or a coin costs its price, and so does a query. -/
private theorem count_le (p : Prices _ _) (w : ℕ) (es : Trace (Rec (oracleAndCoin W))) :
    es.weight (Eff.count p) ≤
      es.weight (Eff.charge (Rec (oracleAndCoin W)).callSteps) * (p (.inl none) + p (.inl (some none))) +
        (logOf (eventsOf w es)).length * p (.inl (some (some none))) ∧
      (logOf (eventsOf w es)).length ≤ es.weight (Eff.charge (Rec (oracleAndCoin W)).callSteps) := by
  induction es generalizing w with
  | nil => simp [logOf, eventsOf, exchanges, Transcript.base, Transcript.log]
  | cons e es ih =>
    have := ih (topAfter w e.1 e.2)
    obtain ⟨e, _, a⟩ := e
    rcases e with (_ | _ | _ | _ | _) | (_ | _) | (_ | _) | _ | _ | _ | _
    case abort => exact a.elim
    all_goals
      simp [logOf, eventsOf, eventOf, Event.ofExchange, exchanges, Transcript.base, Transcript.log, Eff.count,
        Eff.charge, QSig.callSteps, Nat.add_mul] at this ⊢
      omega

/-- With its records, a program that halts takes at most twice its steps. -/
theorem computes_louder {T' Q : ℕ} (halts : HaltsWith (oracleAndCoin W) P ps T input)
    (steps : 2 * T + (ps.map Prog.wt).sum ≤ T')
    (few : T' ≤ Q ∨ ∀ es l, ((louder P).tree (Rec (oracleAndCoin W)) 0 0 (.start ps input) T).Path es l →
      (logOf (eventsOf 0 es)).length ≤ Q) (n : ℕ) :
    (louder P).Computes (Rec (oracleAndCoin W)) ps 0 ((louder P).outputWords _ ps 0 T n) (askingTime T' Q)
    (· = input) := by
  have all := all_tree_louder (Φ := fun l => P.length + l.2.steps ≤ T)
    ((Tape.haltsWith_iff.1 halts).2.mono fun _ _ _ => by omega)
  refine Prog.Computes.of_all (fun _ => Nat.zero_le _) ?_ n
  rintro p _ rfl
  refine all.of_path fun es l path => ?_
  obtain ⟨l₀, ⟨-, twice, -⟩, silent⟩ := all.path path
  have own : P.length + (ps.map Prog.wt).sum + l.2.steps ≤ T' := by omega
  have calls := (Prog.weight_callSteps_le path).trans (le_of_add_le_right own)
  obtain ⟨paid, queries⟩ := count_le p 0 es
  have asked : (logOf (eventsOf 0 es)).length ≤ Q := few.elim ((queries.trans calls).trans ·) (· es l path)
  have total := paid.trans (Nat.add_le_add (Nat.mul_le_mul_right _ calls) (Nat.mul_le_mul_right _ asked))
  rw [askingTime, length_louder, Nat.add_assoc 1, Nat.mul_add _ 1]
  omega

private theorem sum_wt_pair_le (κ u : ℕ) : ([κ, u].map Prog.wt).sum ≤ κ + u + 2 :=
  (Nat.add_le_add (Prog.wt_le_succ κ) (Prog.wt_le_succ u)).trans_eq (by omega)

/-- The same for a program that counts the number `u` first. -/
theorem computes_counting_louder {κ u : ℕ} (len : input.length = κ)
    (halts : HaltsWith (oracleAndCoin W) P [κ, u] T input) (pos : 0 < T) (n : ℕ) :
    (counting (louder P)).Computes (Rec (oracleAndCoin W)) [κ + u + 1]
    0 (fun _ => (louder P).outputWords _ [κ, u] 0 T n input)
      (askingTime (T * (8 * (κ + u + 1) + 11)) (T * (8 * (κ + u + 1) + 11))) (· = input ++ 0 :: .replicate u 1) := by
  refine computes_counting (computes_louder halts (Nat.add_le_add_left (sum_wt_pair_le κ u) _) (.inl le_rfl) n) len
    fun p => ?_
  have longer : 2 * T + (κ + u + 2) + (κ + 7 * u + 15) ≤ T * (8 * (κ + u + 1) + 11) := by nlinarith
  have own := Nat.mul_le_mul_right (1 + p (.inl none) + p (.inl (some none))) longer
  have asked := Nat.mul_le_mul_right (p (.inl (some (some none)))) (le_of_add_le_left longer)
  have counted := Nat.le_mul_of_pos_right (κ + 7 * u + 15) (show 0 < 1 + p (.inl none) + p (.inl (some none)) by omega)
  rw [Nat.add_mul (_ + _)] at own
  simp only [askingTime]
  omega

/-- The same for a program that is told `κ` in place of `κ` and zero, and asks at most `Q` times in each execution. -/
theorem computes_louder_of_executes {κ Q : ℕ} (halts : HaltsWith (oracleAndCoin W) P [κ, 0] T input)
    (h : Executes (oracleAndCoin W) ⊤ [κ, 0] input P B spells)
    (few : ∀ l a, B l (some a) → (logOf (l.map (·.1))).length ≤ Q) (n : ℕ) :
    (louder P).Computes (Rec (oracleAndCoin W)) [κ] 0 (fun _ => (louder P).outputWords _ [κ, 0] 0 T n input)
      (askingTime (2 * T + (κ + 2)) Q) (· = input) := by
  have run := computes_louder halts (Nat.add_le_add_left (sum_wt_pair_le κ 0) _) (.inr fun es l path => by
    obtain ⟨seen, a, events, shown, -⟩ := h.of_path halts.1 (ITree.path_map.2 ⟨l, path, rfl⟩) fun _ _ => trivial
    exact events ▸ few seen a shown) n
  have start : Prog.Store.start [κ] input = .start [κ, 0] input := by
    simp only [Prog.Store.start, Prog.Store.mk.injEq, true_and, and_true]
    exact funext fun a => by rcases a with _ | _ | _ | a <;> simp [writeAt]
  refine ⟨run.width_le, ?_⟩
  rintro p _ rfl
  exact start ▸ (run.runs p _ rfl).mono fun _ _ _ ⟨result, time⟩ => ⟨result, by simp at time ⊢; omega⟩

end

/-! ## Probabilities of events that depend on the output and the exchanges -/

variable {W m T : ℕ} {K : AnswerLaw W} {P : Prog (Adjoin (Adjoin Empty)) Empty} {ps : List ℕ} {input : List Word}
  {A B : BitVec m → Transcript (oracleAndCoin W) → Prop}

private theorem prob_split (h : HaltsWith (oracleAndCoin W) P ps T input)
    (A B : BitVec m → Transcript (oracleAndCoin W) → Prop) :
    (K.law.prob P ps T input fun r => A r.out r.side) = (K.law.prob P ps T input fun r => A r.out r.side ∧
      B r.out r.side) + K.law.prob P ps T input fun r => A r.out r.side ∧ ¬B r.out r.side := by
  rw [prob_eq_worth h.1 h.timely, prob_eq_worth h.1 h.timely fun o x => A o x ∧ B o x,
    prob_eq_worth h.1 h.timely fun o x => A o x ∧ ¬B o x, ← worth_add]
  congr 1
  funext l x
  by_cases A (l.1.result m) x <;> by_cases B (l.1.result m) x <;> simp [*]

theorem prob_add_not (h : HaltsWith (oracleAndCoin W) P ps T input)
    (A : BitVec m → Transcript (oracleAndCoin W) → Prop) :
    (K.law.prob P ps T input fun r => A r.out r.side) + (K.law.prob P ps T input fun r => ¬A r.out r.side) = 1 := by
  have one : (K.law.prob (m := m) P ps T input fun _ => True) = 1 := by
    simpa only [OracleLaw.prob, ite_true] using Tape.mean_const h 1
  simpa only [true_and, one] using (prob_split (K := K) h (fun _ _ => True) A).symm

/-- An almost sure event does not change a probability. -/
theorem prob_and (h : HaltsWith (oracleAndCoin W) P ps T input)
    (hB : (K.law.prob P ps T input fun r => B r.out r.side) = 1) (A : BitVec m → Transcript (oracleAndCoin W) → Prop) :
    (K.law.prob P ps T input fun r => A r.out r.side ∧ B r.out r.side) =
      K.law.prob P ps T input fun r => A r.out r.side := by
  have never := prob_add_not (K := K) h B
  rw [hB] at never
  rw [prob_split h A B, le_zero_iff.1 ((OracleLaw.prob_mono fun _ => And.right).trans_eq
    ((ENNReal.add_right_inj ENNReal.one_ne_top).1 (never.trans (add_zero _).symm))), add_zero]

theorem prob_inf (h : HaltsWith (oracleAndCoin W) P ps T input) {A B : List (BitVec W × BitVec W) → Prop}
    (hA : (K.law.prob (m := m) P ps T input fun r => A r.side.base.log) = 1)
    (hB : (K.law.prob (m := m) P ps T input fun r => B r.side.base.log) = 1) :
    (K.law.prob (m := m) P ps T input fun r => (A ⊓ B) r.side.base.log) = 1 :=
  (prob_and (B := fun _ y => B y.base.log) h hB fun _ y => A y.base.log).trans hA

open Prog in
private theorem length_log_exec {O R fuel p base} {c : Control _ _ Unit} {K : QBank} {x r} (h : c.WellFormed p base K.W)
    (hr : r ∈ exec (oracleAndCoin W) O R fuel (c.cfg K x)) :
    r.1.side.base.log.length = x.base.log.length + r.2.calls (.inl (some none)) := by
  induction fuel generalizing c K x r with
  | zero => exact List.mem_singleton.1 hr ▸ rfl
  | succ fuel ih =>
    obtain ⟨b, hb, τ, charges, r', rest, rfl⟩ := mem_exec_succ h hr
    have step : b.side.base.log.length = x.base.log.length + Trace.counts b.events (.inl (some none)) := by
      have shape := h.next (Θ := (oracleAndCoin W).qsig)
      generalize c.next _ base = t at shape hb
      cases shape <;> simp only [Transition.branches, branches, List.mem_flatMap, List.mem_singleton] at hb
      case silent => exact hb ▸ rfl
      case call o _ _ _ => obtain ⟨_, rfl, rfl⟩ := hb; rcases o with _ | _ | _ | _ <;> rfl
      case measure => obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := hb; rfl
      case qcall o _ _ _ _ _ | idle o _ _ => exact o.elim
      all_goals obtain ⟨_, rfl, rfl⟩ := hb; rfl
    rw [ih (h.next.of_mem_branches hb).2 rest, step, add_assoc, ← charges.calls]
    exact congrArg _ (congrArg (· + _) (zero_add _).symm)

/-- A bound for the time of each run by the number of its queries. -/
theorem prob_cost {F : ℕ → ℕ} (timed : ∀ O, ∀ r ∈ runsWith (ar := oracleAndCoin W) P ps T input O 0,
    r.cost ≤ F (r.calls (.inl (some none)))) {A : List (BitVec W × BitVec W) → ℕ → Prop}
    (sure : (K.law.prob (m := m) P ps T input fun r => ∀ c ≤ F r.side.base.log.length, A r.side.base.log c) = 1) :
    (K.law.prob (m := m) P ps T input fun r => A r.side.base.log r.cost) = 1 := by
  classical
  refine prob_le_one.antisymm (sure.ge.trans ?_)
  unfold OracleLaw.prob OracleLaw.mean
  split
  swap
  · exact le_rfl
  refine ENNReal.tsum_le_tsum fun t => mul_le_mul_right (iSup_mono fun O => List.sum_le_sum fun r hr => ?_) _
  have time : r.cost ≤ F r.side.base.log.length := by
    obtain ⟨r, mem, rfl⟩ := List.mem_map.1 hr
    exact (timed O _ (List.mem_map_of_mem mem)).trans_eq
      (congrArg F ((length_log_exec Prog.Control.wellFormed_start mem).trans (zero_add _)).symm)
  by_cases all : ∀ c ≤ F r.side.base.log.length, A r.side.base.log c
  · simp only [ite_eq_left all, ite_eq_left (all _ time), le_refl]
  · simp [all]

/-- The runs that halt take at most `F q` steps, where `q` is the number of queries. -/
abbrev Timed (W : ℕ) (P : Prog (Adjoin (Adjoin Empty)) Empty) (ps : List ℕ) (input : List Word) (F : ℕ → ℕ) : Prop :=
  P.AtHalt (oracleAndCoin W) ps 0 (fun r => r.cost ≤ F (r.calls (.inl (some none)))) (· = input)

/-- The program `P'` halts, has the laws of `P` and shows its events; what takes `P` at most `c` steps takes `P'`
at most `slow c` steps. -/
structure Mirrors (W m : ℕ) (P' : Prog (Adjoin (Adjoin Empty)) Empty) (ps' : List ℕ) (input' : List Word) (T' : ℕ)
    (P : Prog (Adjoin (Adjoin Empty)) Empty) (ps : List ℕ) (input : List Word) (T : ℕ) (slow : ℕ → ℕ) : Prop where
  halts : HaltsWith (oracleAndCoin W) P' ps' T' input'
  law (K : AnswerLaw W) (E : BitVec m → Transcript (oracleAndCoin W) → Prop) :
    (K.law.prob P' ps' T' input' fun r => E r.out r.side) = K.law.prob P ps T input fun r => E r.out r.side
  events {α} {B : Behavior (Sight (oracleAndCoin W)) α} {spells : BitVec m → α → Prop} :
    Executes _ ⊤ ps input P B spells →
    Executes _ ⊤ ps' input' P' (fun l o => ∃ l₀, l₀.map (·.1) = l.map (·.1) ∧ B l₀ o) spells
  timed {F} : Timed W P ps input F → Timed W P' ps' input' fun q => slow (F q)

theorem Mirrors.refl (h : HaltsWith (oracleAndCoin W) P ps T input) : Mirrors W m P ps input T P ps input T id :=
  ⟨h, fun _ _ => rfl, fun run => run.mono fun l o _ shown spelt => ⟨o, Behavior.to_loose ⟨l, rfl, shown⟩, spelt⟩, id⟩

/-- Each query costs a step. -/
theorem prob_length (h : HaltsWith (oracleAndCoin W) P ps T input) :
    (K.law.prob (m := m) P ps T input fun r => r.side.base.log.length ≤ T) = 1 := by
  have count (x : Transcript (oracleAndCoin W)) : x.base.log.length ≤ price x := by
    induction x with
    | nil => rfl
    | cons e x ih =>
      obtain ⟨_ | _ | _ | _, q, a⟩ := e
      exacts [le_add_left ih, (Nat.succ_le_succ ih).trans_eq (Nat.add_comm _ 1)]
  refine prob_le_one.antisymm ?_
  rw [prob_eq_worth h.1 h.timely fun _ x => x.base.log.length ≤ T]
  refine (worth_const (Tape.haltsWith_iff.1 h).2.total 1).ge.trans
    (val_drawn_mono_of_price fun es l path ν spent => (ite_eq_left ?_).ge)
  have := (Tape.haltsWith_iff.1 h).2.path path
  have := count ν.1
  replace spent := spent.trans (Nat.zero_add _)
  omega

end QL.Expand

/-! ## What a text shows -/

namespace QL.Expand

open Crypto Common Machine

variable {I α : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] {bd : I → ℕ} {W N Q : ℕ} {t : Alg (Ask I O) α}

/-- Whatever the oracle answers, the exchanges of an execution cost at most what the queries of the text cost. -/
theorem sum_logOf_le {p : I → ℕ} {c : BitVec W → ℕ} (price : ∀ q x, IsQuery q x → c q ≤ p x)
    (few : t.wp ((Laws.on ⊤).fn (Sum.elim (fun _ => 0) fun x => (p x : ENNReal))) 0 0 ≤ Q) {l y}
    (run : t.Shown (askDisplay bd W) l (some y)) : ((logOf (l.map (·.1))).map (c ·.1)).sum ≤ Q := by
  let μ (l : List (Sight (oracleAndCoin W))) := ((logOf (l.map (·.1))).map (c ·.1)).sum
  have add l l' : μ (l ++ l') = μ l + μ l' := by
    simp only [μ, logOf, exchanges, Transcript.base, Transcript.log, List.map_append, List.filterMap_append,
      List.reverse_append, List.sum_append]
    exact add_comm ..
  have none {l} (h : ∀ s ∈ l, ∀ q a, s.1 ≠ .call ⟨some none, q, a⟩) : μ l = 0 := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      rw [← List.singleton_append, add, ih fun s hs => h s (.tail _ hs)]
      obtain ⟨⟨_ | _ | ⟨⟨⟩⟩, q, a⟩ | _ | _, _⟩ := s
      all_goals first | rfl | exact absurd rfl (h _ (.head _) q a)
  have idle {l : List (Sight (oracleAndCoin W))} (h : Idle l) : μ l = 0 := none fun s hs q a same => by
    obtain ⟨_, _, act | act⟩ := h s hs <;> cases same.symm.trans act
  have mapped {β : Type} {l : List (Sight (oracleAndCoin W))} {xs : List β} {g} (e : l.map (·.1) = xs.map g)
      (h : ∀ x q a, g x ≠ .call ⟨some Option.none, q, a⟩) : μ l = 0 := none fun s hs q a same =>
    have ⟨x, _, shown⟩ := exists_of_map_eq e hs
    h x q a (shown.trans same)
  refine Nat.cast_le.1 (le_self_add.trans ((run.whole.le_wp (μ := fun l => μ l) (fun _ _ _ _ => trivial)
    Nat.cast_zero (by simp [add]) ?_ ?_).trans few))
  · rintro (n | x) _ _ ⟨_, rfl, _, _, rfl, first, shown⟩ <;> rw [add, idle first, zero_add]
    · obtain ⟨_, coins, -⟩ := shown
      exact (Nat.cast_eq_zero.2 (mapped coins nofun)).le
    · obtain ⟨-, ⟨⟩⟩ | ⟨_, ⟨q, _, asked, -, call⟩, -⟩ := shown
      simp only [μ, call]
      exact Nat.cast_le.2 (price q x asked)
  · rintro _ _ _ ⟨rfl, _, _, rfl, first, ⟨-, ⟨⟩⟩ | ⟨_, words, -⟩⟩
    rw [add, idle first, mapped words nofun, Nat.cast_zero]

/-- An execution has at most as many exchanges as the text has queries; each of them has the price `N`. -/
theorem length_logOf_le (few : t.wp ((Laws.on ⊤).fn (Sum.elim (fun _ => 0) fun _ => (N : ENNReal))) 0 0 ≤ Q) {l y}
    (run : t.Shown (askDisplay bd W) l (some y)) : (logOf (l.map (·.1))).length * N ≤ Q := by
  simpa using sum_logOf_le (c := fun _ => N) (fun _ _ _ => le_rfl) few run

end QL.Expand

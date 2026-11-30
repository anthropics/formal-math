/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Letters.Clerk.Asked
public import QLStatement.Base.Tie.Run.Replies
import QL.Machine.Runs.Markov
import Crypto.Machine.Paths
import QL.Machine.Recorded.StoppedLaw
import QL.Machine.Recorded.Alike

/-! # A deterministic program on letters whose queries a clerk answers by a function -/

public section

open scoped ENNReal

namespace QL.Common.Letter

open Alg Crypto Machine Tape

variable {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc.Injective I] {F : ∀ y, O y}
  {charge : I → ℝ≥0∞ →o ℝ≥0∞} {c : List (List Bool)}

variable (charge) in
/-- The value `v` of what follows, as it is seen before the queries whose answers have been begun. -/
private noncomputable def bill (log : Log) (v : ℝ≥0∞) : ℝ≥0∞ :=
  (queriesMade log).foldl (fun v s => (read s).elim ⊤ (charge · v)) v

variable (I) in
/-- The strings that have been sent spell queries. -/
private def Legible (log : Log) : Prop := ∀ s ∈ queriesMade log, (read s : Option I) ≠ none

section
omit [∀ x, Enc (O x)] [Enc.Injective I]

private theorem bill_mono (log : Log) : Monotone (bill charge log) := by
  unfold bill
  induction queriesMade log with
  | nil => exact monotone_id
  | cons s _ ih =>
    exact fun v w le => ih (by dsimp only; cases (read s : Option I); exacts [le_rfl, (charge _).mono le])

private theorem bill_eq {log : Log} (h : ¬Legible I log) (v w) : bill charge log v = bill charge log w := by
  unfold bill
  unfold Legible at h
  generalize queriesMade log = l at h
  induction l generalizing v w with
  | nil => exact (h nofun).elim
  | cons s l ih =>
    by_cases unread : (read s : Option I) = none
    · simp [unread]
    · exact ih _ _ fun all => h (List.forall_mem_cons.2 ⟨unread, all⟩)

end

variable (F) in
/-- The oracle for `F`. -/
abbrev oracleFor : OracleClass I O := fun y => {.pure (some (F y))}

omit [Enc.Injective I] in
private theorem leads_paid {u} (y : I) : Leads (oracleFor F) u ⊤ ((exchange y).Shown lettersSeen)
    (fun log => AtRest log ∧ queriesMade log = c)
    fun o log => AtRest log ∧ o = some (F y) ∧ queriesMade log = bitsOf y :: c := by
  let J (log : Log) := queriesMade log = (if (pending log).2 = [] then [] else [bitsOf y]) ++ c
  have paid log a (sent : (pending log).1 = bitsOf y) (now : J log) :
      queriesMade ((wordOf none, a) :: log) = bitsOf y :: c := by
    by_cases (pending log).2 = [] <;> simp_all [J, queriesMade, bit_wordOf]
  refine .start (leads_exchange (J := J) trivial (fun _ _ _ fresh now => ?_) (fun _ _ _ sent e now => ?_)
    fun _ _ sent _ fits now => ⟨by simpa [possible, AllowedAnswers.add] using fits, paid _ _ sent now⟩)
    fun _ now => ⟨now.1, by simp [J, now]⟩
  · simpa [J, queriesMade, pending, bit_wordOf, fresh] using now
  · simpa [J, pending, bit_wordOf, e] using paid _ _ sent now

variable (F) in
/-- The queries of a text that is answered by `F`. -/
abbrev asking : Display (askSig I O) I := .queries fun y o => o = some (F y)

omit [Enc.Injective I] in
theorem leads_queries {u} {t : Alg (askSig I O) γ} : Leads (oracleFor F) u ⊤ ((t.subst exchange).Shown lettersSeen)
    (fun log => AtRest log ∧ queriesMade log = c) fun a log => AtRest log ∧
      ∃ l, t.Shown (asking F) l (some a) ∧ queriesMade log = (l.map bitsOf).reverse ++ c := by
  induction t generalizing c with
  | pure a => exact .pure fun _ now => ⟨now.1, [], shown_pure.2 ⟨rfl, rfl⟩, by simpa using now.2⟩
  | ask y =>
    exact (leads_paid y).imp fun _ _ => .imp_right fun paid =>
      ⟨[y], ⟨rfl, fun _ same => Option.some.inj same ▸ paid.1⟩, by simpa using paid.2⟩
  | note v => exact .quiet (fun _ _ => logOf_note) fun _ _ _ _ now => ⟨now.1, [], rfl, by simpa using now.2⟩
  | bind t k ih ih' =>
    exact .bind ih fun a => .each fun log ⟨rest, early, first, paid⟩ => ((ih' a).at log ⟨rest, paid⟩).imp
      fun _ _ => .imp_right fun ⟨late, second, paid⟩ => ⟨early ++ late, first.bind second, by simp [paid]⟩
  | loop b s ih =>
    refine .start (.loop (inv := fun s' log => AtRest log ∧ ∃ early, queriesMade log = (early.map bitsOf).reverse ++ c ∧
      ∀ l a, (Alg.loop b s').Shown (asking F) l (some a) → (Alg.loop b s).Shown (asking F) (early ++ l) (some a))
      (fun s' => .each fun log ⟨rest, early, paid, before⟩ => ((ih s').at log ⟨rest, paid⟩).imp ?_) s)
      fun _ now => ⟨now.1, [], by simpa using now.2, fun _ _ => id⟩
    rintro (s'' | a) _ ⟨rest, late, one, paid⟩ <;> refine ⟨rest, early ++ late, ?_, ?_⟩
    exacts [by simp [paid], fun l a next => List.append_assoc .. ▸ before _ a (one.more next),
      before _ a one.last, by simp [paid]]

open Classical in
private theorem prob_eq {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {K : OracleLaw ar} {P ps T input m}
    (classical : P.Classical) (A : BitVec m → Transcript ar → Prop) : (K.prob P ps T input fun r => A r.out r.side) =
      ∑' z, lawOf K (mute (stopped ar P ps input T m)) [] z * z.1.elim 0 fun r => if A r z.2 then 1 else 0 :=
  mean_eq_stopped classical fun r z => if A r z then 1 else 0

/-- An event of positive probability occurs in a run that is not broken off. -/
private theorem exists_occurs {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {K : OracleLaw ar} {P ps T input m}
    {A : BitVec m → Transcript ar → Prop} (h : (K.prob P ps T input fun r => A r.out r.side) ≠ 0) :
    P.Classical ∧ ∃ r z, lawOf K (mute (stopped ar P ps input T m)) [] (some r, z) ≠ 0 ∧ A r z := by
  have classical := OracleLaw.classical_of_mean_ne_zero h
  rw [prob_eq classical] at h
  obtain ⟨⟨_ | r, z⟩, occurs⟩ := not_forall.1 (mt ENNReal.tsum_eq_zero.2 h)
  · simp at occurs
  · exact ⟨classical, r, z, by simpa [and_comm] using occurs⟩

variable {S : Interface} [Coins S] {E : Fn S} {s : ∀ y, ℕ → Alg S (Option (O y × ℕ))} {m m' : ℕ}
  [∀ y, Enc.Injective (O y)] (answers : ∀ y left k, (s y left).wp E 0 k ≤ charge y (k (some (F y, 0))))
include answers

omit answers [Enc.Injective I] [∀ y, Enc.Injective (O y)] in
theorem Replied.cons {log : Log} {q} (h : Replied F log) : Replied F ((q, reply F log q) :: log) :=
  forall_suffix_cons h rfl

omit answers in
variable (F) in
/-- The tray of the clerk agrees with the exchanges. -/
private def Mirrors (tray : Tray) (log : Log) : Prop :=
  Legible I log → (Ended (oracleFor F) log ∧ Holding (oracleFor F) tray log) ∧ (tray.2 ≠ none → (pending log).2 ≠ [])

/-- The clerk answers as the oracle does. -/
private theorem wp_clerk {q left tray log} (mirror : Mirrors F tray log) :
    ∃ tray', Mirrors F tray' ((q, reply F log q) :: log) ∧ ∀ k,
      bill charge log ((clerk s (.inr (q, left)) tray).wp E 0 k) ≤
        bill charge ((q, reply F log q) :: log) (k (some ((reply F log q, 0), tray'))) := by
  by_cases legible : Legible I log
  swap
  · refine ⟨tray, fun all => (legible fun s mem => all s (List.mem_append_right _ mem)).elim, fun k => ?_⟩
    rw [bill, bill, queriesMade, List.foldl_append]
    exact (bill_eq legible ..).le
  obtain ⟨⟨ended, holds⟩, started⟩ := mirror legible
  obtain ⟨sent, rest⟩ := tray
  have mirrors {tray'} (out : (clerk (S := S) (fun y _ => .pure (some (F y, 0))) (.inr (q, left)) (sent, rest)).Out ⊤
      (some ((reply F log q, 0), tray'))) := out_clerk (L := oracleFor F)
    (fun y _ => .pure (by rintro _ ⟨⟩; exact ⟨_, rfl, (PMF.mem_support_pure_iff ..).2 rfl⟩)) ended holds out
  simp only [clerk] at mirrors ⊢
  obtain fetches | ⟨b, send⟩ := Option.eq_none_or_eq_some (bit q)
  swap
  · have none : reply F log q = fetch _ := by rw [reply, send, Option.elim]
    simp only [send, none] at mirrors ⊢
    exact ⟨_, fun _ => ⟨mirrors rfl, fun h => (h rfl).elim⟩, fun k => by simp [bill, queriesMade, send]⟩
  have handed (l : List Bool) (more : (l.casesOn ([], none) fun _ l => (sent, some l) : Tray).2 ≠ none) :
      (pending ((q, word 64 (bitsOf l.head?)) :: log)).2 ≠ [] := by
    cases l
    exacts [(more rfl).elim, by simp [pending, fetches, bit_word]]
  simp only [fetches] at mirrors ⊢
  obtain _ | rest := rest
  · have empty : (pending log).2 = [] := holds.2
    have begun (v) : bill charge ((q, reply F log q) :: log) v = bill charge log ((read sent).elim ⊤ (charge · v)) := by
      simp [bill, queriesMade, fetches, empty, holds.1]
    obtain unread | ⟨y, found⟩ := Option.eq_none_or_eq_some (read sent : Option I)
    · exact ⟨default, fun all => (all sent (by simp [queriesMade, fetches, empty, holds.1]) unread).elim,
        fun k => (bill_mono log le_top).trans_eq (by rw [begun, unread, Option.elim])⟩
    have first : reply F log q = word _ (bitsOf (bitsOf (F y)).head?) := by
      simp [reply, fetches, empty, holds.1, found, List.head?_eq_getElem?]
    simp only [found, begun] at mirrors ⊢
    simp only [first] at mirrors ⊢
    exact ⟨_, fun _ => ⟨mirrors ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, handed _⟩, fun k => bill_mono log (answers ..)⟩
  · obtain ⟨y, a, spelt, ⟨_, rfl, lawful⟩, whole⟩ := holds.2
    obtain ⟨⟩ := (PMF.mem_support_pure_iff ..).1 lawful
    have next : reply F log q = word _ (bitsOf rest.head?) := by
      simp [reply, fetches, holds.1, show sent = _ from spelt, read_bitsOf, ← whole, List.head?_eq_getElem?,
        List.getElem?_append_right]
    simp only [next] at mirrors ⊢
    refine ⟨_, fun _ => ⟨mirrors ⟨_, rfl, rfl⟩, handed _⟩, fun k => ?_⟩
    rw [bill, bill, queriesMade, ite_eq_right fun h => started nofun h.2]
    rfl

/-- A run with the oracle that ends in time without coins is the run with the clerk. -/
private theorem exists_replied {fuel left c tray x r z}
    (sober : Prog.Sober c) (occurs : lawOf (AnswerLaw.law (W := 64 * 1) fun e q => .pure (reply F e.base.log q))
      (mute (brokenOff _ m fuel left c)) x (some r, z) ≠ 0) (silent : z.log = []) (replied : Replied F x.base.log)
    (mirrors : Mirrors F tray x.base.log) :
    x.log = [] ∧ ∃ p D, (c.tree (Rec _) 0 fuel).Path p D ∧ r = D.1.result m ∧
      let log := logOf (eventsOf 0 p) ++ x.base.log
      z.base.log = log ∧ Replied F log ∧ ∀ g (G : _ → ℝ≥0∞), (∀ r j tray, g (some (some (r, j), tray)) ≤ G r) →
        bill charge x.base.log (((carriedOn (ar := oracleAndCoin (64 * 1)) pass m' fuel left c).hosted (clerk s)
          tray).wp E 0 g) ≤ bill charge log (G (D.1.result m')) := by
  have broken {x} : lawOf (AnswerLaw.law (W := 64 * 1) fun e q => .pure (reply F e.base.log q))
      (mute (Comp.abort : Comp _ (BitVec m))) x (some r, z) = 0 := by
    rw [mute_abort]
    exact PMF.pure_apply_of_ne _ _ nofun
  induction fuel generalizing left c tray x with
  | zero => exact (occurs broken).elim
  | succ fuel ih =>
    by_cases final : c.Final
    · rw [brokenOff_final final] at occurs
      obtain ⟨⟩ := (PMF.mem_support_pure_iff ..).1 occurs
      rw [carriedOn_final final, Prog.Control.tree_final final]
      exact ⟨silent, [], _, .done _, rfl, rfl, replied, fun _ _ le => bill_mono _ (le ..)⟩
    rw [Prog.Control.tree_succ final]
    obtain ⟨d, e, next⟩ | ⟨o, q, k, e, next⟩ := sober.next (ar := recording (oracleAndCoin (64 * 1)))
    · rw [brokenOff_silent final e] at occurs
      split at occurs
      · exact (occurs broken).elim
      obtain ⟨quiet, p, D, path, rest⟩ :=
        ih next occurs replied mirrors
      rw [carriedOn_silent sober final e, ite_eq_right (by omega), e]
      exact ⟨quiet, p, (D.1, _), ITree.path_map.2 ⟨D, path, rfl⟩, rest⟩
    rw [brokenOff_call final e] at occurs
    split at occurs
    · exact (occurs broken).elim
    obtain _ | _ | _ | ⟨⟨⟩⟩ := o <;> simp only [Option.elim] at *
    · obtain ⟨quiet, p, D, path, rest⟩ :=
        ih (next _) occurs replied mirrors
      rw [carriedOn_record sober final e next, ite_eq_right (by omega), e]
      exact ⟨quiet, ⟨.call none, q, (0 : BitVec 0)⟩ :: p, (D.1, _), .ask _ (ITree.path_map.2 ⟨D, path, rfl⟩), rest⟩
    · obtain ⟨a, -, later⟩ := (PMF.mem_support_bind_iff ..).1 occurs
      cases (ih (tray := tray) (x := ⟨none, q, a⟩ :: x) (next a)
        later replied mirrors).1
    obtain ⟨_, drawn, later⟩ := (PMF.mem_support_bind_iff ..).1 occurs
    obtain rfl := (PMF.mem_support_pure_iff ..).1 drawn
    obtain ⟨tray', mirrors, paid⟩ :=
      wp_clerk answers (q := q) (left := left - callCost (oracleAndCoin (64 * 1)) (some none))
      mirrors
    obtain ⟨quiet, p, D, path, read, rest⟩ := ih (x := ⟨some none, q, _⟩ :: x) (next _)
      later replied.cons mirrors
    rw [carriedOn_call sober final e next, ite_eq_right (by omega), e]
    refine ⟨quiet, ⟨.call (some (some none)), q, _⟩ :: p, (D.1, _), .ask _ (ITree.path_map.2 ⟨D, path, rfl⟩), read, ?_⟩
    rw [show logOf (eventsOf 0 (_ :: p)) = logOf (eventsOf 0 p) ++ [(q, reply F x.base.log q)] from
      logOf_append [_] _, List.append_assoc]
    refine ⟨rest.1, rest.2.1, fun g G le => le_trans (bill_mono _ (le_of_eq ?_)) ((paid fun o =>
      o.elim (g none) fun a => ((if left - callCost (oracleAndCoin (64 * 1)) (some none) < a.1.2 then .pure none else
        carriedOn (ar := oracleAndCoin (64 * 1)) pass m' fuel
          (left - callCost (oracleAndCoin (64 * 1)) (some none) - a.1.2)
          (k a.1.1).1).hosted (clerk s) a.2).wp E 0 g).trans (rest.2.2 g G le))⟩
    exact congrArg (wp E 0 (clerk ..)) (funext (by rintro (_ | _) <;> rfl))

omit answers in
theorem Replied.ended {log : Log} (h : Replied F log) : Ended (oracleFor F) log := by
  have heard {log : Log} {q y} (fetch : bit q = none) (sent : (pending log).1 = bitsOf y) :
      bit (reply F log q) = (bitsOf (F y))[(pending log).2.length]? := by
        simp [reply, bit_word, fetch, sent, read_bitsOf]
  have begun {log : Log} (h : Replied F log) (y) (sent : (pending log).1 = bitsOf y) :
      (pending log).2 <+: bitsOf (F y) := by
    induction log with
    | nil => exact List.nil_prefix
    | cons e log ih =>
      rw [pending] at sent ⊢
      obtain fetch | ⟨_, send⟩ := Option.eq_none_or_eq_some (bit e.1) <;>
        obtain got | ⟨b, got⟩ := Option.eq_none_or_eq_some (bit e.2) <;> simp only [*, Option.elim] at sent ⊢
      any_goals exact List.nil_prefix
      exact (prefix_and_some _).1 ⟨ih (fun e' _ last => h e' _ (last.trans (List.suffix_cons ..))) sent,
        (heard fetch sent).symm.trans (h e log List.suffix_rfl ▸ got)⟩
  intro e earlier y last fetch sent ends
  have whole := (prefix_and_none _).1
    ⟨begun (fun e' _ before => h e' _ (before.trans ((List.suffix_cons ..).trans last))) y sent,
      (heard fetch sent).symm.trans (h e earlier last ▸ ends)⟩
  exact ⟨_, rfl, by simp [← whole, read_bitsOf]⟩

/-- The run with the clerk is the run with the oracle. -/
theorem wp_served_of_run [Enc γ] {P : Prog (Adjoin (Adjoin Empty)) Empty} {x : α} {T : ℕ} {good : γ → Prop}
    {fine : List I → Prop} (short : ∀ y, good y → bitSize y < m')
    (run : (AnswerLaw.law (W := 64 * 1) fun e q => .pure (reply F e.base.log q)).prob (m := m) P [(wordsOf x).length] T
      (wordsOf x) (fun r => r.side.log = [] ∧ (∃ y, good y ∧ Says r.out y) ∧
        ∃ l, fine l ∧ queriesMade r.side.base.log = l.map bitsOf) ≠ 0) : ∃ l y, fine l ∧ good y ∧
      ∀ g, (served s m' P x T).wp E 0 g ≤ l.foldl (fun v y => charge y v) (⨆ (r) (_ : Says r.1 y), g (some r)) := by
  obtain ⟨classical, r, z, occurs, silent, ⟨y, isGood, spelt⟩, l, isFine, listed⟩ := exists_occurs
    (ar := oracleAndCoin (64 * 1)) (A := fun (r : BitVec m) (z : Transcript (oracleAndCoin (64 * 1))) =>
      z.log = [] ∧ (∃ y, good y ∧ Says r y) ∧ ∃ l, fine l ∧ queriesMade z.base.log = l.map bitsOf) run
  obtain late | timely := lt_or_ge T (P.length + ([(wordsOf x).length].map Prog.wt).sum)
  · rw [stopped, ite_eq_left late, mute_abort] at occurs
    exact (occurs (PMF.pure_apply_of_ne _ _ nofun)).elim
  rw [stopped, ite_eq_right timely.not_gt] at occurs
  obtain ⟨-, p, D, path, rfl, same, -, paid⟩ := exists_replied answers (tray := ([], none)) (m' := m')
    (.root (classical_louder classical) _) occurs silent (by simp [Replied, Transcript.base, Transcript.log])
    fun _ => ⟨⟨by simp [Ended, Transcript.base, Transcript.log], rfl, rfl⟩, fun h => (h rfl).elim⟩
  refine ⟨l, y, isFine, isGood, fun g => ?_⟩
  have read : Says (D.1.result m') y := by
    refine List.prefix_iff_getElem.2 ⟨by simpa using short y isGood, fun i within => ?_⟩
    have inside : i < m := by simpa using within.trans_le spelt.length_le
    rw [spelt.getElem within, List.getElem_ofFn, List.getElem_ofFn]
    exact (getLsbD_readBits _ _ _ _ inside).trans (getLsbD_readBits _ _ _ _ (within.trans_le (short y isGood))).symm
  rw [served, forTotal_eq, ite_eq_right timely.not_gt]
  refine (paid (fun o => g (o.bind Prod.fst)) (fun r => ⨆ j, g (some (r, j)))
    fun r j _ => le_iSup (fun j => g (some (r, j))) j).trans ((bill_mono _ (iSup_le fun j =>
      le_iSup₂ (f := fun (r : BitVec m' × ℕ) (_ : Says r.1 y) => g (some r)) (D.1.result m', j) read)).trans_eq ?_)
  rw [← same, bill, listed, List.foldl_map]
  simp only [read_bitsOf, Option.elim]

omit answers

/-! ## The queries of a run are those of the text -/

section
variable {β : Type} {κ κ' : AnswerLaw (64 * 1)} {t : Comp (oracleAndCoin (64 * 1)).qsig β}
  {x z : Transcript (oracleAndCoin (64 * 1))} {o}

private theorem suffix_of_lawOf (h : lawOf κ.law t x (o, z) ≠ 0) : x <:+ z := by
  induction t generalizing x with
  | done => cases (PMF.mem_support_pure_iff ..).1 h; rfl
  | ask e q k ih =>
    cases e
    case call =>
      obtain ⟨a, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      exact (List.suffix_cons ..).trans (ih a h)
    all_goals cases (PMF.mem_support_pure_iff ..).1 h; rfl

/-- Oracles that agree on the calls of a run give it the same probability. -/
private theorem lawOf_le (agree : ∀ y q a, ⟨some none, q, a⟩ :: y <:+ z → κ y q = κ' y q) :
    lawOf κ.law t x (o, z) ≤ lawOf κ'.law t x (o, z) := by
  induction t generalizing x with
  | done => rfl
  | ask e q k ih =>
    cases e
    case call n =>
      refine ENNReal.tsum_le_tsum fun a => ?_
      by_cases never : lawOf κ.law (k a) (⟨n, q, a⟩ :: x) (o, z) = 0
      · exact (mul_eq_zero_of_right _ never).trans_le zero_le
      obtain _ | _ | ⟨⟨⟩⟩ := n
      · exact mul_le_mul_right (ih a) _
      · exact mul_le_mul' (congrArg (fun μ : PMF _ => μ a) (agree x q a (suffix_of_lawOf never))).le (ih a)
    all_goals rfl

end

omit [Enc.Injective I] [∀ x, Enc (O x)] [Enc I] in
/-- A bit is fetched in a message whose answer has been begun. -/
private theorem mem_queriesMade {log earlier : Log} {e} (last : e :: earlier <:+ log) (fetch : bit e.1 = none) :
    (pending earlier).1 ∈ queriesMade log := by
  have begun (l : Log) (more : (pending l).2 ≠ []) : (pending l).1 ∈ queriesMade l := by
    induction l with
    | nil => exact (more rfl).elim
    | cons e l ih =>
      rw [pending] at more ⊢
      obtain q | ⟨_, q⟩ := Option.eq_none_or_eq_some (bit e.1) <;>
        obtain a | ⟨_, a⟩ := Option.eq_none_or_eq_some (bit e.2) <;> simp only [q, a, Option.elim] at more ⊢
      any_goals exact (more rfl).elim
      by_cases first : (pending l).2 = [] <;> simp [queriesMade, q, first, ih]
  obtain ⟨later, rfl⟩ := last
  induction later with
  | nil => by_cases first : (pending earlier).2 = [] <;> simp [queriesMade, fetch, first, begun]
  | cons _ _ ih => exact List.mem_append_right _ ih

/-- The run asks what the text asks; an oracle `next` that answers these queries as `F` does gives the same run. -/
theorem _root_.QL.Common.AsksInBits.asked [Enc γ] {P : Prog (Adjoin (Adjoin Empty)) Empty} {x : α}
    {t : Alg (askSig I O) γ} {T : ℝ} {good : γ → Prop} (h : AsksInBits F P x t T good) {fine : List I → Prop}
    (queries : ∀ l o, t.Shown (asking F) l (some o) → fine l.reverse) {next : Log → BitVec 64 → BitVec 64}
    (same : ∀ log q l, fine l → (bit q = none → (pending log).1 ∈ l.map bitsOf) → next log q = reply F log q) :
    ∃ m, ∀ N : ℕ, T ≤ N → (AnswerLaw.law (W := 64 * 1) fun e q => .pure (next e.base.log q)).prob (m := m) P
      [(wordsOf x).length] N (wordsOf x) (fun r => r.side.log = [] ∧ (∃ y, good y ∧ Says r.out y) ∧
        ∃ l, fine l ∧ queriesMade r.side.base.log = l.map bitsOf) = 1 := by
  refine h.halts.imp fun m halts N late => le_antisymm (Tape.mean_le fun _ => by split <;> simp) ?_
  have classical := OracleLaw.classical_of_mean_ne_zero ((halts N late).trans_ne one_ne_zero)
  refine (halts N late).ge.trans ((prob_eq (ar := oracleAndCoin (64 * 1)) classical fun r z =>
    z.log = [] ∧ ∃ y, good y ∧ Says r y).trans_le (le_trans (ENNReal.tsum_le_tsum fun ⟨o, z⟩ => ?_)
      (prob_eq (ar := oracleAndCoin (64 * 1)) classical fun r (z : Transcript (oracleAndCoin (64 * 1))) => z.log = [] ∧
        (∃ y, good y ∧ Says r y) ∧ ∃ l, fine l ∧ Letter.queriesMade z.base.log = l.map bitsOf).ge))
  obtain _ | r := o
  · simp
  by_cases event : z.log = [] ∧ ∃ y, good y ∧ Says r y
  swap
  · simp [event]
  by_cases occurs : lawOf (AnswerLaw.law (W := 64 * 1) fun e q => .pure (reply F e.base.log q))
    (mute (stopped _ P [(wordsOf x).length] (wordsOf x) N m)) [] (some r, z) = 0
  · simp [occurs]
  obtain ⟨l, isFine, listed⟩ : ∃ l, fine l ∧ Letter.queriesMade z.base.log = l.map bitsOf := by
    obtain early | timely := lt_or_ge N (P.length + ([(wordsOf x).length].map Prog.wt).sum)
    · rw [stopped, ite_eq_left early, mute_abort] at occurs
      exact (occurs (PMF.pure_apply_of_ne _ _ nofun)).elim
    rw [stopped, ite_eq_right timely.not_gt] at occurs
    let _ : Coins noInterface := ⟨fun _ => .pure fun _ => false⟩
    obtain ⟨-, p, D, path, -, log, replied, -⟩ :=
      exists_replied (S := noInterface) (E := nofun) (charge := fun _ => .id)
      (s := fun y _ => .pure (some (F y, 0))) (fun _ _ _ => le_rfl) (tray := ([], none)) (m' := 0)
      (.root (classical_louder classical) _) occurs event.1 (by simp [Replied, Transcript.base, Transcript.log])
      fun _ => ⟨⟨by simp [Ended, Transcript.base, Transcript.log], rfl, rfl⟩, fun h => (h rfl).elim⟩
    rw [show Transcript.log (Transcript.base []) = [] from rfl, List.append_nil] at log replied
    obtain ⟨seen, _, events, ⟨o, ⟨⟩, run⟩ | ⟨-, strays⟩, -⟩ :=
      (h.executes 0).of_path classical (ITree.path_map.2 ⟨D, path, rfl⟩) fun _ _ => trivial
    swap
    · exact (strays (events ▸ replied)).elim
    obtain ⟨-, l, shown, total⟩ :=
      ((leads_queries (c := [])).whole ⟨rfl, rfl⟩ (events ▸ replied.ended.kept) run).2 o rfl
    exact ⟨_, queries l o shown, by simpa [events, log] using total⟩
  have holds := And.intro event.1 (And.intro event.2 (⟨l, isFine, listed⟩ : ∃ l, fine l ∧ _ = l.map bitsOf))
  simp only [Option.elim, ite_eq_left event, ite_eq_left holds]
  refine mul_le_mul_left (lawOf_le fun y q a ⟨later, made⟩ => congrArg PMF.pure (same _ q l isFine fun fetch =>
    listed ▸ mem_queriesMade (e := (q, a)) ⟨(Transcript.base later).log, ?_⟩ fetch).symm) _
  simp [← made, Transcript.base, Transcript.log]

end QL.Common.Letter

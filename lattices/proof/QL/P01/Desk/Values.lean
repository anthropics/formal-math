/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Desk.Basic
public import QL.Close.Letters.Clerk.Asked
public import QL.Close.Letters.After
import QL.Close.Letters.Clerk.Mean

/-! # Programs on letters: the values of their runs in the worst case and under an oracle -/

public section

open scoped ENNReal

namespace QL.Common.Letter

open Crypto Crypto.Comp Tape ITree
open Prog (Store)

variable {I α β γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc β] {L L' : OracleClass I O} {u : I → ℕ}
  {ok : I → Prop} {t : Comp ar.qsig γ} {x x₀ : Transcript ar} {c : ℝ≥0∞} {R : QOracle ar}

/-! ## The worst case -/

variable (L ok) in
/-- A call is worth the worst possible answer; an answer to a query that is not `ok` is not to be fetched. -/
@[expose] noncomputable def guard : FnT (callSig ar.qsig) (Transcript ar)
  | ⟨none, q⟩, f, x => ⨆ a, f a (⟨none, q, a⟩ :: x)
  | ⟨some none, q⟩, f, x => ⨅ _ : bit q = none → ∃ y, ok y ∧ (pending x.base.log).1 = bitsOf y,
      ⨆ (a) (_ : Ended L ((q, a) :: x.base.log)), f a (⟨some none, q, a⟩ :: x)

theorem good_guard : (guard L ok).Good ⊤ := .of_apply (by
  rintro ⟨_ | _ | ⟨⟨⟩⟩, q⟩ f g c le x
  · exact iSup_le fun a => (le a trivial _).trans (add_le_add_right (le_iSup (fun a => g a (_ :: x)) a) c)
  simp only [guard, ENNReal.add_iInf]
  exact le_iInf fun fine => (iInf_le _ fine).trans (iSup₂_le fun a h => (le a trivial _).trans
    (add_le_add_right (by exact le_iSup₂_of_le a h le_rfl) c)))

theorem Ended.of_append {l l' : Log} (h : Ended L (l ++ l')) : Ended L l' :=
  fun e earlier y last => h e earlier y (last.trans (List.suffix_append ..))

theorem Ended.of_suffix {y : Transcript ar} (h : Ended L y.base.log) (le : x <:+ y) : Ended L x.base.log := by
  obtain ⟨z, rfl⟩ := le
  exact Ended.of_append (log_append z ▸ h)

theorem AnswersFit.ended {log : Log} (h : AnswersFit L u log) :
    Ended L log := fun e earlier y last fetch sent ends => by
  have := h e earlier y last fetch sent
  rwa [ends] at this

/-- After a history in which all messages have ended, the later ones are possible by themselves. -/
theorem Ended.later (h : Ended L (x ++ x₀).base.log) (clear : pending x₀.base.log = ([], [])) : Ended L x.base.log :=
  fun e earlier y ⟨l, last⟩ fetch sent ends => by
    simpa only [desk_append clear] using h e (earlier ++ x₀.base.log) y
      ⟨l, by rw [log_append, ← last, List.append_assoc]; rfl⟩ fetch (by rwa [desk_append clear]) ends

/-- A branch with possible answers counts. -/
theorem le_val_guard {𝒪 : Crypto.Oracle ar} {B b f} (mem : b ∈ branches 𝒪 R t B x)
    (spelled : QueriesSpelled ok x.base.log) (ended : Ended L b.2.2.base.log)
    (finite : val (byCalls (guard L ok)) t f x ≠ ⊤) :
    QueriesSpelled ok b.2.2.base.log ∧ f b.1 b.2.2 ≤ val (byCalls (guard L ok)) t f x := by
  induction t generalizing B x with
  | done => cases List.mem_singleton.1 mem; exact ⟨spelled, le_rfl⟩
  | ask e q k ih =>
    cases e
    case call o =>
      have step {a} (mem : b ∈ branches 𝒪 R (k a) B (⟨o, q, a⟩ :: x))
          (spelled : QueriesSpelled ok (Transcript.base (⟨o, q, a⟩ :: x)).log)
            (le : _ ≤ val _ (.ask (.call o) q k) f x) :=
        (ih a mem spelled (ne_top_of_le_ne_top finite le)).imp_right (le.trans' ·)
      obtain _ | _ | ⟨⟨⟩⟩ := o
      · exact step mem spelled (le_iSup (fun a => val _ (k a) f (_ :: x)) _)
      have fine : bit q = none → ∃ y, ok y ∧ (pending x.base.log).1 = bitsOf y :=
        by_contra fun no => finite (iInf_neg no)
      exact step mem (spelled.cons fine) ((iInf_pos fine).ge.trans'
        (le_iSup₂_of_le _ (Ended.of_suffix (x := _ :: x) ended (suffix_of_mem_branches mem)) le_rfl))
    all_goals exact (finite rfl).elim

/-- The oracle that never ends a message. -/
private noncomputable def talkative : Crypto.Oracle ar
  | none, _, _ => 0
  | some none, _, _ => wordOf (some true)

private theorem Ended.talk {log : Log} (h : Ended L log) (q) : Ended L ((q, wordOf (some true)) :: log) :=
  h.cons fun _ ends => by simp [bit_wordOf] at ends

private theorem exists_talk (ht : t.Classical) (total : t.Total) {B} (h : Ended L (x ++ x₀).base.log) :
    ∃ b ∈ branches talkative R t B x, Ended L (b.2.2 ++ x₀).base.log := by
  induction t, ht, total using Classical.total_induction generalizing x with
  | done => exact ⟨_, List.mem_singleton.2 rfl, h⟩
  | call o q _ _ _ ih =>
    obtain _ | _ | ⟨⟨⟩⟩ := o
    exacts [ih _ h, ih _ (h.talk q)]

/-- What holds of the branches with possible answers bounds the value. -/
private theorem val_guard_le (ht : t.Classical) (total : t.Total) {B f} (clear : pending x₀.base.log = ([], []))
    (ended : Ended L (x ++ x₀).base.log) (h : ∀ 𝒪 : Crypto.Oracle ar, ∀ b ∈ branches 𝒪 R t B x,
      Ended L (b.2.2 ++ x₀).base.log → QueriesSpelled ok b.2.2.base.log ∧ f b.1 (b.2.2 ++ x₀) ≤ c) :
    val (byCalls (guard L ok)) t f (x ++ x₀) ≤ c := by
  induction t, ht, total using Classical.total_induction generalizing x with
  | done a => exact (h talkative _ (List.mem_singleton.2 rfl) ended).2
  | call o q k ht total ih =>
    have later {a} (ended : Ended L (Transcript.base (⟨o, q, a⟩ :: x ++ x₀)).log) := ih a ended fun _ b mem =>
      have ⟨_, _, found⟩ := branch_call (ht a) mem
      h _ b found
    obtain _ | _ | ⟨⟨⟩⟩ := o
    · exact iSup_le fun _ => later ended
    refine (iInf_le _ fun fetch => ?_).trans (iSup₂_le fun _ => later)
    obtain ⟨b, mem, fine⟩ := exists_talk (x := ⟨some none, q, wordOf (some true)⟩ :: x) (ht _) (total.next _) (B := B)
      (R := R) (ended.talk q)
    obtain ⟨⟨z, whole⟩, _, found⟩ := branch_call (o := some none) (k := k) (ht _) mem
    rw [log_append, desk_append clear]
    exact (h _ b found fine).1 (q, _) _ ⟨(Transcript.base z).log, by rw [← whole, log_append]; rfl⟩ fetch

variable {P : Prog (Adjoin (Adjoin Empty)) Empty} {y : α} {good : β → Prop} {N : ℝ≥0∞} {m : ℕ}

variable (L P y good x₀) in
/-- A run has returned `r` after the history `x₀`, with possible answers, between two messages. -/
@[expose] def Returned (r : BitVec m) (x : Transcript ar) : Prop :=
  ∃ z, x = z ++ x₀ ∧ HaltsAfter P [(wordsOf y).length] (wordsOf y) z r ∧ Ended L x.base.log ∧
    pending x.base.log = ([], []) ∧ ∃ a, good a ∧ (bitSize a < m → Says r a)

private theorem val_cut_le (h : SolvesByLetters P y L L' u ok good N) (clear : pending x₀.base.log = ([], []))
    (ended : Ended L x₀.base.log) {X : Store → Transcript ar → ℝ≥0∞}
    (le : ∀ (D : Store) x, Returned L x₀ P y good (D.result m) x → X D x ≤ c) (n) :
    val (byCalls (guard L ok)) (cutRun ar P [(wordsOf y).length] 0 n (wordsOf y)) (fun l x => l.1.elim 0 (X · x)) x₀ ≤
      c := by
  refine val_guard_le (x := []) (B := ⟨0, .basis 0⟩) (R := nofun) (classical_cutRun h.classical) (all_ptree ..).total
      clear ended ?_
  rintro 𝒪 ⟨⟨l, κ⟩, K, x⟩ mem ended
  have kept := (ended.later clear).kept
  obtain ⟨r, run, -, -, -, -, -, rfl⟩ := forall₂_mem_right (reports_runsWith (m := m) 𝒪 nofun) mem
  refine ⟨(h.sure.choose_spec 𝒪 _ m r run ⟨_, kept⟩).1, ?_⟩
  obtain _ | D := l
  · exact zero_le
  obtain ⟨r', run, tells⟩ := forall₂_mem_right (reports_runsWith (m := m) 𝒪 nofun) (mem_branches_ptree
    (j := P.length + ([(wordsOf y).length].map Prog.wt).sum + κ.steps + price r.side) mem rfl)
  have halted := tells.halted.2 ⟨rfl, tells.cost.trans_le le_add_self⟩
  obtain ⟨rest, a, isGood, -, out⟩ := (h.sure.choose_spec 𝒪 _ m r' run ⟨_, tells.side ▸ kept⟩).2 halted
  exact le D _ ⟨r.side, rfl, ⟨𝒪, _, r', run, halted, tells.side, tells.out halted D rfl⟩, ended,
    by rw [log_append, desk_append clear, ← show r'.side = r.side from tells.side, rest], a, isGood,
    tells.out halted D rfl ▸ out⟩

/-- The worst case, after a history. -/
theorem _root_.QL.Common.SolvesByLetters.bounded_guard (h : SolvesByLetters P y L L' u ok good N)
    (clear : pending x₀.base.log = ([], [])) (ended : Ended L x₀.base.log) : Tape.Bounded P [(wordsOf y).length]
        (wordsOf y)
      (Returned (m := m) L x₀ P y good) ar.qsig (guard L ok) 0 x₀ 0 := fun n X c le => by
  refine le_trans (le_of_eq (congrArg (val _ _ · _) (funext₂ fun _ _ => ?_)))
    ((val_cut_le h clear ended le n).trans le_add_self)
  simp [payOn]

/-- The converse. -/
theorem sure_of_bounded {ps input} {end' : BitVec m → Transcript ar → Prop}
    (h : Tape.Bounded P ps input end' ar.qsig (guard L ok) 0 [] 0) {𝒪 T r} (run : r ∈ runsWith (ar := ar) P ps T
        input 𝒪 m)
    (ended : Ended L r.side.base.log) : QueriesSpelled ok r.side.base.log ∧ (r.halted → end' r.out r.side) := by
  classical
  obtain ⟨b, mem, tells⟩ := forall₂_mem_left (reports_runsWith _ nofun) run
  have side := tells.side
  have zero := h T (fun D x => if end' (D.result m) x then 0 else ⊤) 0 fun _ _ h => (ite_eq_left h).le
  obtain ⟨spelled, le⟩ := le_val_guard mem (by simp [QueriesSpelled, Transcript.base, Transcript.log]) (side ▸ ended)
    (zero.trans_lt (by simp)).ne
  refine ⟨side ▸ spelled, fun halted => ?_⟩
  obtain ⟨D, last⟩ := Option.isSome_iff_exists.1 (tells.halted.1 halted).1
  by_contra bad
  simpa [payOn, last, ← tells.out halted D last, ← side, bad] using le.trans zero

/-! ## Under an oracle -/

variable {K : AnswerLaw (64 * 1)} {τ : ℝ≥0∞}

variable (K) in
/-- A call is worth its price and the mean over the answers. -/
@[expose] noncomputable def meanFn : FnT (callSig ar.qsig) (Transcript ar) :=
  fun q f x => 1 + ∑' a, K.law x q.1 q.2 a * f a (⟨q.1, q.2, a⟩ :: x)

theorem good_meanFn : (meanFn K).Good ⊤ :=
  .of_apply fun _ _ _ _ le _ =>
    (add_le_add_right (PMF.tsum_mul_le_add fun a _ => le a trivial _) 1).trans_eq (add_left_comm ..)

theorem defers_meanFn : Defers τ (meanFn K) := fun _ _ _ _ => by
  simp only [meanFn, PMF.tsum_mul_add, PMF.tsum_mul_const]
  exact (add_left_comm ..).le

theorem val_meanFn (ht : t.Classical) (total : t.Total) (f) :
    price x + val (byCalls (meanFn K)) t f x = val (logged K.law) t (fun a y => price y + f a y) x := by
  induction t, ht, total using Classical.total_induction generalizing x with
  | done => rfl
  | call o q k _ _ ih =>
    have one (a) : (price (⟨o, q, a⟩ :: x : Transcript ar) : ℝ≥0∞) = price x + 1 := by
      rcases o with _ | _ | ⟨⟨⟩⟩ <;> exact_mod_cast add_comm 1 _
    refine Eq.trans ?_ (tsum_congr fun a => congrArg _ (ih a (x := ⟨o, q, a⟩ :: x)))
    simp only [one, PMF.tsum_mul_add, PMF.tsum_mul_const, add_assoc]
    rfl

private theorem val_logged_append (f) : val (logged K.law) t f (x ++ x₀) =
    val (logged (AnswerLaw.law fun x => K (x ++ x₀))) t (fun a x => f a (x ++ x₀)) x := by
  induction t generalizing x with
  | done => rfl
  | ask e q k ih =>
    cases e
    case call o =>
      obtain _ | _ | ⟨⟨⟩⟩ := o <;> exact tsum_congr fun a => congrArg _ (ih a (x := _ :: x))
    all_goals rfl

private theorem val_logged_le_guard (ended : ∀ x, K.law.chance x ≠ 0 → Ended L x.base.log)
    (possible : K.law.chance x ≠ 0) (f) : val (logged K.law) t f x ≤
      val (byCalls (guard L ok)) t (fun a x => ⨆ _ : K.law.chance x ≠ 0, f a x) x := by
  induction t generalizing x with
  | done => exact le_iSup (fun _ => f _ x) possible
  | ask e q k ih =>
    cases e
    case call o =>
      obtain _ | _ | ⟨⟨⟩⟩ := o
      · exact PMF.tsum_mul_le fun a occurs => (ih a (x := ⟨none, q, a⟩ :: x) (mul_ne_zero possible occurs)).trans
          (le_iSup (fun a => val _ (k a) _ (_ :: x)) a)
      · exact le_iInf fun _ => PMF.tsum_mul_le fun a occurs =>
          (ih a (x := ⟨some none, q, a⟩ :: x) (mul_ne_zero possible occurs)).trans (le_iSup₂_of_le a (ended (⟨some
              none, q, a⟩ :: x) (mul_ne_zero possible occurs)) le_rfl)
    all_goals exact le_top

/-- The mean, after a possible history. -/
theorem _root_.QL.Common.SolvesByLetters.bounded_mean (h : SolvesByLetters P y L L' u ok good N) (sub : ∀ q, L' q ⊆ L q)
    (speaks : AnswersByLetters K L') (kept : ∀ x, K.law.chance x ≠ 0 → AnswersFit L' u x.base.log)
    (possible : K.law.chance x₀ ≠ 0) (clear : pending x₀.base.log = ([], [])) :
    Tape.Bounded P [(wordsOf y).length] (wordsOf y)
      (fun r x => K.law.chance x ≠ 0 ∧ Returned (m := m) L x₀ P y good r x) ar.qsig (meanFn K) 1 x₀ N := by
  intro n X c le
  have ended x (possible : K.law.chance x ≠ 0) : Ended L x.base.log := ((kept x possible).mono sub).ended
  have vegas := h.steps.after speaks kept possible clear
  have paid : (fun l x => price x + payOn ⊤ 1 X l x) =
      fun (l : Option Store × Cost) x => (l.2.steps + price x : ℝ≥0∞) + l.1.elim 0 (X · x) := by
    ext
    simp only [payOn, le_top, iInf_pos, one_mul]
    ring
  refine (ENNReal.add_le_add_iff_left (ENNReal.natCast_ne_top (price x₀))).1 ?_
  rw [val_meanFn (classical_cutRun h.classical) (all_ptree ..).total, paid, averages_logged.val_add, ← add_assoc]
  refine add_le_add ?_ ((val_logged_le_guard (ok := ok) ended possible _).trans (le_trans (le_of_eq ?_) (val_cut_le
    (X := fun D x => ⨆ _ : K.law.chance x ≠ 0, X D x) h clear (ended _ possible)
    (fun D x back => iSup_le fun occurs => le D x ⟨occurs, back⟩) n)))
  · refine (val_logged_append (x := []) _).trans_le ((val_le (good_logged _) (fun _ _ _ x => ?_) _).trans
      (add_le_add_right (val_le_of_cost (g := fun k _ => k) (fun _ _ _ _ le _ => Nat.cast_le.2 le) h.classical
        vegas.terminates vegas.steps n) _))
    rw [show price (x ++ x₀) = price x + price x₀ by simp [price]]
    push_cast
    exact le_of_eq (by ring)
  · refine congrArg (val _ _ · _) (funext₂ ?_)
    rintro ⟨_ | _, _⟩ _ <;> simp

/-! ## A message is exchanged -/

open Machine.Desk

/-- The exchange of the letter `c`. -/
private noncomputable abbrev exchanged (c : Option Bool) (a : BitVec (64 * 1)) : Exchange ar.inLen ar.outLen :=
  ⟨some none, wordOf c, a⟩

private theorem sends_guard_le {F s p} (ended : Ended L x.base.log) (now : pending x.base.log = (p, []))
    (h : ∀ (as : List (BitVec (64 * 1))) (z : Transcript ar), as.length = s.length →
      z.reverse = (s.map some).zipWith exchanged as → Ended L (z ++ x).base.log →
        pending (z ++ x).base.log = (p ++ s, []) → F (z ++ x) ≤ c) : sends (guard L ok) 0 F s x ≤ c := by
  induction s generalizing x p with
  | nil => exact h [] [] rfl rfl ended (by simpa using now)
  | cons b s ih =>
    rw [sends, zero_add]
    refine (iInf_le _ (by simp [bit_wordOf])).trans (iSup₂_le fun a ended => ih (p := p ++ [b]) ended
      (by rw [desk_send (bit_wordOf _), now]) fun as z len sent ended now => ?_)
    simpa using h (a :: as) (z ++ [exchanged (some b) a]) (by simp [len]) (by simp [sent]) (by simpa using ended)
      (by simpa using now)

private theorem fetches_guard_le {after p} {q : I} (fine : ok q) (now : pending x.base.log = (bitsOf q, p))
    (h : ∀ l (as : List (BitVec (64 * 1))) (z : Transcript ar), as.map bit = l.map some ++ [none] →
      z.reverse = (List.replicate (l.length + 1) none).zipWith exchanged as → Ended L (z ++ x).base.log →
        pending (z ++ x).base.log = ([], []) → possible L (.inr q) (read (p ++ l)) → after (p ++ l) (z ++ x) ≤ c) :
    fetches (guard L ok) 0 after p x ≤ c := by
  refine iInf₂_le_of_le (fun p x => ⨅ _ : pending x.base.log = (bitsOf q, p) ∧ ∀ l (as : List (BitVec (64 * 1)))
    (z : Transcript ar), as.map bit = l.map some ++ [none] →
      z.reverse = (List.replicate (l.length + 1) none).zipWith exchanged as → Ended L (z ++ x).base.log →
        pending (z ++ x).base.log = ([], []) → possible L (.inr q) (read (p ++ l)) → after (p ++ l) (z ++ x) ≤ c, c)
    (fun p x => le_iInf fun ⟨now, h⟩ => ?_) (iInf_le _ ⟨now, h⟩)
  rw [zero_add]
  refine (iInf_le _ fun _ => ⟨q, fine, by rw [now]⟩).trans (iSup₂_le fun a ended => ?_)
  beta_reduce
  obtain ends | ⟨b, more⟩ := Option.eq_none_or_eq_some (bit a) <;> rw [‹bit a = _›]
  · simpa using h [] [a] [exchanged none a] (by simp [ends]) rfl ended
      (by simp [pending, bit_wordOf, ends])
      (by simpa [now] using ended _ _ q List.suffix_rfl (bit_wordOf none) (by rw [now]) ends)
  · refine iInf_le_of_le ⟨by simp [pending, bit_wordOf, more, now], fun l as z bits fetched ended rest answer => ?_⟩
      le_rfl
    simpa using h (b :: l) (a :: as) (z ++ [exchanged none a]) (by simp [bits, more])
      (by simp [fetched, List.replicate_succ]) (by simpa using ended) (by simpa using rest) (by simpa using answer)

/-- The worst case. -/
theorem exchange_guard_le {after} {q : I} (fine : ok q) (ended : Ended L x.base.log) (clear : pending x.base.log = ([],
    []))
    (h : ∀ l z, Spoken (bitsOf q) l z → Ended L (z ++ x).base.log → pending (z ++ x).base.log = ([], []) →
      possible L (.inr q) (read l) → after l (z ++ x) ≤ c) :
    sends (guard L ok) 0 (fetches (guard L ok) 0 after []) (bitsOf q) x ≤ c :=
  sends_guard_le ended clear fun as z len sent _ now => fetches_guard_le fine now
    fun l as' z' bits fetched ended rest answer => by
      rw [← List.append_assoc] at ended rest ⊢
      refine h l _ ⟨as ++ as', by rw [List.drop_left' len, bits], ?_⟩ ended rest answer
      rw [List.reverse_append, sent, fetched, List.zipWith_append (by simp [len])]

variable {k : ℝ≥0∞} (kept : ∀ x, K.law.chance x ≠ 0 → AnswersFit L' u x.base.log)

private theorem sends_mean_le {F s p} (possible : K.law.chance x ≠ 0) (now : pending x.base.log = (p, []))
    (h : ∀ x, K.law.chance x ≠ 0 → pending x.base.log = (p ++ s, []) → F x ≤ c) :
    sends (meanFn K) k F s x ≤ (k + 1) * s.length + c := by
  induction s generalizing x p with
  | nil => exact le_add_left (h x possible (by simpa using now))
  | cons b s ih =>
    rw [sends, List.length_cons, Nat.cast_succ, mul_add_one, add_comm _ (k + 1), add_assoc, add_assoc]
    refine add_le_add_right (add_le_add_right (PMF.tsum_mul_le fun a occurs => le_trans
      (ih (x := exchanged (some b) a :: x) (p := p ++ [b])
      (mul_ne_zero possible occurs) (by rw [desk_send (bit_wordOf _), now]) (by simpa using h)) le_rfl) 1) _

include kept

/-- A message of bounded length ends. -/
private theorem one_le_tsum_spells {p} {q : I} (possible : K.law.chance x ≠ 0)
    (now : pending x.base.log = (bitsOf q, p)) (short : p.length ≤ u q) : 1 ≤ ∑' l, answerProbability K x l * 1 := by
  induction left : u q - p.length using Nat.strong_induction_on generalizing x p with | _ k ih =>
  rw [tsum_spells]
  refine (PMF.tsum_mul_const (K x (fetch _)) 1).ge.trans (PMF.tsum_mul_mono fun a occurs => ?_)
  have next : K.law.chance (exchanged none a :: x) ≠ 0 := mul_ne_zero possible occurs
  have within := kept _ next (_, a) x.base.log q List.suffix_rfl (bit_wordOf none) (by rw [now])
  obtain ends | ⟨b, more⟩ := Option.eq_none_or_eq_some (bit a) <;> rw [‹bit a = _›] at within ⊢
  · exact le_rfl
  · replace within : p.length < u q := by simpa [now] using within
    have later : pending (Transcript.base (exchanged none a :: x)).log = (bitsOf q, p ++ [b]) := by
      simp [pending, bit_wordOf, more, now]
    exact ih _ (by simp; omega) next later (by simpa using within) rfl

private theorem fetches_mean_le {after p} {q : I} {H : List Bool → ℝ≥0∞} (possible : K.law.chance x ≠ 0)
    (now : pending x.base.log = (bitsOf q, p))
    (h : ∀ l x, K.law.chance x ≠ 0 → pending x.base.log = ([], []) → after l x ≤ H l) :
    fetches (meanFn K) k after p x ≤
      ∑' l, answerProbability K x l * ((k + 1) * (l.length + 1 : ℕ) + H (p ++ l)) := by
  refine iInf₂_le_of_le (fun p x => ⨅ _ : K.law.chance x ≠ 0 ∧ pending x.base.log = (bitsOf q, p),
    ∑' l, answerProbability K x l * ((k + 1) * (l.length + 1 : ℕ) + H (p ++ l)))
    (fun p x => le_iInf fun ⟨possible, now⟩ => ?_) (iInf_le _ ⟨possible, now⟩)
  rw [tsum_spells]
  refine (add_assoc ..).symm.trans_le <| (add_le_add_left (PMF.tsum_mul_const (K x (fetch _)) (k + 1)).ge _).trans
    ((PMF.tsum_mul_add ..).ge.trans (PMF.tsum_mul_mono fun a occurs => ?_))
  have next : K.law.chance (exchanged none a :: x) ≠ 0 := mul_ne_zero possible occurs
  have within := kept _ next (_, a) x.base.log q List.suffix_rfl (bit_wordOf none) (by rw [now])
  beta_reduce
  obtain ends | ⟨b, more⟩ := Option.eq_none_or_eq_some (bit a) <;> rw [‹bit a = _›] at within ⊢
  · simpa using add_le_add_right (h p _ next (by simp [pending, bit_wordOf, ends])) (k + 1)
  · replace within : p.length < u q := by simpa [now] using within
    have later : pending (Transcript.base (exchanged none a :: x)).log = (bitsOf q, p ++ [b]) := by
      simp [pending, bit_wordOf, more, now]
    refine (add_le_add (le_mul_of_one_le_right' (one_le_tsum_spells kept next later (by simpa using within)))
      (iInf_le _ ⟨next, later⟩)).trans (le_of_eq ?_)
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine tsum_congr fun l => ?_
    simp only [List.length_cons, List.append_assoc, List.singleton_append]
    push_cast
    ring

private theorem length_le_of_spells {p l} {q : I} (possible : K.law.chance x ≠ 0)
    (now : pending x.base.log = (bitsOf q, p)) (short : p.length ≤ u q) (occurs : answerProbability K x l ≠ 0) :
    (p ++ l).length ≤ u q := by
  induction l generalizing x p with
  | nil => simpa using short
  | cons b l ih =>
    obtain ⟨a, some⟩ := not_forall.1 (mt ENNReal.tsum_eq_zero.2 occurs)
    have more : bit a = .some b := by_contra fun no => by simp [no] at some
    have next : K.law.chance (exchanged none a :: x) ≠ 0 := mul_ne_zero possible (left_ne_zero_of_mul some)
    have within := kept _ next (_, a) x.base.log q List.suffix_rfl (bit_wordOf none) (by rw [now])
    simpa using ih (p := p ++ [b]) next (by simp [pending, bit_wordOf, more, now])
      (by simpa [more, now] using within) (by simpa [more] using right_ne_zero_of_mul some)

/-- An oracle that speaks has a law with short answers for each query. -/
theorem AnswersByLetters.exists_short (speaks : AnswersByLetters K L') (q : I) :
    ∃ μ ∈ L' q, ∀ a, some a ∈ μ.support → bitSize a ≤ u q := by
  have sent (s : List Bool) : ∃ x, K.law.chance x ≠ 0 ∧ pending x.base.log = (s, []) := by
    induction s using List.reverseRecOn with
    | nil => exact ⟨[], one_ne_zero, rfl⟩
    | append_singleton s b ih =>
      obtain ⟨x, possible, now⟩ := ih
      obtain ⟨a, occurs⟩ := (K x (wordOf (some b))).support_nonempty
      exact ⟨exchanged (some b) a :: x, mul_ne_zero possible occurs, by rw [desk_send (bit_wordOf _), now]⟩
  obtain ⟨x, possible, now⟩ := sent (bitsOf q)
  obtain ⟨-, μ, law, spelt⟩ := speaks.2 x q now
  exact ⟨μ, law, fun a occurs => length_le_of_spells kept possible now (Nat.zero_le _) (spelt a ▸ occurs)⟩

/-- The mean. -/
theorem exchange_mean_le [∀ q, Enc.Injective (O q)] (speaks : AnswersByLetters K L') {after} {q : I}
    {H : List Bool → ℝ≥0∞} (possible : K.law.chance x ≠ 0) (clear : pending x.base.log = ([], []))
    (h : ∀ l x, K.law.chance x ≠ 0 → pending x.base.log = ([], []) → after l x ≤ H l)
    (mean : ∀ μ ∈ L' q, μ none = 0 ∧ ∑' l, μ.map message l * ((k + 1) * (l.length + 1 : ℕ) + H l) ≤ c) :
    sends (meanFn K) k (fetches (meanFn K) k after []) (bitsOf q) x ≤ (k + 1) * bitSize q + c := by
  refine sends_mean_le possible clear fun x possible now => (fetches_mean_le kept possible now h).trans ?_
  obtain ⟨-, μ, law, spelt⟩ := speaks.2 x q now
  refine le_trans (ENNReal.tsum_le_tsum fun l => mul_le_mul_right ?_ _) ((tsum_spells_read_le spelt
    (·.elim ⊤ fun a => (k + 1) * ((bitsOf a).length + 1 : ℕ) + H (bitsOf a))).trans
        (le_trans (le_of_eq ?_) (mean μ law).2))
  · obtain none | ⟨a, some⟩ := Option.eq_none_or_eq_some (read l : Option (O q)) <;> rw [‹read l = _›]
    exacts [le_top, (congrArg (fun l => (k + 1) * (l.length + 1 : ℕ) + H l) (bitsOf_of_read some)).ge]
  · rw [PMF.tsum_map_mul, tsum_option, tsum_option, (mean μ law).1, zero_mul, zero_mul]
    rfl

end QL.Common.Letter

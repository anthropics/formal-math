/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Guest.Desk
public import QL.Close.Letters.Exist
public import QL.Machine.Recorded.Stopped
import QL.Machine.Recorded.TraceSide
import Crypto.Machine.Paths
import QL.Machine.Recorded.Alike
import QL.Data.Basic.Prefix

/-! # What a program on letters has sent when it fetches, and what it returns -/

public section

namespace QL.Common.Letter

open Alg Crypto Machine

variable {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] {L : OracleClass I O} {u : I → ℕ}
  {ok : I → Prop}

/-- The words for the oracle and its answers, the latest first. -/
abbrev Log : Type := List (BitVec (64 * 1) × BitVec (64 * 1))

variable (P : Prog (Adjoin (Adjoin Empty)) Empty) (x : α) (L ok) in
/-- `QueriesSpelled` holds in the runs of `P` on `x`, as long as the answers are possible for `L`. -/
@[expose] def AsksOnly : Prop :=
  ∀ 𝒪 T, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * 1)) P [(wordsOf x).length] T (wordsOf x) 𝒪 0,
    (∃ u, AnswersFit L (fun _ => u) r.side.base.log) →
      ∀ e earlier, e :: earlier <:+ r.side.base.log → bit e.1 = none → ∃ y, ok y ∧ (pending earlier).1 = bitsOf y

variable (L) in
/-- The answers that are possible for `L`. -/
@[expose] def possible : AllowedAnswers (Ask I O) := AllowedAnswers.add ⊤ fun y o => ∃ μ ∈ L y, o ∈ μ.support

/-- The exchanges with the oracle among events. -/
@[expose] noncomputable def logOf (es : List (Event (oracleAndCoin (64 * 1)))) : Log :=
  (Transcript.base (exchanges es).reverse).log

theorem logOf_append (es es') : logOf (es ++ es') = logOf es' ++ logOf es := by
  simp [logOf, exchanges, Transcript.base, Transcript.log]

private theorem AnswersFit.of_append {l l' : Log} (h : AnswersFit L u (l ++ l')) : AnswersFit L u l' :=
  fun e earlier x last => h e earlier x (last.trans (List.suffix_append ..))

/-- A property of each exchange and those before it, for one more exchange. -/
theorem forall_suffix_cons {Φ : _ → Log → Prop} {log : Log} {e} (h : ∀ e earlier, e :: earlier <:+ log → Φ e earlier)
    (now : Φ e log) : ∀ e' earlier, e' :: earlier <:+ e :: log → Φ e' earlier := fun e' earlier last => by
  obtain same | before := List.suffix_cons_iff.1 last
  · obtain ⟨rfl, rfl⟩ := List.cons.inj same
    exact now
  · exact h e' earlier before

theorem QueriesSpelled.cons {log : Log} {e} (h : QueriesSpelled ok log)
    (now : bit e.1 = none → ∃ y, ok y ∧ (pending log).1 = bitsOf y) : QueriesSpelled ok (e :: log) :=
  forall_suffix_cons h now

/-! ## Executions of a text whose queries are exchanged bit by bit -/

variable (L u ok) in
/-- From a log with `pre`, an execution in `B` with possible answers keeps `QueriesSpelled` and ends with `post`. -/
@[expose] def Leads {β : Type} (B : Behavior (Sight (oracleAndCoin (64 * 1))) β) (pre : Log → Prop)
    (post : β → Log → Prop) :
    Prop := ∀ log l o, QueriesSpelled ok log → pre log → AnswersFit L u (logOf (l.map (·.1)) ++ log) → B l o →
  QueriesSpelled ok (logOf (l.map (·.1)) ++ log) ∧ ∀ a ∈ o, post a (logOf (l.map (·.1)) ++ log)

section Rules

variable {S : Interface} {D : Display S (Sight (oracleAndCoin (64 * 1)))} {β β' σ : Type} {pre : Log → Prop}
  {mid : β → Log → Prop} {post : β' → Log → Prop}

/-- Nothing is exchanged with the oracle. -/
theorem Leads.quiet {B : Behavior _ β} (silent : ∀ l o, B l o → logOf (l.map (·.1)) = [])
    (le : ∀ l a log, B l (some a) → pre log → mid a log) : Leads L u ok B pre mid := fun log l o spelled now _ run => by
  rw [silent l o run, List.nil_append]
  exact ⟨spelled, fun a e => le l a log (e ▸ run) now⟩

theorem Leads.pure {a : β} (le : ∀ log, pre log → mid a log) :
    Leads L u ok ((Alg.pure a : Alg S β).Shown D) pre mid :=
  .quiet (fun _ _ run => run.1 ▸ rfl) fun _ _ log run now => run.2 _ rfl ▸ le log now

private theorem Leads.seq {B : Behavior _ β} {B' : Behavior _ β'} {a log l l' o} (h : Leads L u ok B pre mid)
    (h' : ∀ log, mid a log → Leads L u ok B' (· = log) post) (spelled : QueriesSpelled ok log) (now : pre log)
    (kept : AnswersFit L u (logOf ((l ++ l').map (·.1)) ++ log)) (run : B l (some a)) (run' : B' l' o) :
    QueriesSpelled ok (logOf ((l ++ l').map (·.1)) ++ log) ∧ ∀ b ∈ o, post b (logOf ((l ++ l').map (·.1)) ++ log) := by
  rw [List.map_append, logOf_append, List.append_assoc] at kept ⊢
  obtain ⟨spelled, reached⟩ := h log l _ spelled now kept.of_append run
  exact h' _ (reached a rfl) _ l' o spelled rfl kept run'

theorem Leads.at {B : Behavior _ β} (h : Leads L u ok B pre mid) (log) (now : pre log) :
    Leads L u ok B (· = log) mid := fun _ l o spelled same => h _ l o spelled (same ▸ now)

theorem Leads.each {B : Behavior _ β} (h : ∀ log, pre log → Leads L u ok B (· = log) mid) : Leads L u ok B pre mid :=
  fun log l o spelled now => h log now log l o spelled rfl

theorem Leads.start {B : Behavior _ β} {pre' : Log → Prop} (h : Leads L u ok B pre' mid)
    (le : ∀ log, pre log → pre' log) : Leads L u ok B pre mid := fun _ l o spelled now => h _ l o spelled (le _ now)

theorem Leads.imp {B : Behavior _ β} {mid' : β → Log → Prop} (h : Leads L u ok B pre mid')
    (le : ∀ a log, mid' a log → mid a log) : Leads L u ok B pre mid := fun log l o spelled now kept run =>
  (h log l o spelled now kept run).imp_right fun ends a e => le a _ (ends a e)

/-- From the empty log. -/
theorem Leads.whole {B : Behavior _ β} (h : Leads L u ok B pre mid) (start : pre []) {l o}
    (kept : AnswersFit L u (logOf (l.map (·.1)))) (run : B l o) :
    QueriesSpelled ok (logOf (l.map (·.1))) ∧ ∀ a ∈ o, mid a (logOf (l.map (·.1))) := by
  simpa only [List.append_nil] using h [] l o (by simp [QueriesSpelled]) start (by rwa [List.append_nil]) run

theorem Leads.bind {t : Alg S β} {k : β → Alg S β'} (h : Leads L u ok (t.Shown D) pre mid)
    (h' : ∀ a, Leads L u ok ((k a).Shown D) (mid a) post) : Leads L u ok ((t.bind k).Shown D) pre post := by
  rintro log l o spelled now kept (⟨run, rfl⟩ | ⟨_, a, _, run, run', rfl⟩)
  exacts [⟨(h log l _ spelled now kept run).1, nofun⟩, h.seq (h' a).at spelled now kept run run']

theorem Leads.loop {b : σ → Alg S (σ ⊕ β)} {inv : σ → Log → Prop}
    (h : ∀ s, Leads L u ok ((b s).Shown D) (inv s) (Sum.elim inv mid)) (s) :
    Leads L u ok ((Alg.loop b s).Shown D) (inv s) mid := by
  intro log l o spelled now kept run
  replace run : Behavior.Rounds (fun s => (b s).Shown D) s l o := run
  induction run generalizing log with
  | within one | ended one => exact ⟨(h _ log _ _ spelled now kept one).1, nofun⟩
  | last one => exact (h _ log _ _ spelled now kept one).imp_right fun ends _ e => Option.some.inj e ▸ ends _ rfl
  | more one _ ih =>
    rw [List.map_append, logOf_append, List.append_assoc] at kept ⊢
    obtain ⟨spelled, reached⟩ := h _ log _ _ spelled now kept.of_append one
    exact ih _ spelled (reached _ rfl) kept

end Rules

/-- How the letters are seen. -/
noncomputable abbrev lettersSeen : Display sig (Sight (oracleAndCoin (64 * 1))) := askDisplay (fun _ => 32) _

theorem logOf_idle {first l : List (Sight (oracleAndCoin (64 * 1)))} (idle : Idle first) :
    logOf ((first ++ l).map (·.1)) = logOf (l.map (·.1)) := by rw [logOf, exchanges_idle_append idle, logOf]

theorem logOf_toss {n l o} (run : lettersSeen.call (.inl n) l o) : logOf (l.map (·.1)) = [] := by
  obtain ⟨first, l, rfl, idle, xs, events, -⟩ := run
  rw [logOf_idle idle, events]
  simp [logOf, exchanges, Transcript.base, Transcript.log, List.filterMap_map]

theorem logOf_note {v l o} (run : lettersSeen.note v l o) : logOf (l.map (·.1)) = [] := by
  obtain ⟨first, l, rfl, idle, ⟨rfl, -⟩ | ⟨_, events, -⟩⟩ := run <;> rw [logOf_idle idle]
  · rfl
  · rw [events]
    simp [logOf, exchanges, Transcript.base, Transcript.log, List.filterMap_map]

/-- One letter: the word for `c` is sent, and the bit in the word that comes back is heard. -/
private theorem leads_letter (c : Option Bool) {pre : Log → Prop} {post : Option (Option Bool) → Log → Prop}
    (spelled : c = none → ∀ log, pre log → ∃ y, ok y ∧ (pending log).1 = bitsOf y)
    (next : ∀ log a o, pre log → AnswersFit L u ((wordOf c, a) :: log) → bit a = o.join →
      post o ((wordOf c, a) :: log)) :
    Leads L u ok ((query c : Alg sig _).Shown lettersSeen) pre post := by
  rintro log _ o before now kept ⟨first, l, rfl, idle, ⟨rfl, rfl⟩ | ⟨y, ⟨q, a, ⟨-, rfl⟩, ⟨-, heard⟩, events⟩, same⟩⟩ <;>
    rw [logOf_idle idle] at kept ⊢
  · exact ⟨before, nofun⟩
  rw [events] at kept ⊢
  exact ⟨before.cons fun fetch => spelled (bit_wordOf c ▸ fetch) log now,
    fun _ e => same _ e ▸ next log a y now kept (bit_of_heard heard)⟩

/-- No message is under way. -/
abbrev AtRest (log : Log) : Prop := pending log = ([], [])

/-- One exchange: `J` is kept while the query is sent and the answer is fetched, and it gives `post` at the end. -/
theorem leads_exchange {y : I} (fine : ok y) {J : Log → Prop} {post : Option (O y) → Log → Prop}
    (send : ∀ log b a, (pending log).2 = [] → J log → J ((wordOf (some b), a) :: log))
    (more : ∀ log a b, (pending log).1 = bitsOf y → bit a = some b → J log → J ((wordOf none, a) :: log))
    (last : ∀ log a, (pending log).1 = bitsOf y → bit a = none → possible L (.inr y) (read (pending log).2) → J log →
      post (read (pending log).2) ((wordOf none, a) :: log)) :
    Leads L u ok ((exchange y).Shown lettersSeen) (fun log => AtRest log ∧ J log)
      fun o log => AtRest log ∧ post o log := by
  refine .bind (mid := fun _ log => pending log = (bitsOf y, []) ∧ J log) ?_ fun _ => ?_
  · let inv (p : List Bool × Unit) (log : Log) := ∃ sent, (pending log = (sent, []) ∧ J log) ∧ sent ++ p.1 = bitsOf y
    refine .start (.loop (inv := inv) ?_ (bitsOf y, ())) fun _ now => ⟨[], now, rfl⟩
    rintro ⟨_ | ⟨b, rest⟩, _⟩
    · exact .pure fun _ ⟨_, now, whole⟩ => by simpa [← whole] using now
    refine .bind (.bind (leads_letter (some b) nofun (post := fun _ => inv (rest, ())) ?_) fun _ => .pure fun _ => id)
      fun _ => .pure fun _ => id
    rintro log a - ⟨sent, now, whole⟩ - -
    exact ⟨sent ++ [b], ⟨by simp [pending, bit_wordOf, now], send _ _ _ (now.1 ▸ rfl) now.2⟩, by simpa using whole⟩
  · refine Leads.loop (inv := fun got log => pending log = (bitsOf y, got) ∧ J log) (fun got => ?_) []
    refine .bind (leads_letter none (fun _ _ now => ⟨y, fine, now.1 ▸ rfl⟩) (post := fun o log => o.join.elim
      (AtRest log ∧ post (read got) log) fun b => pending log = (bitsOf y, got ++ [b]) ∧ J log) ?_) fun o => .pure ?_
    · intro log a o ⟨desk, now⟩ kept heard
      have sent : (pending log).1 = bitsOf y := desk ▸ rfl
      have fits := kept _ _ y List.suffix_rfl (bit_wordOf _) sent
      obtain rfl : (pending log).2 = got := desk ▸ rfl
      rw [← heard]
      obtain e | ⟨b, e⟩ := Option.eq_none_or_eq_some (bit a) <;> rw [e] at fits ⊢
      exacts [⟨by simp [AtRest, pending, bit_wordOf, e], last _ _ sent e fits now⟩,
        ⟨by simp [pending, bit_wordOf, e, sent], more _ _ _ sent e now⟩]
    · cases o.join <;> exact fun _ => id

/-- The number of answers that have ended. -/
noncomputable abbrev answered (log : Log) : ℕ := log.countP fun e => (bit e.1).isNone && (bit e.2).isNone

/-- No message is under way, and `c` answers have ended. -/
private abbrev RestAfter (c : ℕ) (log : Log) : Prop := AtRest log ∧ answered log = c

variable (L) in
/-- A query to the oracle costs one. -/
noncomputable abbrev queries : Fn (Ask I O) := (Laws.on (possible L)).fn (Sum.elim 0 1)

private theorem leads_counted {t : Alg (Ask I O) γ} {c} (asks : t.Asks (possible L) (Sum.elim ⊤ ok)) :
    Leads L u ok ((t.subst chat).Shown lettersSeen) (RestAfter c) fun a log => ∃ c', RestAfter c' log ∧
      t.Out (possible L) a ∧
      ∀ f, c' + f a ≤ c + t.wp (queries L) 0 f := by
  induction t generalizing c with
  | pure a => exact .pure fun _ now => ⟨c, now, rfl, fun _ => le_rfl⟩
  | ask q =>
    obtain n | y := q
    · exact .quiet (fun _ _ => logOf_toss) fun _ a _ _ now => ⟨c, now, trivial, fun f => add_le_add_right
        ((zero_add _).ge.trans (Laws.le_fn_on (S := Ask I O) (ans := possible L) (p := Sum.elim 0 1) (q := .inl n)
          (f := f) trivial)) _⟩
    · refine (leads_exchange (y := y) (asks (.inr y) rfl) (J := (answered · = c))
        (post := fun o log => answered log = c + 1 ∧ possible L (.inr y) o)
        (fun _ _ _ _ now => by simp [bit_wordOf, now]) (fun _ _ _ _ e now => by simp [e, now])
        fun _ _ _ e fits now => ⟨by simp [bit_wordOf, e, now], fits⟩).imp
        fun a _ ⟨rest, count, fits⟩ => ⟨_, ⟨rest, count⟩, fits, fun f => ?_⟩
      rw [Nat.cast_succ, add_assoc]
      exact add_le_add_right (Laws.le_fn_on (S := Ask I O) (p := Sum.elim 0 1) (q := .inr y) (f := f) fits) _
  | note v => exact .quiet (fun _ _ => logOf_note) fun _ _ _ _ now => ⟨c, now, rfl, fun _ => le_rfl⟩
  | bind t k ih ih' =>
    refine .bind (ih fun q asked => asks q (.inl asked)) fun a => .each fun log ⟨c', now, out, paid⟩ => ?_
    exact ((ih' a fun q asked => asks q (.inr ⟨a, out, asked⟩)).at log now).imp fun _ _ => .imp
      fun _ ⟨now, out', paid'⟩ =>
        ⟨now, ⟨a, out, out'⟩, fun f => (paid' f).trans (paid fun a => (k a).wp (queries L) 0 f)⟩
  | loop b s ih =>
    refine .start (.loop (inv := fun s' log => ∃ c', RestAfter c' log ∧ Reach (possible L) b s s' ∧
      ∀ f, c' + (Alg.loop b s').wp (queries L) 0 f ≤ c + (Alg.loop b s).wp (queries L) 0 f)
      (fun s' => .each fun log ⟨c', now, reach, paid⟩ => ?_) s) fun _ now => ⟨c, now, .refl, fun _ => le_rfl⟩
    refine ((ih s' fun q asked => asks q ⟨s', reach, asked⟩).at log now).imp ?_
    have round f :=
      (add_le_add_right ((zero_add _).ge.trans (le_wp_loop (τ := 0) (good_on ..) b f s')) _).trans (paid f)
    rintro (s'' | a) _ ⟨c'', now, out, paid'⟩
    exacts [⟨c'', now, reach.tail out, fun f => (paid' _).trans (round f)⟩,
      ⟨c'', now, ⟨s', reach, out⟩, fun f => (paid' (Sum.elim _ f)).trans (round f)⟩]

theorem leads_chat {t : Alg (Ask I O) γ} (asks : t.Asks (possible L) (Sum.elim ⊤ ok)) :
    Leads L u ok ((t.subst chat).Shown lettersSeen) AtRest fun a log => AtRest log ∧ t.Out (possible L) a :=
  .each fun log now => ((leads_counted asks).at log ⟨now, rfl⟩).imp fun _ _ ⟨_, now, out, _⟩ => ⟨now.1, out⟩

variable {P : Prog (Adjoin (Adjoin Empty)) Empty} {x : α} {t : Alg (Ask I O) γ}

/-- The program asks what the text asks. -/
theorem _root_.QL.Common.BegunByLetters.asksOnly (begun : BegunByLetters P x L t)
    (asks : t.Asks (possible L) (Sum.elim ⊤ ok)) : AsksOnly L ok P x := fun 𝒪 T r mem ⟨u, kept⟩ => by
  obtain ⟨l, run, events⟩ := begun 𝒪 T r mem ⟨u, kept⟩
  have same : logOf (l.map (·.1)) = r.side.base.log := by rw [logOf, events, List.reverse_reverse]
  exact same ▸ ((leads_chat asks).whole rfl (same ▸ kept) run).1

/-- An execution with possible answers returns an output of the text. -/
theorem out_of_shown {l y} (run : (t.subst chat).Shown (askDisplay (fun _ => 32) _) l (some y))
    (kept : AnswersFit L u (logOf (l.map (·.1)))) : t.Out (possible L) y :=
  (((leads_chat (ok := ⊤) (by rintro (_ | _) _ <;> trivial)).whole rfl kept run).2 y rfl).2

section
variable [Enc γ] {L₀ : OracleClass I O} (h : ByLetters P x L₀ t) (le : ∀ q, L q ⊆ L₀ q) {𝒪 T m k r}
include h le

/-- A run that ends with possible answers shows an execution of the text. -/
theorem _root_.QL.Common.ByLetters.shown
    (run : r ∈ runsWith (ar := oracleAndCoin (64 * 1)) P [(wordsOf x).length] T (wordsOf x) 𝒪 m) (ends : r.weight ≠ 0)
    (kept : AnswersFit L (fun _ => k) r.side.base.log) : ∃ l y, (t.subst chat).Shown lettersSeen l (some y) ∧
      (bitSize y < m → Says r.out y) ∧ exchanges (l.map (·.1)) = r.side.reverse ∧
      logOf (l.map (·.1)) = r.side.base.log := by
  obtain ⟨l, _, ⟨y, ⟨⟩, shown⟩ | ⟨-, never⟩, spelt, side⟩ := (h m).side run ends fun _ _ => trivial
  · exact ⟨l, y, shown, spelt y rfl, side, by simp [logOf, side]⟩
  · exact (never k (by simpa [side] using kept.mono le)).elim

/-- In a run that ends, the program has asked what the text asks, and not more often. -/
theorem _root_.QL.Common.ByLetters.asked (asks : t.Asks (possible L) (Sum.elim ⊤ ok)) {Q : ℕ}
    (few : t.wp (queries L) 0 0 ≤ Q) {r}
    (run : r ∈ runsWith (ar := oracleAndCoin (64 * 1)) P [(wordsOf x).length] T (wordsOf x) 𝒪 0) (ends : r.weight ≠ 0)
    (kept : AnswersFit L (fun _ => k) r.side.base.log) :
    QueriesSpelled ok r.side.base.log ∧ answered r.side.base.log ≤ Q := by
  obtain ⟨l, y, shown, -, -, same⟩ := h.shown le run ends kept
  obtain ⟨spelled, reached⟩ := (leads_counted asks).whole ⟨rfl, rfl⟩ (same ▸ kept) shown
  obtain ⟨c, ⟨-, rfl⟩, -, paid⟩ := reached y rfl
  exact same ▸ ⟨spelled, by simpa using (paid 0).trans (add_le_add_right few _)⟩

end

/-! ## The run with a clerk -/

variable (L) in
/-- The messages that have ended are possible. -/
@[expose] def Ended (log : Log) : Prop := ∀ e earlier y, e :: earlier <:+ log → bit e.1 = none →
  (pending earlier).1 = bitsOf y → bit e.2 = none → possible L (.inr y) (read (pending earlier).2)

variable (L) in
/-- The message `l` is a possible answer to the bits `s`. -/
@[expose] def Answers (s l : List Bool) : Prop := ∀ y, s = bitsOf y → possible L (.inr y) (read l)

theorem Ended.cons {log : Log} {e} (h : Ended L log)
    (now : bit e.1 = none → bit e.2 = none → Answers L (pending log).1 (pending log).2) : Ended L (e :: log) :=
  fun _ _ y last => forall_suffix_cons (h · · y) (fun fetches spelt ends => now fetches ends y spelt) _ _ last

theorem Ended.kept {log} (h : Ended L log) : AnswersFit L (fun _ => log.length) log := by
  intro e earlier y last q sent
  obtain ends | ⟨b, more⟩ := Option.eq_none_or_eq_some (bit e.2)
  · exact ends ▸ h e earlier y last q sent ends
  · exact more ▸ (length_desk_le earlier).trans_lt last.length_le

variable (L) in
/-- The tray holds what has been sent, and the rest of a possible answer. -/
@[expose] def Holding (tray : Tray) (log : Log) : Prop := (pending log).1 = tray.1 ∧ tray.2.elim ((pending log).2 = [])
  fun rest => ∃ y a, tray.1 = bitsOf y ∧ possible L (.inr y) (some a) ∧ (pending log).2 ++ rest = bitsOf a

variable {S : Interface} [Coins S] {ans : AllowedAnswers S} {s : ∀ y, ℕ → Alg S (Option (O y × ℕ))} {m : ℕ}
  [Enc.Injective I] [∀ y, Enc.Injective (O y)]
  (answers : ∀ y left, (s y left).Sure ans (∀ a ∈ ·, possible L (.inr y) (some a.1)))
include answers

theorem out_clerk {q left tray log a tray'} (ended : Ended L log) (holds : Holding L tray log)
    (out : (clerk s (.inr (q, left)) tray).Out ans (some (a, tray'))) :
    Ended L ((q, a.1) :: log) ∧ Holding L tray' ((q, a.1) :: log) := by
  obtain ⟨sent, rest⟩ := tray
  rw [clerk] at out
  obtain fetch | ⟨b, send⟩ := Option.eq_none_or_eq_some (bit q) <;> rw [‹bit q = _›] at out
  swap
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj out)
    exact ⟨ended.cons fun none => by simp [send] at none, by simp [Holding, pending, send, holds.1]⟩
  obtain ⟨_ | ⟨message, _⟩, drawn, ⟨⟩⟩ := out
  obtain ⟨y, z, spelt, lawful, whole⟩ :
      ∃ y z, sent = bitsOf y ∧ possible L (.inr y) (some z) ∧ (pending log).2 ++ message = bitsOf z := by
    obtain _ | rest := rest
    · obtain unread | ⟨y, found⟩ := Option.eq_none_or_eq_some (read sent : Option I) <;>
        simp only [Option.elim, ‹read sent = _›] at drawn
      · cases drawn
      obtain ⟨_ | z, answer, ⟨⟩⟩ := drawn
      exact ⟨y, z.1, (bitsOf_of_read found).symm, answers y _ _ answer z rfl, by simp [show _ = [] from holds.2]⟩
    · obtain ⟨⟩ := drawn
      exact holds.2
  obtain _ | ⟨b, message⟩ := message
  · refine ⟨ended.cons fun _ _ y' spelt' => ?_, by simp [Holding, pending, fetch, bit_word]⟩
    obtain rfl : y = y' := bitsOf_injective (spelt.symm.trans (holds.1.symm.trans spelt'))
    rwa [(List.append_nil _).symm.trans whole, read_bitsOf]
  · exact ⟨ended.cons fun _ none => by simp [bit_word] at none,
      by simpa [pending, fetch, bit_word] using holds.1, y, z, spelt, lawful, by
        simpa [pending, fetch, bit_word] using whole⟩

private theorem exists_path {fuel left c tray log r tray'} (sober : Prog.Sober c) (ended : Ended L log)
    (holds : Holding L tray log)
    (out : ((carriedOn (ar := oracleAndCoin (64 * 1)) pass m fuel left c).hosted (clerk s) tray).Out ans
      (some (some r, tray'))) :
    ∃ p, ((c.tree (Rec _) 0 fuel).map (·.1.result m)).Path p r.1 ∧ Ended L (logOf (eventsOf 0 p) ++ log) := by
  induction fuel generalizing left c tray log with
  | zero => cases out
  | succ fuel ih =>
    by_cases final : c.Final
    · rw [carriedOn_final final] at out
      obtain ⟨⟩ := out
      exact ⟨[], Prog.Control.tree_final final _ ▸ .done _, ended⟩
    rw [Prog.Control.tree_succ final]
    obtain ⟨r, e, next⟩ | ⟨_ | o, q, k, e, next⟩ := sober.next (ar := recording (oracleAndCoin (64 * 1)))
    · rw [carriedOn_silent sober final e] at out
      split at out
      · cases out
      obtain ⟨_, ⟨_, -, rfl⟩, out⟩ := out
      simpa only [e, ITree.done_bind, ITree.map_map] using ih next ended holds out
    · rw [carriedOn_record sober final e next] at out
      split at out
      · cases out
      obtain ⟨_, ⟨_, -, rfl⟩, out⟩ := out
      obtain ⟨p, path, later⟩ := ih (next _) ended holds out
      refine ⟨⟨.call none, q, (0 : BitVec 0)⟩ :: p, ?_, later⟩
      simpa only [e, ITree.ask_bind, ITree.done_bind, ITree.map_ask, ITree.map_map] using .ask _ path
    rw [carriedOn_call sober final e next] at out
    split at out
    · cases out
    obtain ⟨_ | ⟨_ | a, tray₁⟩, call, out⟩ := out
    iterate 2 cases out
    have step : Ended L (logOf [.call ⟨o, q, a.1⟩] ++ log) ∧ Holding L tray₁ (logOf [.call ⟨o, q, a.1⟩] ++ log) := by
      obtain _ | _ | ⟨⟨⟩⟩ := o
      · obtain ⟨_ | _, ⟨_, -, ⟨⟩⟩, ⟨⟩⟩ := call
        exact ⟨ended, holds⟩
      · obtain ⟨_ | _, call, ⟨⟩⟩ := call
        exact out_clerk answers ended holds call
    dsimp only [Option.elim] at out
    split at out
    · cases out
    obtain ⟨p, path, later⟩ := ih (next _) step.1 step.2 out
    refine ⟨_, by simpa only [e, ITree.ask_bind, ITree.done_bind, ITree.map_ask, ITree.map_map] using .ask _ path, ?_⟩
    rwa [← List.append_assoc, ← logOf_append] at later

/-- What the program returns is an output of the text, if the answers are possible. -/
theorem sure_served [Enc γ] {N : ℕ} (classical : P.Classical) (executes : ByLetters P x L t) :
    (served s m P x N).Sure ans (∀ r ∈ ·, ∃ y, t.Out (possible L) y ∧ (bitSize y < m → Says r.1 y)) := by
  rintro _ ⟨_ | ⟨_ | r, tray⟩, out, rfl⟩ _ ⟨⟩
  rw [forTotal_eq] at out
  split at out
  · cases out
  obtain ⟨p, path, ended⟩ := exists_path answers (.root (classical_louder classical) _) (log := [])
    (tray := ([], none)) (by simp [Ended]) ⟨rfl, rfl⟩ out
  have kept := (List.append_nil _ ▸ ended).kept
  obtain ⟨l, _, events, ⟨y, ⟨⟩, run⟩ | ⟨-, strays⟩, spelt⟩ := (executes m).of_path classical path fun _ _ => trivial
  · exact ⟨y, out_of_shown run (events ▸ kept), spelt y rfl⟩
  · exact (strays _ (events ▸ kept)).elim

end QL.Common.Letter

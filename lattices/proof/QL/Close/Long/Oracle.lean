/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Guest.Called
import QL.Machine.Runs.Halting
import QL.Close.Texts.Stateful
import QL.Run.Long.Rules.Call
import QL.Run.Long.Rules.Rename
import Crypto.Machine.Sober
import QL.Machine.Recorded.TraceSide
public import QLStatement.Base.Tie.Text.Queries
import QL.Machine.Events.Occurs
import QL.Text.Alg.Memory.Array.Basic
public import QL.Close.Long.Performs

/-! # From programs with stacks to the trusted machine: an oracle whose answers depend on the past, and a guest -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg Tape Crypto Filter Topology

/-- The call shows an answer that is not allowed. -/
@[expose] def Display.wrong {S : Interface} {E : Type} (D : Display S E) (ans : AllowedAnswers S) (q : S.Query)
    (l : List E) : Prop :=
  ∃ a, D.call q l (some a) ∧ ¬ans q a

theorem Machine.good_bitFn {W : ℕ} {κ : AnswerLaw W} : (bitFn κ).Good ⊤ :=
  (Keeping.good (allowed := ⊤) fun _ _ _ _ => trivial).top

namespace Tape

/-- The program with coins, an oracle and the subroutine `A`. -/
@[expose] def Source.oracleWith (s : Source) (A : CoinProgram) : Prog Machine.Names Empty := s.prog (extOracle A.tame)

theorem Source.classical_oracleWith (s : Source) (A : CoinProgram) : (s.oracleWith A).Classical :=
  s.classical_prog (classical_extOracle A.classical_tame)

/-- The program with coins and an oracle. -/
@[expose] def Source.oracle (s : Source) : Prog Machine.Names Empty := s.oracleWith .nil

/-- Answered by `κ` on `L` words, `P` carries out `t` on `x` with `k` steps for each event. -/
structure Enacted {S : Interface} {α β : Type} [Enc α] [Enc β] (P : Prog Machine.Names Empty) (x : α) {L : ℕ}
    (κ : AnswerLaw (64 * L)) (E : FnT S (Transcript (oracleAndCoin (64 * L)))) (k : ℕ) (t : Alg S β) : Prop where
  mean : ∀ τ (f : β → _ → ℝ≥0∞) T m (g : RunOutcome (oracleAndCoin (64 * L)) m → ℝ≥0∞),
    (∀ r y, Machine.Agrees (true :: bitsOf y) r.out → g r ≤ τ * r.cost + f y r.side) →
    κ.law.mean P [(wordsOf x).length] T (wordsOf x) g ≤
      k * τ * (bitSize x + 1) + t.wp (E.price (k * τ)) (k * τ) f []
  halts : t.wp (E.price 1) 1 0 [] ≠ ⊤ → ∀ m,
    Tendsto (fun T => κ.law.mean (m := m) P [(wordsOf x).length] T (wordsOf x) fun _ => 1) atTop (𝓝 1)

/-- The program `P` takes `N` steps on `x` in each run whose exchanges stay `on`; so it halts with probability one if
all exchanges that can occur are `on`. -/
structure Timed {α : Type} [Enc α] (P : Prog Machine.Names Empty) (x : α) {L : ℕ} (N : ℕ)
    (on : Transcript (oracleAndCoin (64 * L)) → Prop) : Prop where
  cost : ∀ T m O, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * L)) P [(wordsOf x).length] T (wordsOf x) O m,
    (∀ tr, tr <:+ r.side → on tr) → r.cost ≤ N
  ends : ∀ (κ : AnswerLaw (64 * L)) T m, (∀ tr, κ.law.chance tr ≠ 0 → on tr) → N < T →
    (κ.law.mean (m := m) P [(wordsOf x).length] T (wordsOf x) fun _ => 1) = 1

theorem Timed.mono {α : Type} [Enc α] {P} {x : α} {L N N' : ℕ} {on} (h : Timed (L := L) P x N on) (le : N ≤ N') :
    Timed P x N' on :=
  ⟨fun T m O r hr toward => (h.cost T m O r hr toward).trans le, fun κ T m all late =>
    h.ends κ T m all (le.trans_lt late)⟩

/-- The program `P` on `x` has at no time made the exchanges `goal`, unless there are none. -/
@[expose] def Misses {α : Type} [Enc α] (P : Prog Machine.Names Empty) (x : α) {L : ℕ}
    (goal : Transcript (oracleAndCoin (64 * L))) : Prop :=
  ∀ T m O, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * L)) P [(wordsOf x).length] T (wordsOf x) O m,
    r.side = goal → goal = []

/-- The program `P` on `x` uses at most `S` cells as long as the exchanges are `on`. -/
@[expose] def Housed {α : Type} [Enc α] (P : Prog Machine.Names Empty) (x : α) {L : ℕ} (S : ℕ)
    (on : Transcript (oracleAndCoin (64 * L)) → Prop) : Prop :=
  ∀ T m O, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * L)) P [(wordsOf x).length] T (wordsOf x) O m,
    (∀ tr, tr <:+ r.side → on tr) → r.space ≤ S

theorem log_base_suffix {W : ℕ} {tr goal : Transcript (oracleAndCoin W)} (h : tr <:+ goal) :
    tr.base.log <:+ goal.base.log :=
  (h.filterMap _).filterMap _

/-- The worst answer among those that keep the exchanges `on`. -/
@[expose] noncomputable def following {W : ℕ} (on : Transcript (oracleAndCoin W) → Prop) :
    FnT bitSig (Transcript (oracleAndCoin W))
  | none, f, tr => ⨆ (a : Word) (_ : on (⟨none, (0 : BitVec 0), a⟩ :: tr)),
      f (bitList a) (⟨none, (0 : BitVec 0), a⟩ :: tr)
  | some q, f, tr => ⨆ (a) (_ : on (⟨some none, Common.word W q, a⟩ :: tr)),
      f (bitList a) (⟨some none, Common.word W q, a⟩ :: tr)

theorem good_following {W : ℕ} {on} : (following (W := W) on).Good ⊤ := .of_apply <| by
  rintro (_ | q) f g d le tr <;>
    exact iSup₂_le fun a h => (le _ trivial _).trans (add_le_add_right (by exact le_iSup₂_of_le a h le_rfl) _)

/-- The worst answer among those that lead to the exchanges `goal`; nothing is claimed once these are complete. -/
@[expose] noncomputable def barred {W : ℕ} (goal : Transcript (oracleAndCoin W)) :
    FnT bitSig (Transcript (oracleAndCoin W)) :=
  fun q f => following (· <:+ goal) q fun l tr => ⨅ _ : tr ≠ goal, f l tr

theorem good_barred {W : ℕ} {goal} : (barred (W := W) goal).Good ⊤ :=
  .of_apply fun q _ _ c le => good_following.le_apply q _ _ c fun l _ tr => by
    simpa only [ENNReal.add_iInf] using iInf_mono fun _ => le l trivial tr

section
variable {G ω : Type} {ans : AllowedAnswers (ghostSig G)} {V : FnT bitSig ω}

variable (ans V) in
/-- As `V`; nothing is claimed after an answer outside `ans`. -/
@[expose] noncomputable def keeping : FnT (ghostSig G) ω := fun q f => V q.2 fun l μ => ⨅ _ : ans q l, f l μ

theorem good_keeping (hV : V.Good ⊤) : (keeping ans V).Good ans :=
  .of_apply fun q _ _ c le => hV.le_apply q.2 _ _ c fun l _ μ => by
    simpa only [ENNReal.add_iInf] using iInf_mono fun allowed => le l allowed μ

theorem le_keeping (hV : V.Good ⊤) (q f μ) : V q.2 f μ ≤ keeping ans V q f μ :=
  hV.mono_apply q.2 (fun _ _ _ => le_iInf fun _ => le_rfl) μ

end

/-- The coin returns any word, the oracle an allowed word. -/
abbrev wordsIn {G : Type} {W : ℕ} (allowed : BitVec W → BitVec W → Prop) : AllowedAnswers (ghostSig G) :=
  fun q => bitAns allowed q.2

/-- Along exchanges with allowed answers and at most `Q` queries, each query pays `c` events. -/
theorem wp_following {G β : Type} {W : ℕ} {t : Alg (ghostSig G) β} {allowed : BitVec W → BitVec W → Prop} {on}
    {c Q n : ℝ≥0∞} (y : ℕ)
    (keeps : ∀ tr q a, on (⟨some none, q, a⟩ :: tr) → allowed q a ∧ (Transcript.base tr).log.length + 1 ≤ Q)
    (net : t.unpaid (wordsIn allowed) (c • (·.2.elim 0 1)) ≤ n) :
    t.wp ((keeping (wordsIn allowed) (following on)).price y) y 0 [] ≤ y * (n + c * Q) := by
  have scaled := (wp_unpaid_scaled (y := y) (by finiteness)).trans (mul_le_mul_right net _)
  refine (wp_le_map (φ := fun v (tr : Transcript (oracleAndCoin W)) => y * c * (Q - tr.base.log.length) + v) (g := 0)
    good_unpaid (fun _ _ le _ => add_le_add_right le _) (fun _ _ => (add_left_comm ..).le) ?_
    (fun _ _ _ => zero_le) []).trans ((add_le_add (mul_le_mul_right tsub_le_self _) scaled).trans_eq (by ring))
  rintro ⟨g, _ | q⟩ - f f' le tr <;>
    refine (add_le_add_right (iSup₂_le fun a next => ?_) _).trans (add_left_comm ..).le
  · have word : wordsIn allowed (g, none) (bitList a) := List.length_ofFn
    exact (iInf_le _ word).trans ((le _ word _).trans
      (add_le_add_right (le_trans (by simp [-List.ofFn_succ]) (Fn.le_paying word)) _))
  · obtain ⟨fine, few⟩ := keeps _ _ _ next
    have left : Q - tr.base.log.length = Q - (tr.base.log.length + 1 : ℕ) + 1 := by
      rw [Nat.cast_succ, ← tsub_tsub, tsub_add_cancel_of_le (ENNReal.le_sub_of_add_le_left (by finiteness) few)]
    have word : wordsIn allowed (g, some q) (bitList a) := ⟨a, rfl, fine⟩
    refine (iInf_le _ word).trans ((le _ word _).trans ?_)
    rw [left, mul_add_one, add_assoc, add_comm (y * c)]
    exact add_le_add_right (tsub_le_iff_right.1 (le_trans (by simp) (Fn.le_paying word))) _

/-- The same if the events are counted. -/
theorem wp_following_le {G β : Type} {W : ℕ} {t : Alg (ghostSig G) β} {allowed : BitVec W → BitVec W → Prop} {on}
    {n : ℕ} (keeps : ∀ tr q a, on (⟨some none, q, a⟩ :: tr) → allowed q a)
    (events : t.events (.on (wordsIn allowed)) ≤ n) (y : ℕ) :
    t.wp ((keeping (wordsIn allowed) (following on)).price y) y 0 [] ≤ y * n :=
  (wp_following (c := 0) (Q := ⊤) y (fun tr q a next => ⟨keeps tr q a next, le_top⟩)
    ((wp_unpaid_le events fun _ _ => le_rfl).trans_eq (zero_add _))).trans_eq (by simp)

/-- On the bits `q` the guest `A` takes time `T` and space `S`, a copy of `q` aside, and `E` bounds the mean over the
first `L` words of its output; the oracle is not asked meanwhile. -/
def Hosts (A : CoinProgram) {L : ℕ} (T S : ℕ) (q : List Bool)
    (E : (List Bool → Transcript (oracleAndCoin (64 * L)) → ℝ≥0∞) → Transcript (oracleAndCoin (64 * L)) → ℝ≥0∞) :
    Prop :=
  q ≠ [] ∧ ∃ u, Returns A coinQ (pack q) L u T (S + (pack q).length) ∧ ∀ f tr,
    val fair u (fun ws _ => ⨆ (tr') (_ : tr'.base = tr.base), f (unpack ws) tr') () ≤ E f tr

/-- A call of the guest with the data `g` lasts `time g` events longer. -/
@[expose] def delay {S : Interface} {G : Type} (time : G → ℕ) : ∀ q, Alg (S ⊞ guestSig G) ((S ⊞ guestSig G).Answer q)
  | .inl q => .ask (S := S ⊞ guestSig G) (.inl q)
  | .inr q => after (time q.1) (.ask (S := S ⊞ guestSig G) (.inr q))

variable {L N : ℕ} {κ : AnswerLaw (64 * L)} {τ : ℝ≥0∞} {A : CoinProgram}

private theorem price_askAr : ∀ o, (oracleAndCoin (64 * L)).price o ≤ 1 := fun | none | some none => le_rfl

/-- Kind `true`: a query of `L` words to the oracle; kind `false`: coins, or `A` in time and space `N`. -/
@[expose] noncomputable def oracleOut (A : CoinProgram) (N L : ℕ) : Outside (Machine.askSig (64 * L)) :=
  let Y := given A coinQ N N (coinWords .empty) True
  ⟨fun b q n => if b then (Comp.perform (.call (some none)) (Common.word (64 * L) q)).map toWords
      else Comp.mapNames (coinName _) (Y.run (q ≠ []) q n),
    fun b q n => if b then q.length = 64 * L ∧ n = L else Y.ok (q ≠ []) q n,
    fun b q n => if b then 0 else Y.time (q ≠ []) q n + 1, fun _ => .done ()⟩

theorem lends_oracleOut : Lends (extOracle A.tame) (oracleOut A N L) N :=
  lends_oracle (lends_given_coin A N N) (fun _ _ h => ⟨h, rfl, rfl⟩) fun _ _ h => ⟨h.1, h.2, rfl⟩

theorem time_oracleOut : ∀ b q n, (oracleOut A N L).ok b q n → (oracleOut A N L).time b q n ≤ N + 1
  | false, _, _, ok => Nat.succ_le_succ (time_given _ _ _ ok)
  | true, _, _, _ => Nat.zero_le _

/-- The coins of a guest are fair and leave the exchanges with the oracle as they are. -/
private theorem val_coinName {γ : Type} (u : Comp coinQ γ) (f : γ → _ → ℝ≥0∞) (tr) :
    val (logged κ.law) (Comp.mapNames (coinName _) u) f tr ≤
      val fair u (fun a _ => ⨆ (tr') (_ : tr'.base = tr.base), f a tr') () := by
  induction u generalizing tr with
  | done => exact le_iSup₂_of_le tr rfl le_rfl
  | ask e q k ih =>
    cases e
    case call o =>
      obtain _ | ⟨⟨⟩⟩ := o
      exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (ih a _) _
    all_goals exact zero_le

/-- The call for a coin, or for a query that is filled up to `L` words. -/
@[expose] def bitRaw (L : ℕ) : Option (List Bool) → Raw
  | none => (false, 1, [])
  | some q => (true, L, q.takeD (64 * L) false)

theorem ok_bitRaw : ∀ q, (oracleOut A N L).ok (bitRaw L q).1 (bitRaw L q).2.2 (bitRaw L q).2.1
  | none => ⟨trivial, rfl⟩
  | some _ => ⟨by simp [bitRaw], rfl⟩

theorem cost_bitRaw (q) : 1 + 64 * (bitRaw L q).2.1 + (bitRaw L q).2.2.length +
    (oracleOut A N L).time (bitRaw L q).1 (bitRaw L q).2.2 (bitRaw L q).2.1 ≤ 128 * L + 66 := by
  cases q <;> simp [bitRaw, oracleOut, given]
  omega

/-- A run as a guest is the run that the host sees. -/
private theorem Returns.oracleOut {T : ℕ} {q u} (h : Returns A coinQ (pack q) L u T (N + (pack q).length)) (ne : q ≠ [])
    (le : T ≤ N) : (oracleOut A N L).ok false q L ∧ (oracleOut A N L).run false q L = Comp.mapNames (coinName _) u ∧
      (oracleOut A N L).time false q L ≤ T + 1 := by
  obtain ⟨ok, run, time⟩ := h.given (Θ := coinQ) (coins := coinWords .empty) (c := True) le
  simp only [Tape.oracleOut, decide_eq_true ne, Bool.false_eq_true, ite_false, run]
  exact ⟨ok, trivial, Nat.succ_le_succ time⟩

section
variable {G G' γ : Type} {ans : AllowedAnswers (ghostSig G ⊞ guestSig G')} {t : Alg (ghostSig G ⊞ guestSig G') γ}
  {E : FnT (ghostSig G ⊞ guestSig G') (Transcript (oracleAndCoin (64 * L)))} {time : G' → ℕ} {K : ℕ}

/-- The answers to both kinds of calls are strings. -/
private def bothGood (ans : AllowedAnswers (ghostSig G ⊞ guestSig G')) :
    (ghostSig G ⊞ guestSig G').Query → List Bool → Prop :=
  Sum.rec (fun q => ans (.inl q)) fun q => ans (.inr q)

private abbrev bothAns (ans : AllowedAnswers (ghostSig G ⊞ guestSig G')) :
    AllowedAnswers (rawSig (ghostSig G ⊞ guestSig G').Query) :=
  rawAns (bothGood ans)

/-- Coins, the oracle and the guest are called. -/
private def bothServe (L : ℕ) :
    ∀ q, Alg (rawSig (ghostSig G ⊞ guestSig G').Query) ((ghostSig G ⊞ guestSig G').Answer q) :=
  Sum.rec (fun q => bitServe (.inl q) L q.2) fun q => shortCall (.inr q) (false, L, q.2) fun a => a

private theorem sure_bothServe (q) : (bothServe L q).Sure (bothAns ans) (ans q) := by
  intro a o
  obtain ⟨g, _ | q⟩ | q := q <;> obtain ⟨_, o, e⟩ := o <;> exact out_charge.1 e ▸ o.2

/-- The outside `X` allows and times the calls as `oracleOut` does, and `E` bounds what `V` makes of its runs. -/
private theorem worth_calls {Ω ω : Type} {Θ : QSig Ω Empty} {X : Outside Θ} {_ : Marking (ω → ℝ≥0∞)} {V : FnT _ ω} {E}
    (hV : V.Good ⊤) (hE : E.Good ans) (ok : X.ok = (oracleOut A N L).ok) (steps : X.time = (oracleOut A N L).time)
    (bit : ∀ (q : (ghostSig G).Query) (f : List Bool → ω → ℝ≥0∞) μ,
      val V (X.run (bitRaw L q.2).1 (bitRaw L q.2).2.2 (bitRaw L q.2).2.1)
        (fun ws μ => ⨅ _ : ws.length = (bitRaw L q.2).2.1, f (unpack ws) μ) μ ≤ E (.inl q) f μ)
    (guest : ∀ q, t.Asked ans (.inr q) → q.2.length ≤ K ∧ X.ok false q.2 L ∧ X.time false q.2 L ≤ time q.1 + 1 ∧
      ∀ (f : List Bool → ω → ℝ≥0∞) μ, τ * time q.1 + val V (X.run false q.2 L)
        (fun ws μ => ⨅ _ : ws.length = L, f (unpack ws) μ) μ ≤ E (.inr q) f μ) :
    Worth X V τ ans t (bothServe L) (bothAns ans) (128 * L + K + 68) E := by
  refine ⟨hE, rawVal X V τ ⊤ (bothGood ans), good_rawVal hV, le_rawVal hV, fun y hy q o f μ => ?_⟩
  have call g (r : Raw) (f : List Bool → ω → ℝ≥0∞) {T : ℕ} {v} (ok : X.ok r.1 r.2.2 r.2.1)
      (cost : 1 + 64 * r.2.1 + r.2.2.length + X.time r.1 r.2.2 r.2.1 ≤ 128 * L + K + 66 + T)
      (le : τ * T + val V (X.run r.1 r.2.2 r.2.1) (fun ws μ => ⨅ (_ : ws.length = r.2.1)
        (_ : bothGood ans g (unpack ws)), y + f (unpack ws) μ) μ ≤ y + v) :
      (shortCall g r fun a => a).wp ((rawVal X V τ ⊤ (bothGood ans)).price y) y f μ ≤
        ((128 * L + K + 68) * (0 + 1) : ℕ) * y + v := by
    refine (wp_shortCall ..).trans_le ((add_le_add_right ((iInf_le _ trivial).trans (((rawFn_eq ..).trans_le
      (iInf_le _ ok)).trans (add_le_add_left (mul_le_mul_right (Nat.cast_le.2 cost) _) _))) _).trans ?_)
    grw [Nat.cast_add _ T, mul_add, add_assoc, le, hy]
    exact le_of_eq (by push_cast; ring)
  have kept q (f) μ := hE.le_apply q (fun a μ => ⨅ _ : ans q a, y + f a μ) f y (fun _ ha _ => iInf_le _ ha) μ
  obtain q | q := q
  · have served := call (.inl q) (bitRaw L q.2) f (T := 0) (ok ▸ ok_bitRaw q.2)
      (steps ▸ (cost_bitRaw q.2).trans (by omega)) (by simpa [bothGood] using (bit q _ μ).trans (kept (.inl q) f μ))
    obtain ⟨_, _ | _⟩ := q <;> exact served
  · obtain ⟨short, allowed, slow, le⟩ := guest q o
    exact call (.inr q) (false, L, q.2) f allowed (by dsimp only; omega) ((le _ μ).trans (kept (.inr q) f μ))

/-- The same for `oracleOut`, if `F` bounds what `V` makes of one exchange, and `E` bounds `F`. -/
private theorem worth_below {ω : Type} {V : FnT (effSig (oracleAndCoin (64 * L)).qsig) ω} {E} {F : FnT bitSig ω}
    (hV : V.Good ⊤) (hE : E.Good ans)
    (coin : ∀ f μ, V ⟨.call none, (0 : BitVec 0)⟩ (fun a => f (bitList (n := 64) a)) μ ≤ F none f μ)
    (oracle : ∀ q f μ, V ⟨.call (some none), Common.word (64 * L) q⟩ (fun a => f (bitList (n := 64 * L) a)) μ ≤
      F (some q) f μ) (le : ∀ q f μ, F q.2 f μ ≤ E (.inl q) f μ)
    (guest : ∀ q, t.Asked ans (.inr q) → q.2.length ≤ K ∧ (oracleOut A N L).ok false q.2 L ∧
      (oracleOut A N L).time false q.2 L ≤ time q.1 + 1 ∧ ∀ (f : List Bool → ω → ℝ≥0∞) μ, τ * time q.1 +
        val V ((oracleOut A N L).run false q.2 L) (fun ws μ => ⨅ _ : ws.length = L, f (unpack ws) μ) μ ≤
          E (.inr q) f μ) : Worth (oracleOut A N L) V τ ans t (bothServe L) (bothAns ans) (128 * L + K + 68) E := by
  refine worth_calls hV hE rfl rfl (fun q f μ => le_trans ?_ (le q f μ)) guest
  obtain ⟨g, _ | s⟩ := q
  · exact (hV.mono_apply _ (fun a _ μ => (iInf_le _ rfl).trans_eq (congrArg (f · μ) (List.append_nil _))) μ).trans
      (coin _ μ)
  · simp only [bitRaw, oracleOut, word_takeD, ite_true, val_map]
    exact (hV.mono_apply _ (fun a _ μ => (iInf_le _ (length_toWords_mul a)).trans_eq
      (congrArg (f · μ) (unpack_toWords a))) μ).trans (oracle s _ μ)

/-- The time of the guest, at the price `τ` for a step. -/
private noncomputable def delayed (E : FnT (ghostSig G ⊞ guestSig G') (Transcript (oracleAndCoin (64 * L))))
    (time : G' → ℕ) (τ : ℝ≥0∞) : FnT (ghostSig G ⊞ guestSig G') (Transcript (oracleAndCoin (64 * L)))
  | .inl q => E (.inl q)
  | .inr q => fun f μ => τ * time q.1 + E (.inr q) f μ

private theorem worth_oracle (hE : E.Good ans) (le : ∀ q f tr, Machine.bitFn κ q.2 f tr ≤ E (.inl q) f tr)
    (hosts : ∀ q, t.Asked ans (.inr q) → q.2.length ≤ K ∧ time q.1 ≤ N ∧ Hosts A (time q.1) N q.2 (E (.inr q))) :
    Worth (oracleOut A N L) (logged κ.law) τ ans t (bothServe L) (bothAns ans) (128 * L + K + 68)
      (delayed E time τ) := by
  refine worth_below (time := time) (good_logged _)
    ⟨fun | .inl q => hE.le (.inl q) | .inr q => (hE.price _).le (.inr q)⟩
    (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) le fun q o => ?_
  obtain ⟨short, fast, ne, u, returns, mean⟩ := hosts q o
  obtain ⟨ok, run, slow⟩ := returns.oracleOut ne fast
  refine ⟨short, ok, slow, fun f μ => add_le_add_right (run ▸ (val_coinName ..).trans ?_) _⟩
  refine (val_mono good_fair (fun _ ws path _ => ?_) _).trans (mean f μ)
  exact iSup₂_mono fun _ _ => iInf_le _ (returns.length path)

end

private theorem coins_coinName {γ : Type} {W : ℕ} {u : Comp coinQ γ} (classical : u.Classical) {es a}
    (p : (Comp.mapNames (coinName W) u).Path es a) :
    ∃ es', u.Path es' a ∧ (Comp.Trace.exchanges (ar := oracleAndCoin W) es).map Event.call =
      (Comp.Trace.exchanges (ar := Arity.empty.withCoin) es').map
        fun | ⟨none, _, x⟩ => .call ⟨none, (0 : BitVec 0), x⟩ := by
  induction u, classical using Comp.Classical.effect_induction generalizing es with
  | done => cases p; exact ⟨_, .done _, rfl⟩
  | abort => exact (Comp.not_path_abort p).elim
  | call o q _ _ ih =>
    obtain _ | ⟨⟨⟩⟩ := o
    obtain ⟨r, _, rfl, rest⟩ := ITree.path_ask.1 p
    obtain ⟨_, inner, same⟩ := ih r rest
    obtain rfl : q = (0 : BitVec 0) := Subsingleton.elim (α := BitVec 0) ..
    exact ⟨_, .ask _ inner, congrArg (List.cons _) same⟩

/-- The coin and the oracle are seen as single exchanges. -/
@[expose] def ghostDisplay (G : Type) (W : ℕ) : Display (ghostSig G) (Sight (oracleAndCoin W)) :=
  Display.plain.withCalls fun q => bitCall W q.2

/-- The guest tosses coins, and its first `L` words, as bits, are the answer. -/
@[expose] def guestDisplay (A : CoinProgram) (G : Type) (L : ℕ) :
    Display (guestSig G) (Sight (oracleAndCoin (64 * L))) :=
  Display.plain.withCalls fun q => Behavior.guest A L (64 * L) q.2

theorem closed_ghostDisplay (G : Type) (W : ℕ) : (ghostDisplay G W).Closed :=
  Machine.closed_withCalls fun | (_, none) | (_, some _) => Machine.closed_once _

theorem closed_both (A : CoinProgram) (G G' : Type) (L : ℕ) :
    ((ghostDisplay G (64 * L)).add (guestDisplay A G' L)).Closed :=
  Machine.closed_withCalls fun | .inl (_, none) | .inl (_, some _) | .inr _ => Machine.closed_once _

private theorem bit_heard {q p ws} (path : ((oracleOut A N L).loud.run (bitRaw L q).1 (bitRaw L q).2.2
    (bitRaw L q).2.1).Path p ws) {l : List (Sight (oracleAndCoin (64 * L)))}
    (events : l.map (·.1) = Machine.eventsOf 0 p) :
    ws.length = (bitRaw L q).2.1 ∧ bitCall (64 * L) q l (some (unpack ws)) := by
  cases q with
  | none =>
    obtain ⟨r, _, rfl, rest⟩ := ITree.path_ask.1 path
    cases rest
    exact ⟨rfl, .inr ⟨_, ⟨r, List.append_nil _, events⟩, fun _ e => (Option.some.inj e).symm⟩⟩
  | some q =>
    obtain ⟨r, _, rfl, rest⟩ := ITree.path_ask.1 path
    cases rest
    exact ⟨length_toWords_mul _, .inr ⟨_, ⟨r, unpack_toWords _, word_takeD _ q ▸ events⟩,
      fun _ e => (Option.some.inj e).symm⟩⟩

section
variable {G G' γ : Type} {ans : AllowedAnswers (ghostSig G ⊞ guestSig G')} {t : Alg (ghostSig G ⊞ guestSig G') γ}
  {E : FnT (ghostSig G ⊞ guestSig G') (Transcript (oracleAndCoin (64 * L)))} {time : G' → ℕ} {K : ℕ}

private theorem displays_oracle [Enc γ] {fair} (hosts : ∀ q, t.Asked ans (.inr q) → q.2.length ≤ K ∧ q.2 ≠ [] ∧
      time q.1 ≤ N ∧ ∃ u, Returns A coinQ (pack q.2) L u (time q.1) (N + (pack q.2).length)) :
    let D := (ghostDisplay G (64 * L)).add (guestDisplay A G' L)
    Displays fair D ans (oracleOut A N L) t (bothServe L) (bothAns ans) (128 * L + K + 68)
      fun goal => D.along ans (Toward goal) (D.wrong ans) := by
  intro D
  refine ⟨closed_both .., rfl, fun T goal _ => worth_calls (time := time) good_logging Display.good_along
    rfl rfl (fun q f μ => le_iInf fun ⟨start, right⟩ => val_logging_le ?_ fun p a l path events toward => ?_)
    fun q o => ?_⟩
  · obtain ⟨_, _ | q⟩ := q <;> exact fun _ => trivial
  · obtain ⟨whole, call⟩ := bit_heard path events
    have allowed : ans (.inl q) (unpack a) := by_contra fun no => right l ⟨_, call, no⟩ (toward start)
    exact (iInf_le _ whole).trans (le_iSup₂_of_le _ l (le_iSup_of_le ⟨allowed, call, toward start⟩ le_rfl))
  obtain ⟨short, ne, fast, u, returns⟩ := hosts q o
  obtain ⟨ok, run, slow⟩ := returns.oracleOut ne fast
  refine ⟨short, ok, slow, fun f μ => le_iInf fun ⟨start, right⟩ => ?_⟩
  rw [zero_mul, zero_add, show (Outside.loud _).run _ _ _ = _ from congrArg (Comp.mapNames _) run]
  refine val_logging_le ((returns.classical.mapNames _).mapNames _) fun p a l path events toward => ?_
  obtain ⟨_, inner, calls⟩ := calls_heard (returns.classical.mapNames _) path
  obtain ⟨_, inner, coins⟩ := coins_coinName returns.classical inner
  obtain ⟨O, n, r, mem, halted, out, side⟩ := returns.ran inner
  have call : D.call (.inr q) l (some (unpack a)) :=
    .inr ⟨_, ⟨returns.plain, O, n, r, mem, halted, out, side ▸ events.trans (calls.trans coins)⟩, fun _ e =>
        (Option.some.inj e).symm⟩
  have allowed : ans (.inr q) (unpack a) := by_contra fun no => right l ⟨_, call, no⟩ (toward start)
  exact (iInf_le _ (returns.length inner)).trans
    (le_iSup₂_of_le _ l (le_iSup_of_le ⟨allowed, call, toward start⟩ le_rfl))

private theorem wp_delayed {y : ℝ≥0∞} (hE : E.Good ans) (le : τ ≤ y) (f μ) :
    t.wp ((delayed E time τ).price y) y f μ ≤ (t.subst (delay time)).wp (E.price y) y f μ := by
  rw [wp_subst]
  refine wp_mono_fn_apply (ans := ans) (.of_apply ?_) le_rfl ?_ μ
  · rintro (q | q) f g c h μ
    · exact (hE.price y).le_apply _ f g c h μ
    · simp only [delay, wp_after_apply]
      exact (add_le_add_right ((hE.price y).le_apply _ f g c h μ) _).trans_eq (add_left_comm ..)
  · rintro (q | q) - f μ
    · exact le_rfl
    · simp only [delay, wp_after_apply]
      calc y + (τ * time q.1 + E (.inr q) f μ) = time q.1 * τ + (y + E (.inr q) f μ) := by ring
        _ ≤ (time q.1 + 1) * y + (y + E (.inr q) f μ) := by gcongr; exact le_self_add

end

/-- What it costs to read the program and the number of words of its input. -/
private theorem told_le {α : Type} [Enc α] (P : Prog Machine.Names Empty) (x : α) :
    P.length + ([(wordsOf x).length].map Prog.wt).sum ≤ (P.length + 1) * (bitSize x + 1) := by
  have input := wt_length_wordsOf_le x
  change _ + (_ + 0) ≤ _
  nlinarith [Nat.zero_le (P.length * bitSize x)]

/-- With two steps for each of `z` steps for each event. -/
private theorem time_le {α : Type} [Enc α] {P : Prog Machine.Names Empty} (x : α) {z k : ℕ}
    (steps : P.length + 2 * z + 1 ≤ k) (n : ℕ) :
    P.length + ([(wordsOf x).length].map Prog.wt).sum + 2 * (z * (bitSize x + 1 + n)) ≤ k * (bitSize x + 1 + n) :=
  calc _ ≤ (P.length + 1) * (bitSize x + 1 + n) + 2 * (z * (bitSize x + 1 + n)) :=
        Nat.add_le_add_right ((told_le ..).trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))) _
    _ = (P.length + 2 * z + 1) * (bitSize x + 1 + n) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ steps

section Chasing

variable {Ω γ : Type} {ar : Arity Ω Empty} {on : Transcript ar → Prop} {t : Comp ar.qsig γ}

variable (on) in
/-- The worst answer among those that keep the exchanges `on`; acts on qubits are not valued. -/
@[expose] noncomputable def chasing : FnT (effSig ar.qsig) (Transcript ar)
  | ⟨.call o, q⟩, f, x => ⨆ (a) (_ : on (⟨o, q, a⟩ :: x)), f a (⟨o, q, a⟩ :: x)
  | _, _, _ => ⊤

theorem good_chasing : (chasing on).Good ⊤ := .of_apply fun ⟨e, q⟩ f g c le x => by
  cases e
  case call o =>
    refine iSup₂_le fun a h => (le a trivial _).trans (add_le_add_right ?_ _)
    exact le_iSup₂_of_le a h le_rfl
  all_goals exact le_top.trans_eq (add_top _).symm

/-- A branch whose exchanges stay `on` counts. -/
private theorem le_val_chasing {O R B x b f} (hb : b ∈ Comp.branches O R t B x) (toward : ∀ tr, tr <:+ b.2.2 → on tr) :
    f b.1 b.2.2 ≤ val (chasing on) t f x := by
  induction t generalizing B x with
  | done => cases List.mem_singleton.1 hb; rfl
  | ask e q k ih =>
    cases e
    case call o => exact le_iSup₂_of_le (O o x q) (toward _ (Comp.suffix_of_mem_branches hb)) (ih _ hb)
    all_goals exact le_top

/-- As `chasing` toward `goal`; nothing is claimed once these exchanges are complete. -/
private noncomputable def barring (goal : Transcript ar) : FnT (effSig ar.qsig) (Transcript ar) :=
  fun q f => chasing (· <:+ goal) q fun a x => ⨅ _ : x ≠ goal, f a x

private theorem good_barring {goal : Transcript ar} : (barring goal).Good ⊤ :=
  .of_apply fun q _ _ c le => good_chasing.le_apply q _ _ c fun a _ x => by
    simpa only [ENNReal.add_iInf] using iInf_mono fun _ => le a trivial x

/-- A branch that completes the exchanges is worth infinity. -/
private theorem val_barring {O R B x b f} (hb : b ∈ Comp.branches O R t B x) (before : x ≠ b.2.2) :
    val (barring b.2.2) t f x = ⊤ := by
  induction t generalizing B x with
  | done => cases List.mem_singleton.1 hb; exact (before rfl).elim
  | ask e q k ih =>
    cases e
    case call o =>
      exact top_le_iff.1
        (le_iSup₂_of_le (O o x q) (Comp.suffix_of_mem_branches hb) (le_iInf fun later => (ih _ hb later).ge))
    all_goals rfl

/-- What holds at all ends that are possible holds with probability one. -/
private theorem one_le_val_logged {K : OracleLaw ar} {F g : γ → Transcript ar → ℝ≥0∞} {c : ℝ≥0∞} {x}
    (possible : ∀ tr, K.chance tr ≠ 0 → on tr) (now : K.chance x ≠ 0)
    (h : ∀ es a, t.Path es a → ∀ y, F a y < c → 1 ≤ g a y) (lt : val (chasing on) t F x < c) :
    1 ≤ val (logged K) t g x := by
  induction t generalizing x with
  | done a => exact h _ _ (.done a) x lt
  | ask e q k ih =>
    cases e
    case call o =>
      refine (K x o q).tsum_coe.ge.trans (ENNReal.tsum_le_tsum fun a => ?_)
      rcases eq_or_ne (K x o q a) 0 with zero | pos
      · exact zero.le.trans zero_le
      · have next : K.chance (⟨o, q, a⟩ :: x) ≠ 0 := mul_ne_zero now pos
        exact le_mul_of_one_le_right' (ih a next (fun _ _ path => h _ _ (.ask a path))
          (lt_of_le_of_lt (le_iSup₂_of_le a (possible _ next) le_rfl) lt))
    all_goals exact (not_top_lt lt).elim

end Chasing

/-- The value along the exchanges of a run bounds its time. -/
private theorem Priced.cost_le {P : Prog Machine.Names Empty} {ps input M F O on} {n T m : ℕ} {r}
    (h : Priced P ps input M (chasing on) 1 F [] n) (hr : r ∈ runsWith (ar := oracleAndCoin (64 * L)) P ps T input O m)
    (toward : ∀ tr, tr <:+ r.side → on tr) : r.cost ≤ P.length + (ps.map Prog.wt).sum + 2 * n := by
  obtain ⟨b, hb, tells⟩ := forall₂_mem_left (reports_runsWith _ nofun) hr
  have paid := (le_val_chasing hb (tells.side ▸ toward)).trans (h T)
  have steps : b.1.2.steps ≤ n := by exact_mod_cast ((one_mul _).ge.trans (le_self_add.trans le_pay)).trans paid
  exact (tells.cost_le price_askAr hb).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ steps) _)

/-- If the value is finite, no run completes the exchanges. -/
private theorem Priced.misses {α : Type} [Enc α] {P : Prog Machine.Names Empty} {x : α} {F M B goal}
    (h : Priced P [(wordsOf x).length] (wordsOf x) M (barring goal) 0 F [] B) (finite : B ≠ ⊤) :
    Misses (L := L) P x goal := by
  rintro T m O r hr rfl
  obtain ⟨b, hb, -, -, -, -, -, side⟩ := forall₂_mem_left (reports_runsWith _ nofun) hr
  by_contra some
  exact finite (top_le_iff.1 ((side ▸ val_barring hb (side ▸ Ne.symm some)).ge.trans (h T)))

/-- If the value along the exchanges of a run is finite, the run stays within its room. -/
private theorem Priced.housed {α : Type} [Enc α] {P : Prog Machine.Names Empty} {x : α} {F B on} {M S : ℕ}
    (h : Priced P [(wordsOf x).length] (wordsOf x) M (chasing on) 0 F [] B) (finite : B ≠ ⊤)
    (room : P.length + M ≤ S) : Housed (L := L) P x S on := fun T m O r hr toward => by
  obtain ⟨b, hb, tells⟩ := forall₂_mem_left (reports_runsWith _ nofun) hr
  have inside := (pay_lt (((le_val_chasing hb (tells.side ▸ toward)).trans (h T)).trans_lt finite.lt_top)).1
  exact tells.space.trans_le ((Nat.add_le_add_left (mod_cast inside) _).trans room)

/-- The value of the worst possible run bounds the time with probability one. -/
private theorem Priced.mean_eq_one {P : Prog Machine.Names Empty} {ps input M F} {n T m : ℕ} (hP : P.Classical)
    {on} (h : Priced P ps input M (chasing on) 1 F [] n) (possible : ∀ tr, κ.law.chance tr ≠ 0 → on tr)
    (hT : P.length + (ps.map Prog.wt).sum + 2 * n < T) :
    (κ.law.mean (m := m) P ps T input fun _ => 1) = 1 := by
  have all := all_ptree (Θ := (oracleAndCoin (64 * L)).qsig) (w := 0) (.root P 0 id 0 (.start ps input)) T
  have below : (n : ℝ≥0∞) < (n + 1 : ℕ) := by exact_mod_cast n.lt_succ_self
  have ended : 1 ≤ val (logged κ.law) (cutRun (oracleAndCoin (64 * L)) P ps 0 T input)
      (fun l _ => if l.1.isSome ∧ l.2.steps ≤ n then 1 else 0) [] := by
    refine one_le_val_logged possible one_ne_zero (fun es ⟨o, c⟩ path y lt => (ite_eq_left ?_).ge)
      ((h T).trans_lt below)
    have steps : c.steps ≤ n :=
      Nat.le_of_lt_succ (by exact_mod_cast (one_mul _).ge.trans_lt (le_self_add.trans_lt (pay_lt lt).2))
    obtain _ | D := o
    · exact absurd (all.path path rfl) (by dsimp only; omega)
    · exact ⟨rfl, steps⟩
  refine (mean_le fun _ => le_rfl).antisymm (ended.trans ?_)
  rw [OracleLaw.mean_eq_avg hP, avg_eq_val_cutRun fun _ _ _ _ => 1]
  refine (worth_eq_val_logged (classical_cutRun hP) _ [] (Quantum.Ket.zero 0)).ge.trans
    (val_drawn_mono_of_price fun es ⟨o, c⟩ path ν paid => ?_)
  beta_reduce
  split
  · next timely =>
    obtain ⟨D, rfl⟩ := Option.isSome_iff_exists.1 timely.1
    have calls := (weight_le_steps price_askAr _ _).path path
    have steps := timely.2
    have none : Tape.price ([] : Transcript (oracleAndCoin (64 * L))) = 0 := rfl
    refine (Option.elim_some ..).ge.trans' (ite_eq_left ?_).ge
    dsimp only at paid calls steps
    omega
  · exact zero_le

/-- The value of the worst run along `on` gives both clauses. -/
theorem timed {α : Type} [Enc α] {P : Prog Machine.Names Empty} {x : α} {z k n : ℕ} {M on F} (hP : P.Classical)
    (hk : P.length + 2 * z + 1 ≤ k)
    (h : Priced P [(wordsOf x).length] (wordsOf x) M (chasing on) 1 F []
      (z * (bitSize x + 1 + n) : ℕ)) : Timed (L := L) P x (k * (bitSize x + 1 + n)) on :=
  ⟨fun _ _ _ _ hr toward => (h.cost_le hr toward).trans (time_le x hk n),
    fun _ _ _ possible hT => h.mean_eq_one hP possible ((time_le x hk n).trans_lt hT)⟩

/-- The value of the runs under the kernel gives both clauses. -/
private theorem enacted {S : Interface} {α β : Type} [Enc α] [Enc β] {ans : AllowedAnswers S} {t : Alg S β}
    {E : FnT S _} {P : Prog Machine.Names Empty} {x : α} {z k M : ℕ} (hP : P.Classical) (hE : E.Good ans) (pos : 1 ≤ z)
    (hk : P.length + 2 * z + 1 ≤ k)
    (H : ∀ τ (f : β → _ → ℝ≥0∞), Priced P [(wordsOf x).length] (wordsOf x) M (logged κ.law) τ
      (fun l μ => said (f · μ) l) [] (z * τ * (bitSize x + 1) + t.wp (E.price (z * τ)) (z * τ) f [])) :
    Enacted P x κ E k t where
  mean τ f T m g hg := by
    have two : ((1 : ℕ) + 1) * τ ≤ 2 * τ := by norm_num
    have event : z * (2 * τ) ≤ k * τ := by
      rw [← mul_assoc]
      exact mul_le_mul_left (by norm_cast; omega) _
    have told := told_le P x
    have start : τ * (P.length + ([(wordsOf x).length].map Prog.wt).sum : ℕ) +
        z * (2 * τ) * (bitSize x + 1) ≤ k * τ * (bitSize x + 1) :=
      calc _ ≤ τ * ((P.length + 1) * (bitSize x + 1)) + z * (2 * τ) * (bitSize x + 1) :=
            add_le_add_left (mul_le_mul_right (by exact_mod_cast told) _) _
        _ = (P.length + 2 * z + 1 : ℕ) * τ * (bitSize x + 1) := by push_cast; ring
        _ ≤ _ := by gcongr
    refine OracleLaw.mean_le_avg.trans ((((H (2 * τ) f).to_drawn hP).avg_le_add price_askAr two (fun r l _ hl => ?_)
      T).trans ((add_assoc ..).ge.trans (add_le_add start (wp_price_mono_apply hE event []))))
    simp only [said, ENNReal.add_iInf]
    refine le_iInf₂ fun y ⟨u, e⟩ => hg r y fun j hj hj' => ?_
    rw [hl j hj (by rw [← e, List.length_append]; omega), ← e, List.getD_append _ _ _ _ hj']
  halts fin m := by
    have z₀ : (z : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have unit : z * ((z : ℝ≥0∞)⁻¹ * 1) = 1 := by rw [mul_one, ENNReal.mul_inv_cancel z₀ (by simp)]
    have slow := (H ((z : ℝ≥0∞)⁻¹ * 1) 0).anti (F := fun _ _ => (z : ℝ≥0∞)⁻¹ * 0) (good_logged κ.law) (by simp)
    rw [unit] at slow
    simp only [OracleLaw.mean_eq_avg hP]
    refine Priced.tendsto_avg_halts price_askAr (Priced.to_drawn hP (slow.scale (by simp) (by simpa using z₀))) ?_
    rw [inv_inv]
    finiteness

/-- With exchanges of `L` words and the given program `A` as a subroutine, `s` carries out `t` on `x`: `k` is the
polynomial factor, `S` bounds the memory of `t` and `N` the time and the memory of `A`. -/
structure Source.Conducts {α β G G' : Type} [Enc α] [Enc β] (s : Source) (A : CoinProgram) (x : α) {L : ℕ}
    (κ : AnswerLaw (64 * L)) (E : FnT (ghostSig G ⊞ guestSig G') (Transcript (oracleAndCoin (64 * L))))
    (ans : AllowedAnswers (ghostSig G ⊞ guestSig G')) (t : Alg (ghostSig G ⊞ guestSig G') β) (time : G' → ℕ)
    (k S N : ℕ) : Prop where
  enacted : Enacted (s.oracleWith A) x κ E (k * (A.length + 1)) (t.subst (delay time))
  timed : ∀ on (F : FnT _ _) (n : ℕ), (∀ q, ¬t.Asked ans (.inr q)) → F.Good ans →
    (∀ q f tr, following on q.2 f tr ≤ F (.inl q) f tr) → (∀ y : ℕ, t.wp (F.price y) y 0 [] ≤ y * n) →
    Timed (L := L) (s.oracleWith A) x (k * (A.length + 1) * (bitSize x + 1 + n)) on
  traced : let D := (ghostDisplay G (64 * L)).add (guestDisplay A G' L)
    Traced ⊤ (closed_both A G G' L) (s.loud (extOracle A.tame)) x t fun goal => D.along ans (Toward goal) (D.wrong ans)
  misses : ∀ goal (F : FnT _ _), (∀ q, ¬t.Asked ans (.inr q)) → F.Good ans →
    (∀ q f tr, barred goal q.2 f tr ≤ F (.inl q) f tr) → t.wp F 0 0 [] ≠ ⊤ → Misses (L := L) (s.oracleWith A) x goal
  housed : ∀ on (F : FnT _ _), (∀ q, ¬t.Asked ans (.inr q)) → F.Good ans →
    (∀ q f tr, following on q.2 f tr ≤ F (.inl q) f tr) → t.wp F 0 0 [] ≠ ⊤ →
    Housed (L := L) (s.oracleWith A) x (k * (2 * (S + bitSize x) + N + 3) + A.length + 3 * N) on
  obeys : let D := (ghostDisplay G (64 * L)).add (guestDisplay A G' L)
    ∀ fair, Obeys fair D ans (D.wrong ans) (s.oracleWith A) x t

/-- What `Conducts` says, for exchanges of one word and no subroutine. -/
structure Source.Consults {α β G : Type} [Enc α] [Enc β] (s : Source) (x : α) (ans : AllowedAnswers (ghostSig G))
    (t : Alg (ghostSig G) β) (k S : ℕ) : Prop where
  enacted : ∀ (κ : AnswerLaw (64 * 1)) (E : FnT _ _), E.Good ans →
    (∀ q f tr, Machine.bitFn κ q.2 f tr ≤ E q f tr) → Enacted s.oracle x κ E k t
  timed : ∀ on (n : ℕ), (∀ y : ℕ, t.wp ((keeping ans (following on)).price y) y 0 [] ≤ y * n) →
    Timed (L := 1) s.oracle x (k * (bitSize x + 1 + n)) on
  traced : let D := ghostDisplay G (64 * 1)
    Traced ⊤ (closed_ghostDisplay G (64 * 1)) (s.loud (extOracle (Prog.tame .nil))) x t
      fun goal => D.along ans (Toward goal) (D.wrong ans)
  misses : ∀ goal, t.wp (keeping ans (barred goal)) 0 0 [] ≠ ⊤ → Misses (L := 1) s.oracle x goal
  housed : ∀ on, t.wp (keeping ans (following on)) 0 0 [] ≠ ⊤ →
    Housed (L := 1) s.oracle x (k * (2 * (S + bitSize x) + 3)) on

end Tape

variable {ι : Type} {α β G G' : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i} {sz : ι → ℕ} {M : ι → ℕ∞}

variable (x sz M) in
/-- The program of `s` carries out the texts `t i` with every subroutine that answers their calls. -/
abbrev Tape.Source.Hosting (ans : ∀ i, AllowedAnswers (ghostSig (G i) ⊞ guestSig (G' i)))
    (t : ∀ i, Alg (ghostSig (G i) ⊞ guestSig (G' i)) (β i)) (w : ι → ℕ) (s : Tape.Source) (c : ℕ × ℕ) : Prop :=
  ∀ (A : CoinProgram) i (S N : ℕ) (time : G' i → ℕ) (κ : AnswerLaw (64 * w i)) (E : FnT _ _),
    E.Good (ans i) → (∀ q f tr, Machine.bitFn κ q.2 f tr ≤ E (.inl q) f tr) →
    (∀ q, (t i).Asked (ans i) (.inr q) → time q.1 ≤ N ∧ Hosts A (time q.1) N q.2 (E (.inr q))) → M i ≤ S →
    s.Conducts A (x i) κ E (ans i) (t i) time (Machine.roundsAt c (sz i)) S N

/-- The closing, for any code of the queries from which the calls can be made. -/
private theorem Big.exists_hosting {e : ∀ i, InterfaceCode (ghostSig (G i) ⊞ guestSig (G' i))}
    {ans : ∀ i, AllowedAnswers (ghostSig (G i) ⊞ guestSig (G' i))}
    {t : ∀ i, Alg (ghostSig (G i) ⊞ guestSig (G' i)) (β i)} (h : Big (bare sz) (fun i => [enc (x i)]) M ans t)
    {w : ι → ℕ} (hw : PBd (bare sz) w)
    (server : Server (bare sz) (fun i => (t i).Asked (ans i)) (fun i => bothAns (ans i)) fun i => bothServe (w i))
    (sized : ∀ i q, q.2.length ≤ ((e i).q (.inr q)).size) :
    ∃ᵈ (s : Tape.Source) (c : ℕ × ℕ), s.Hosting x sz M ans t w c := by
  obtain ⟨K, hK, asks⟩ := h.asks
  obtain ⟨s, c, H⟩ := h.exists_performs ((((PBd.const 128).mul hw).add hK).add (.const 68)) server
    fun _ q _ => sure_bothServe q
  refine ⟨s, c, fun A i S N time κ E hE le hosts hS => ?_⟩
  obtain ⟨ρ, z, room, one, round, short, hz, cells, H, shown⟩ :=
    H i _ _ (oracleOut A N (w i)) (extOracle A.tame) N lends_oracleOut S _ time_oracleOut (.inl hS)
  have len : (s.oracleWith A).length ≤ z + (10 + A.length) :=
    (s.length_prog (lends_oracleOut (N := N) (L := w i)).tame (by
      have := And.intro (length_extOracle A.tame) A.length_tame_le
      omega)).trans (Nat.add_le_add_right short _)
  have small q (o : (t i).Asked (ans i) (.inr q)) : q.2.length ≤ K i := (sized i q).trans (asks i _ o).1
  have steps : (s.oracleWith A).length + 2 * z + 1 ≤ Machine.roundsAt c (sz i) * (A.length + 1) :=
    calc _ ≤ 1 * A.length + 6 * z := by omega
      _ ≤ 6 * z * A.length + 6 * z := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
      _ = 6 * z * (A.length + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hz
  have displays {fair} := displays_oracle (fair := fair) fun q o =>
    have ⟨fast, ne, u, returns, _⟩ := hosts q o; ⟨small q o, ne, fast, u, returns⟩
  refine ⟨enacted (M := room) (s.classical_oracleWith A) hE (by omega) steps fun τ f => ?_,
    fun on F n alone hF below paid => timed (s.classical_oracleWith A) steps ((H _ _ 1 _ 0 [] good_chasing
      (worth_below (time := time) good_chasing hF (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) below
        fun q o => (alone q o).elim)).mono ?_),
      (shown ⊤ _).2.2 _ displays, fun goal F alone hF below finite => Priced.misses (H _ _ 0 _ 0 []
        good_barring (worth_below (time := time) good_barring hF (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) below
          fun q o => (alone q o).elim)) (by simpa [Fn.price_zero] using finite),
      fun on F alone hF below finite => Priced.housed (H _ _ 0 _ 0 [] good_chasing (worth_below (time := time)
        good_chasing hF (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) below fun q o => (alone q o).elim))
        (by simpa [Fn.price_zero] using finite) ?_,
    fun fair => (shown fair _).2.1 _ displays⟩
  · refine (H _ _ τ _ f [] (good_logged κ.law) (worth_oracle hE le fun q o => ⟨small q o, hosts q o⟩)).mono ?_
    exact add_le_add_right (wp_delayed hE (by rw [mul_comm]; gcongr) ..) _
  · rw [mul_one]
    exact (add_le_add_right (paid z) _).trans_eq (by push_cast; ring)
  · have digits := Nat.log2_le_self (S + (N + 1) + bitSize (x i))
    have factor : S + bitSize (x i) + (S + (N + 1) + bitSize (x i)).log2 + 1 ≤ 2 * (S + bitSize (x i)) + N + 2 := by
      omega
    have large := Nat.mul_le_mul_right (Machine.roundsAt c (sz i)) factor
    rw [mul_comm, Nat.succ_mul (2 * (S + bitSize (x i)) + N + 2)]
    omega

/-- Closing, with coins, an oracle and a given program `A` with coins as a subroutine, whose calls cost its time;
queries and answers have one word. -/
private theorem Big.exists_oracle_with {ans : ∀ i, AllowedAnswers (ghostSig (G i) ⊞ guestSig (G' i))}
    {t : ∀ i, Alg (ghostSig (G i) ⊞ guestSig (G' i)) (β i)} (h : Big (bare sz) (fun i => [enc (x i)]) M ans t) :
    ∃ᵈ (s : Tape.Source) (c : ℕ × ℕ), s.Hosting x sz M ans t (fun _ => 1) c :=
  h.exists_hosting (.const 1) (Server.add (.bit (.un_const 1) fun _ _ _ _ h => (And.left h).le)
    (.guest (.un_const 1) fun _ _ _ _ h => (And.left h).le)) fun _ q => (length_lt_leafCount q.2).le.trans le_add_self

/-- Closing, with coins and an oracle; queries and answers have one word. -/
theorem Big.exists_oracle {ans : ∀ i, AllowedAnswers (ghostSig (G i))} {t : ∀ i, Alg (ghostSig (G i)) (β i)}
    (h : Big (bare sz) (fun i => [enc (x i)]) M ans t) :
    ∃ᵈ (s : Tape.Source) (c : ℕ × ℕ), ∀ i (S : ℕ), M i ≤ S →
      s.Consults (x i) (ans i) (t i) (Machine.roundsAt c (sz i)) S := by
  obtain ⟨s, C, H⟩ := (Big.inl (D := fun _ => guestSig Empty)
    (ans := fun i => (ans i).add fun q => q.1.elim) h).exists_oracle_with
  refine ⟨s, C, fun i S hS => ?_⟩
  let lift (E : FnT (ghostSig (G i)) (Transcript (oracleAndCoin (64 * 1)))) :
    FnT (ghostSig (G i) ⊞ guestSig Empty) (Transcript (oracleAndCoin (64 * 1))) := Sum.rec E fun q => q.1.elim
  have good {E} (hE : E.Good (ans i)) : (lift E).Good ((ans i).add fun q => q.1.elim) :=
    ⟨Sum.rec hE.le fun q => q.1.elim⟩
  have run κ E (hE : E.Good (ans i)) le := H .nil i S 0 nofun κ (lift E) (good hE) le (fun q => q.1.elim) hS
  obtain ⟨-, time, traced, misses, housed, -⟩ :=
    run (fun _ _ => .pure 0) _ (good_keeping Machine.good_bitFn) (le_keeping Machine.good_bitFn)
  refine ⟨fun κ E hE le => ?_, fun on n paid => ?_, fun T goal fair f zero =>
    traced T goal fair f ((congrFun (wp_inl _) _).trans zero), fun goal finite => misses goal _ (fun q => q.1.elim)
      (good (good_keeping good_barred)) (le_keeping good_barred) ((congrFun (wp_inl _) _).trans_ne finite),
    fun on finite => housed on _ (fun q => q.1.elim) (good (good_keeping good_following)) (le_keeping good_following)
      ((congrFun (wp_inl _) _).trans_ne finite)⟩
  · have same τ f : ((t i).inl.subst (delay nofun)).wp ((lift E).price τ) τ f = (t i).wp (E.price τ) τ f :=
      (wp_subst ..).trans (wp_inl _)
    exact ⟨fun τ f => by simpa only [same, Source.oracle, Prog.length, zero_add, mul_one] using
      (run κ E hE le).enacted.mean τ f,
      fun fin => (run κ E hE le).enacted.halts (same .. ▸ fin)⟩
  · simpa only [Source.oracle, Prog.length, zero_add, mul_one] using time on _ n (fun q => q.1.elim)
      (good (good_keeping good_following)) (le_keeping good_following) fun y =>
        (congrFun (wp_inl _) _).trans_le (paid y)

end QL

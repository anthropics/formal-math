/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Long
import QL.Machine.Recorded.TraceSide
import QL.Close.Words.Shapes
import QL.Run.Long.Library.Beads.Sort
import QL.Run.Long.Rules.Shared
import QL.Data.Basic.Prefix
public import QL.Text.Alg.Cost.Refund

/-! # From programs with stacks to the trusted machine: a talk with an oracle, one word at a time

The program is told the length of its input only. What an answer may be depends on the answers that precede it; the
text names what matters of these by a label, which stands beside the query and which the program does not compute. -/

public section

open scoped ENNReal

namespace QL

open Alg Tape Crypto

/-! ## What is known at a call -/

section
variable {S S' : Interface} {G α : Type} (ok : S.Query → G → Prop) (next : G → ∀ q, S.Answer q → G)

/-- The calls change a state `g` by `next`. Whatever the answers are, each call is `ok` in its state, and `P` holds of
the output and the last state. -/
@[expose] def Alg.Tells : {α : Type} → Alg S α → G → (α → G → Prop) → Prop
  | _, pure a, g, P => P a g
  | _, note _, g, P => P () g
  | _, ask q, g, P => ok q g ∧ ∀ a, P a (next g q a)
  | _, bind t k, g, P => t.Tells g fun a g' => (k a).Tells g' P
  | _, loop b s, g, P => ∃ J : _ → G → Prop, J s g ∧ ∀ s g, J s g → (b s).Tells g fun r g' => r.elim (J · g') (P · g')

variable {ok next} {t : Alg S α} {g : G} {P P' : α → G → Prop}

theorem Alg.Tells.mono (h : t.Tells ok next g P) (le : ∀ a g, P a g → P' a g) : t.Tells ok next g P' := by
  induction t generalizing g with
  | pure | note => exact le _ _ h
  | ask q => exact ⟨h.1, fun a => le _ _ (h.2 a)⟩
  | bind t k ih ih' => exact ih h fun a _ rest => ih' a rest le
  | loop b s ih =>
    obtain ⟨J, start, round⟩ := h
    refine ⟨J, start, fun s g now => ih s (round s g now) ?_⟩
    rintro (_ | a) g
    exacts [id, le a g]

theorem Alg.Tells.and {ok' : S.Query → G → Prop} (h : t.Tells ok next g P) (h' : t.Tells ok' next g P') :
    t.Tells (fun q g => ok q g ∧ ok' q g) next g fun a g => P a g ∧ P' a g := by
  induction t generalizing g with
  | pure | note => exact ⟨h, h'⟩
  | ask q => exact ⟨⟨h.1, h'.1⟩, fun a => ⟨h.2 a, h'.2 a⟩⟩
  | bind t k ih ih' => exact (ih h h').mono fun a _ rest => ih' a rest.1 rest.2
  | loop b s ih =>
    obtain ⟨J, start, round⟩ := h
    obtain ⟨J', start', round'⟩ := h'
    refine ⟨fun s g => J s g ∧ J' s g, ⟨start, start'⟩, fun s g now =>
      (ih s (round s g now.1) (round' s g now.2)).mono ?_⟩
    rintro (_ | _) _ <;> exact id

/-- The texts that carry out the calls keep `J`. -/
theorem Alg.Tells.subst_keeps {ok' : S'.Query → G → Prop} {next'} {J : G → Prop} {h : ∀ q, Alg S' (S.Answer q)}
    (calls : ∀ q g, J g → (h q).Tells ok' next' g fun _ => J) (start : J g) :
    (t.subst h).Tells ok' next' g fun _ => J := by
  induction t generalizing g with
  | pure | note => exact start
  | ask q => exact calls q g start
  | bind t k ih ih' => exact (ih start).mono fun a _ => ih' a
  | loop b s ih => exact ⟨fun _ => J, start, fun s g now => (ih s now).mono (by rintro (_ | _) _ <;> exact id)⟩

/-- Calls that keep `J` and are always `ok`. -/
theorem Alg.Tells.of_keeps {J : G → Prop} (calls : ∀ q g, J g → ok q g ∧ ∀ a, J (next g q a)) (start : J g) :
    t.Tells ok next g fun _ => J := subst_ask t ▸ Tells.subst_keeps (h := ask) calls start

/-- Calls that leave the state as it is. -/
theorem Alg.Tells.still : t.Tells ⊤ (fun g _ _ => g) g fun _ => (· = g) :=
  .of_keeps (fun _ _ e => ⟨trivial, fun _ => e⟩) rfl

/-- Two valuations whose states are related, by a relation that depends on `g`. -/
theorem Alg.Tells.wp_le {ω ω' : Type} {_ : Marking (ω → ℝ≥0∞)} {_ : Marking (ω' → ℝ≥0∞)} {E : FnT S ω} {E' : FnT S ω'}
    {ans ans' : AllowedAnswers S} {τ τ' : ℝ≥0∞} (R : G → ω → ω' → Prop) (hE : E'.Good ans') (hτ : τ ≤ τ')
    (notes : ∀ v g μ ν (f : ω → ℝ≥0∞) (f' : ω' → ℝ≥0∞), R g μ ν → (∀ μ ν, R g μ ν → f μ ≤ f' ν) →
      Marking.mark v f μ ≤ Marking.mark v f' ν)
    (calls : ∀ q, t.Asked ans q → ∀ g μ ν f f', R g μ ν → ok q g →
      (∀ a, ans q a → ∀ μ ν, R (next g q a) μ ν → f a μ ≤ f' a ν) → E q f μ ≤ E' q f' ν)
    (run : t.Tells ok next g P) {f f'} (ends : ∀ a, t.Out ans a → ∀ g μ ν, P a g → R g μ ν → f a μ ≤ f' a ν) {μ ν}
    (start : R g μ ν) : t.wp E τ f μ ≤ t.wp E' τ' f' ν := by
  induction t generalizing g μ ν with
  | pure a => exact ends a rfl _ _ _ run start
  | note v => exact notes v g μ ν _ _ start fun _ _ => ends () rfl _ _ _ run
  | ask q => exact calls q rfl g μ ν _ _ start run.1 fun a o _ _ => ends a o _ _ _ (run.2 a)
  | bind t k ih ih' =>
    exact ih (fun q o => calls q (.inl o)) run (fun a o _ _ _ rest => ih' a (fun q o' => calls q (.inr ⟨a, o, o'⟩)) rest
      fun y o' => ends y ⟨a, o, o'⟩) start
  | loop b s ih =>
    obtain ⟨J, first, round⟩ := run
    let X s' μ := ⨅ (_ : Reach ans b s s') (g) (ν) (_ : J s' g ∧ R g μ ν), (loop b s').wp E' τ' f' ν
    have below {s' μ g ν} (r : Reach ans b s s') (now : J s' g) (rel : R g μ ν) :
        X s' μ ≤ (loop b s').wp E' τ' f' ν := iInf₂_le_of_le r g (iInf₂_le ν ⟨now, rel⟩)
    refine (wp_loop_le_apply X (fun s' μ => le_iInf₂ fun r g => le_iInf₂ fun ν ⟨now, rel⟩ => ?_) s μ).trans
      (below .refl first start)
    refine (add_le_add hτ (ih s' (fun q o => calls q ⟨s', r, o⟩) (round s' g now) ?_ rel)).trans
      (le_wp_loop_apply hE b f' s' ν)
    rintro (s'' | a) o g μ ν
    exacts [below (r.tail o), ends a ⟨s', r, o⟩ g μ ν]

end

namespace Common

/-- A query with a label. -/
structure Labeled (Λ I : Type) : Type where
  label : Λ
  query : I

/-- The label is not written. -/
instance {Λ I : Type} [Enc I] : Enc (Labeled Λ I) := ⟨fun y => enc y.query⟩

section
variable {Λ I : Type} {O : I → Type}

/-- Coins, and an oracle whose queries have labels. -/
abbrev Talk (Λ I : Type) (O : I → Type) : Interface := Ask (Labeled Λ I) fun y => O y.query

/-- The label is dropped. -/
@[expose] def unlabel : ∀ q : (Talk Λ I O).Query, Alg (Ask I O) ((Talk Λ I O).Answer q)
  | .inl n => toss n
  | .inr y => query y.query

/-- Queries and what was read of their answers, the latest first. -/
abbrev Heard (I : Type) (O : I → Type) : Type := List (Σ x, Option (O x))

/-- The list after a call. -/
@[expose] def Heard.after (l : Heard I O) : ∀ q : (Talk Λ I O).Query, (Talk Λ I O).Answer q → Heard I O
  | .inl _, _ => l
  | .inr y, o => ⟨y.query, o⟩ :: l

/-- The label of each query of `t` is that of the list of the exchanges that precede it. -/
@[expose] def Labels {γ : Type} (label : Heard I O → I → Λ) (t : Alg (Talk Λ I O) γ) : Prop :=
  t.Tells (Sum.elim ⊤ fun y l => y.label = label l y.query) Heard.after [] ⊤

private theorem tells_always {γ : Type} {t : Alg (Talk Λ I O) γ} : t.Tells (Sum.elim ⊤ fun _ => ⊤) Heard.after [] ⊤ :=
  Tells.of_keeps (J := ⊤) (by rintro (_ | _) _ _ <;> exact ⟨trivial, fun _ => trivial⟩) trivial

/-- After the exchanges `l` the answer to `x` has the law `F l x`. -/
@[expose] noncomputable def Heard.step (F : Heard I O → ∀ x, PMF (Option (O x))) (l : Heard I O) (x : I) :
    PMF (Option (O x) × Heard I O) := (F l x).map fun o => (o, ⟨x, o⟩ :: l)

variable [Enc I] [∀ x, Enc (O x)]

/-- The words in `log` hold the queries and answers `l`. -/
@[expose] def Hears (log : List (BitVec 64 × BitVec 64)) (l : Heard I O) : Prop :=
  List.Forall₂ (fun e p => IsQuery e.1 p.1 ∧ ∀ y, p.2 = some y ↔ Holds e.2 y ∧ leafCount y ≤ 32) log l

/-- Each answer in `log` lies in `ans`. -/
@[expose] def KeepsTo (ans : AllowedAnswers (Talk Λ I O)) (label : Heard I O → I → Λ)
    (log : List (BitVec 64 × BitVec 64)) :
    Prop :=
  ∀ log' x o l, log' <:+ log → Hears log' (⟨x, o⟩ :: l) → ans (.inr ⟨label l x, x⟩) o

end

section
variable {α γ Λ I : Type} {O : I → Type} [Enc α] [Enc γ] [Enc I] [∀ x, Enc (O x)] [∀ x, Dec (O x)]

/-- The value of a call that is carried out on single words, with the oracle `K`. -/
@[expose] noncomputable def callFn (K : AnswerLaw 64) : FnT (Ask I O) (Transcript (oracleAndCoin 64)) :=
  fun q => (inWords (fun _ => 32) q).wp (Machine.bitFn K) 0

theorem good_callFn {K : AnswerLaw 64} : (callFn (O := O) K).Good ⊤ := (Machine.good_bitFn.subst _).top

/-- The program `P`, given `x`, carries out the text `t`; with answers in `ans b`, an event of the text costs time
polynomial in `u b` and `b`. -/
structure BitwiseOracleProgram.Plays (P : BitwiseOracleProgram) (u : ℕ → ℕ) (x : α)
    (ans : ℕ → AllowedAnswers (Talk Λ I O)) (label : Heard I O → I → Λ)
    (t : Alg (Talk Λ I O) γ) : Prop where
  executes : ∀ (Z : Transcript (oracleAndCoin (64 * 1)) → Prop) m,
    (∀ goal, ¬Z goal →
      ∃ b, KeepsTo (ans b) label (Transcript.base (goal.reverse : Transcript (oracleAndCoin 64))).log) →
    QL.Executes (oracleAndCoin (64 * 1)) ⊤ [(wordsOf x).length] (wordsOf x) P.prog
      (((t.subst unlabel).Shown (askDisplay (fun _ => 32) _)).unless Z) (m := m)
      fun r o => ∀ y ∈ o, bitSize y < m → Says r y
  mean : ∀ b (K : AnswerLaw (64 * 1)), (∀ tr, K.law.chance tr ≠ 0 → KeepsTo (ans b) label tr.base.log) →
    ∀ (f : γ → _ → ℝ≥0∞) T m (g : RunOutcome (oracleAndCoin (64 * 1)) m → ℝ≥0∞),
      (∀ r y, t.Out (ans b) y → Machine.Agrees (true :: bitsOf y) r.out → g r ≤ f y r.side) →
      K.law.mean P.prog [(wordsOf x).length] T (wordsOf x) g ≤
        ((t.subst unlabel).subst (inWords fun _ => 32)).wp (Machine.bitFn K) 0 f []
  vegas : ∀ b (K : AnswerLaw (64 * 1)), (∀ tr, K.law.chance tr ≠ 0 → KeepsTo (ans b) label tr.base.log) →
    ∀ N : ℝ≥0∞, N ≠ ⊤ → (∀ z, (t.subst unlabel).wp ((callFn K).price z) z 0 [] ≤ z * N) →
      K.law.LasVegas P.prog [(wordsOf x).length] (wordsOf x) ((N + 1) * (bitSize x + u b + b + 2) ^ P.timeExponent)
  paced : ∀ b T m 𝒪, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * 1)) P.prog [(wordsOf x).length] T (wordsOf x) 𝒪 m,
    KeepsTo (ans b) label r.side.base.log → ∀ cnt (R : ℕ), (∀ n, cnt (.inl n) → n ≠ 0) →
      (∀ τ : ℝ≥0∞, t.wp ((refund (ans b) cnt (R * τ)).price τ) τ 0 ≤ R * τ) →
        r.cost ≤ (r.side.length + 1) * (R + 1) * (bitSize x + u b + b + 2) ^ P.timeExponent
  begun : ∀ b T m 𝒪, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * 1)) P.prog [(wordsOf x).length] T (wordsOf x) 𝒪 m,
    KeepsTo (ans b) label r.side.base.log → ∃ l, (t.subst unlabel).Shown (askDisplay (fun _ => 32) _) l none ∧
      Machine.exchanges (l.map (·.1)) = r.side.reverse
  housed : ∀ b T m 𝒪, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * 1)) P.prog [(wordsOf x).length] T (wordsOf x) 𝒪 m,
    KeepsTo (ans b) label r.side.base.log → r.space ≤ 2 * (bitSize x + u b + b + 2) ^ P.timeExponent
  finds : ∀ b (K : AnswerLaw (64 * 1)) (keep : Heard I O → ∀ y, O y → Bool) (F : Heard I O → ∀ y, PMF (Option (O y))),
    (∀ tr l q y, Hears tr.base.log l → IsQuery q y →
      (K tr q).map (fun a => (readUp 32 (bitList a)).filter (keep l y)) = F l y) →
    (∀ l y, ∀ o ∈ (F l y).support, ans b (.inr ⟨label l y, y⟩) o) →
    (t.subst unlabel).wp ((logFn fun l => Heard.step F l).price 1) 1 0 [] ≠ ⊤ →
    ∀ (good : γ → Prop) m, t.Sure (ans b) (bitSize · < m) →
      1 ≤ (⨆ T, K.law.prob (m := m) P.prog [(wordsOf x).length] T (wordsOf x) fun r => ∃ y, good y ∧ Says r.out y) +
        (t.subst unlabel).wp (logFn fun l => Heard.step F l) 0
          (fun y l => ⨆ _ : ¬(good y ∧ ∀ e ∈ l, e.2 ≠ none), 1) []

/-- Moreover, the answers in `ans b` cost time polynomial in `u b` and `b`, for the run and `d` times for each query. -/
structure BitwiseOracleProgram.Talks (P : BitwiseOracleProgram) (u : ℕ → ℕ) (x : α)
    (ans : ℕ → AllowedAnswers (Talk Λ I O)) (label : Heard I O → I → Λ)
    (d : ℕ) (t : Alg (Talk Λ I O) γ) : Prop extends P.Plays u x ans label t where
  stops : ∀ b T m 𝒪, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * 1)) P.prog [(wordsOf x).length] T (wordsOf x) 𝒪 m,
    KeepsTo (ans b) label r.side.base.log → ∀ (going : Heard I O → Prop) Q,
      t.Tells (Sum.elim ⊤ fun _ => going) Heard.after [] ⊤ →
      (∀ log l, log <:+ r.side.base.log → Hears log l → going l → log.length < Q) →
        r.cost ≤ (d * Q + 1) * (bitSize x + u b + b + 2) ^ P.timeExponent
  timed : ∀ b on, (∀ tr, on tr → KeepsTo (ans b) label tr.base.log) → d = 0 →
    Timed (L := 1) P.prog x ((bitSize x + u b + b + 2) ^ P.timeExponent) on

end

/-! ## The text on words -/

section
variable {α γ Λ I : Type} {O : I → Type} [Enc α] [Enc γ] [Enc I] [∀ x, Enc (O x)] [∀ x, Dec (O x)]
  {ans : AllowedAnswers (Talk Λ I O)} {label : Heard I O → I → Λ} {t : Alg (Talk Λ I O) γ}

/-- Calls on words; beside a query stands the query with its label. -/
private abbrev Spoken (Λ I : Type) : Interface := ghostSig (Option (Labeled Λ I))

/-- The same call, with `y` beside it. -/
private def withLabel (y : Option (Labeled Λ I)) (c : bitSig.Query) : Alg (Spoken Λ I) (List Bool) :=
  .ask (S := Spoken Λ I) (y, c)

/-- A call is carried out on words. -/
private def spell (q : (Talk Λ I O).Query) : Alg (Spoken Λ I) ((Talk Λ I O).Answer q) :=
  (inWords (fun _ => 32) q).subst (withLabel q.getRight?)

/-- Words from which an answer in `ans` is read. -/
private def spoken (ans : AllowedAnswers (Talk Λ I O)) : AllowedAnswers (Spoken Λ I) := fun q l =>
  bitAns (W := 64) ⊤ q.2 l ∧ ∀ y ∈ q.1, ans (.inr y) (readUp 32 l)

private theorem sure_spell (coins : ∀ n a, ans (.inl n) a) : ∀ q, (spell q).Sure (spoken ans) (ans q)
  | .inl n => fun a _ => coins n a
  | .inr y => by rintro _ ⟨l, allowed, rfl⟩; exact allowed.2 y rfl

private theorem asks_spell {n : ℕ} {ans' : AllowedAnswers (Spoken Λ I)} :
    (spell (O := O) (.inl n)).Asks ans' (· = (none, none)) :=
  .subst (ans := ⊤) (fun _ _ _ => trivial) asks_flips fun _ e => .ask (e ▸ rfl)

private theorem Hears.cons {log} {l : Heard I O} (h : Hears log l) {y : I} (narrow : leafCount y ≤ 32) (a : BitVec 64) :
    Hears ((word 64 (enc y).prefixCode, a) :: log) (⟨y, readUp 32 (bitList a)⟩ :: l) :=
  List.Forall₂.cons ⟨isQuery_word (by omega), fun _ => readUp_eq_some⟩ h

omit [∀ x, Dec (O x)] in
private theorem KeepsTo.head {log} (keeps : KeepsTo ans label log) {q : Labeled Λ I} {o l}
    (named : q.label = label l q.query) (heard : Hears log (⟨q.query, o⟩ :: l)) : ans (.inr q) o := by
  obtain ⟨_, q⟩ := q
  obtain rfl : _ = label l q := named
  exact keeps _ _ _ _ List.suffix_rfl heard

omit [∀ x, Dec (O x)] in
theorem KeepsTo.mono {log log'} (keeps : KeepsTo ans label log) (le : log' <:+ log) : KeepsTo ans label log' :=
  fun _ _ _ _ earlier => keeps _ _ _ _ (earlier.trans le)

private theorem spoken_word {q : Labeled Λ I} {a : BitVec 64} (allowed : ans (.inr q) (readUp 32 (bitList a))) :
    spoken ans (some q, some (enc q).prefixCode) (bitList a) :=
  ⟨⟨a, rfl, trivial⟩, fun _ e => Option.some.inj e ▸ allowed⟩

/-- The coins take at most `F` events; they are tossed in states with `J`. -/
private theorem wp_spell_coins {V : FnT bitSig (Transcript (oracleAndCoin 64))} (hV : V.Good ⊤) {L : Laws bitSig}
    {J : Transcript (oracleAndCoin 64) → Prop}
    (coin : ∀ f g tr, J tr → (∀ a : Word, J (⟨none, (0 : BitVec 0), a⟩ :: tr) →
      f (bitList a) (⟨none, (0 : BitVec 0), a⟩ :: tr) ≤ g (bitList a)) → V none f tr ≤ L.fn 0 none g)
    {n F : ℕ} (few : (spell (O := O) (.inl n)).events (.on (spoken ans)) ≤ F) (y : ℝ≥0∞) {f g tr} (start : J tr)
    (le : ∀ a tr, J tr → f a tr ≤ g a) :
    (spell (O := O) (.inl n)).wp ((keeping (spoken ans) V).price y) y f tr ≤ y * F + (flips n).wp (L.fn 0) 0 g := by
  refine (wp_price_le_add (good_keeping hV) few ..).trans (add_le_add_right ?_ _)
  rw [Fn.price_zero, spell, wp_subst]
  refine wp_le_of_inv J (L.good_top 0) (fun q o f tr now => ?_) (fun a _ => le a) start
  obtain rfl : q = none := asks_flips q o
  refine coin _ _ _ now fun a next => (iInf_le _ ⟨List.length_ofFn, nofun⟩).trans ?_
  exact le_iSup₂_of_le (f := fun tr (_ : J tr) => f (bitList a) tr) _ next le_rfl

/-! ### The time of a run -/

section
variable {S : Interface} {β : Type} {ans : AllowedAnswers S} {p : S.Query → ℝ≥0∞}

variable (ans p) in
/-- The worst answer in `ans`; the call `q` takes `p q` from the state, which must hold so much. -/
private noncomputable def counting : FnT S ℝ≥0∞ := fun q f n => ⨆ _ : p q ≤ n, (Laws.on ans).fn 0 q (f · (n - p q))

private theorem good_counting : (counting ans p).Good ans := .of_apply fun _ _ _ c le _ => iSup_le fun paid =>
  ((good_on ans 0).le _ _ _ c fun a ha => le a ha _).trans (add_le_add_right (by exact le_iSup_of_le paid le_rfl) _)

/-- The calls that may come pay in advance. -/
private theorem wp_counting_le {t : Alg S β} {c z : ℝ≥0∞} (n : ℝ≥0∞) :
    t.wp ((counting ans p).price z) z 0 n ≤ c * n + t.wp ((Fn.paying ans (c • p)).price z) z 0 := by
  refine wp_le_map (φ := fun x n => c * n + x) good_unpaid (fun _ _ le _ => add_le_add_right le _)
    (fun _ _ => (add_left_comm ..).le) (fun q _ f g le n => ?_) (fun _ _ _ => zero_le) n
  refine (add_le_add_right (iSup_le fun paid => ?_) z).trans (add_left_comm ..).le
  refine ((good_on ans 0).le _ _ g _ fun a ha => le a ha _).trans ?_
  conv_rhs => rw [← tsub_add_cancel_of_le paid, mul_add, add_assoc, add_comm (c * p q)]
  exact add_le_add_right le_tsub_add _

end

omit [Enc γ] in
/-- Along exchanges that keep to `ans` and after which the text goes on at most `Q` times, each query pays for the
events that the text does not pay for. -/
private theorem wp_counted (labels : Labels label t) (narrow : ∀ y : I, leafCount y ≤ 32)
    (coins : ∀ n a, ans (.inl n) a) {F c E y : ℕ} {Q : ℝ≥0∞}
    (few : ∀ q, t.Asked ans q → (spell q).events (.on (spoken ans)) ≤ F)
    (net : t.unpaid ans ((c : ℝ≥0∞) • queryPrice) ≤ E) {on : Transcript (oracleAndCoin 64) → Prop}
    (keeps : ∀ tr, on tr → KeepsTo ans label tr.base.log) {going : Heard I O → Prop}
    (asks : t.Tells (Sum.elim ⊤ fun _ => going) Heard.after [] ⊤)
    (ends : ∀ tr q a l, on (⟨some none, q, a⟩ :: tr) → Hears (Transcript.base tr).log l → going l →
      (Transcript.base tr).log.length + 1 ≤ Q) :
    (t.subst spell).wp ((keeping (spoken ans) (following on)).price y) y 0 [] ≤
      y * ((F + 1) * E + (F + 1) * c * Q) := by
  let z : ℝ≥0∞ := y * (F + 1)
  have more : y ≤ z := le_mul_of_one_le_right' le_add_self
  have paid : t.wp ((counting ans queryPrice).price z) z 0 Q ≤ y * ((F + 1) * E + (F + 1) * c * Q) := by
    have scaled := (wp_unpaid_scaled (y := z) (by finiteness)).trans (mul_le_mul_right net _)
    rw [smul_smul] at scaled
    exact (wp_counting_le Q).trans ((add_le_add_right scaled _).trans_eq (by ring))
  let J (l : Heard I O) (n : ℝ≥0∞) (tr : Transcript (oracleAndCoin 64)) :=
    Hears tr.base.log l ∧ Q ≤ tr.base.log.length + n
  rw [wp_subst]
  refine ((labels.and asks).wp_le (ans := ans) (fun l tr n => J l n tr) (good_counting.price z) more
    (fun _ _ _ _ _ _ now le => le _ _ now) ?_ (fun _ _ _ _ _ _ _ => le_rfl) (μ := []) ⟨.nil, le_add_self⟩).trans paid
  rintro (k | q) asked l tr n f g now ⟨named, goes⟩ le
  · refine (wp_spell_coins good_following (L := .on (bitAns (W := 64) ⊤)) (J := J l n)
      (fun f g tr now le => iSup₂_le fun a _ => (le a now).trans
        (le_add_self.trans (Laws.le_fn_on (f := g) List.length_ofFn))) (few _ asked) y (g := (g · n)) now
      fun a tr => le a (coins k a) tr n).trans (add_le_add (mul_le_mul_right le_self_add _) ?_)
    exact wp_le_const fun a _ => le_iSup_of_le zero_le ((congrArg (g a) (tsub_zero n)).ge.trans
      (le_add_self.trans (Laws.le_fn_on (f := (g · (n - 0))) (coins k a))))
  · refine add_le_add more (iSup₂_le fun a next => ?_)
    have left : 1 ≤ n := (ENNReal.add_le_add_iff_left (by finiteness)).1 ((ends _ _ _ l next now.1 goes).trans now.2)
    have heard := now.1.cons (narrow q.query) a
    have allowed := (keeps _ next).head named heard
    refine (iInf_le _ (spoken_word allowed)).trans ((le _ allowed _ (n - 1) ?_).trans
      (le_iSup_of_le left (le_add_self.trans (Laws.le_fn_on (f := (g · (n - 1))) allowed))))
    refine ⟨heard, now.2.trans_eq ?_⟩
    change _ = ((Transcript.base tr).log.length + 1 : ℕ) + (n - 1)
    rw [Nat.cast_succ, add_assoc, add_tsub_cancel_of_le left]

/-! ### Runs that need not have halted -/

section
variable {G β : Type} {goal : Transcript (oracleAndCoin 64)}

/-- As `V`; an answer outside `ans` does not count. -/
private noncomputable def meeting (ans : AllowedAnswers (ghostSig G)) (V : FnT bitSig (Transcript (oracleAndCoin 64))) :
    FnT (ghostSig G) (Transcript (oracleAndCoin 64)) := fun q f => V q.2 fun l tr => ⨆ _ : ans q l, f l tr

private theorem good_meeting {ans : AllowedAnswers (ghostSig G)} {V} (hV : V.Good ⊤) : (meeting ans V).Good ans :=
  .of_apply fun q _ _ c le => hV.le_apply q.2 _ _ c fun l _ tr => iSup_le fun allowed =>
    (le l allowed tr).trans (add_le_add_right (by exact le_iSup_of_le allowed le_rfl) _)

omit [Enc γ] in
/-- Toward exchanges that keep to `ans` no other answer occurs. Here `w` is applied to the value of what follows. -/
private theorem wp_meeting (labels : Labels label t) (narrow : ∀ y : I, leafCount y ≤ 32)
    (keeps : KeepsTo ans label goal.base.log) {w : Transcript (oracleAndCoin 64) → ℝ≥0∞ → ℝ≥0∞}
    (mono : ∀ tr, Monotone (w tr)) {V} (hV : V.Good ⊤)
    (toward : ∀ q f, V q f = following (· <:+ goal) q fun l tr => w tr (f l tr)) (y : ℝ≥0∞) :
    (t.subst spell).wp ((keeping (spoken ans) V).price y) y 0 [] ≤
      (t.subst spell).wp ((meeting (spoken ans) V).price y) y 0 [] := by
  have good := ((good_meeting (ans := spoken ans) hV).price y).top
  let R (l : Heard I O) (tr tr' : Transcript (oracleAndCoin 64)) := tr' = tr ∧ Hears tr.base.log l
  rw [wp_subst, wp_subst]
  refine labels.wp_le (ans := ⊤) R (good.subst _) le_rfl (fun _ _ _ _ _ _ now le => le _ _ now) ?_
    (fun _ _ _ _ _ _ _ => le_rfl) ⟨rfl, .nil⟩
  rintro (n | q) - l _ tr f g ⟨rfl, now⟩ named le
  · refine Tells.still.wp_le (ans := ⊤) R good le_rfl (fun _ _ _ _ _ _ now le => le _ _ now) ?_
      (fun a _ _ _ _ e now => le a trivial _ _ (e ▸ now)) ⟨rfl, now⟩
    rintro c asked l _ tr f g ⟨same, now⟩ - le
    subst same
    obtain rfl := asks_spell c asked
    have allowed (a : Word) : spoken ans (none, none) (bitList a) := ⟨List.length_ofFn, nofun⟩
    simp only [Fn.price_apply, Tape.keeping, meeting, toward]
    exact add_le_add_right (iSup₂_mono fun a _ => mono _ ((iInf_le _ (allowed a)).trans
      (le_iSup_of_le (allowed a) (le _ trivial (⟨none, (0 : BitVec 0), a⟩ :: _) _ ⟨rfl, now⟩)))) _
  · refine add_le_add_right (((congrFun (toward ..) tr).trans_le (iSup₂_mono fun a next => mono _ ?_)).trans_eq
      (congrFun (toward ..) tr).symm) _
    have heard := now.cons (narrow q.query) a
    have allowed := spoken_word ((keeps.mono (log_base_suffix next)).head named heard)
    exact (iInf_le _ allowed).trans (le_iSup_of_le allowed (le _ trivial _ _ ⟨rfl, heard⟩))

/-- Each of the exchanges `goal` pays back `x`. -/
private theorem wp_meeting_le {u : Alg (ghostSig G) β} {ans : AllowedAnswers (ghostSig G)} (x y : ℝ≥0∞) :
    u.wp ((meeting ans (following (· <:+ goal))).price y) y 0 [] ≤
      y + (x + y) * goal.length + u.wp (refund ans ⊤ x) y 0 := by
  refine (wp_le_map (φ := fun v (tr : Transcript (oracleAndCoin 64)) => y + (x + y) * (goal.length - tr.length : ℕ) + v)
    (g := 0) (τ := y) (E := refund ans ⊤ x) Fn.good_paying (fun _ _ le _ => add_le_add_right le _)
    (fun _ _ => (add_left_comm ..).le) (fun q _ f g le tr => ?_) (fun _ _ _ => zero_le) []).trans_eq (by simp)
  have step e l (next : e :: tr <:+ goal) : (⨆ _ : ans q l, f l (e :: tr)) ≤
      (x + y) * (goal.length - tr.length : ℕ) + refund ans ⊤ x q g := by
    refine iSup_le fun allowed => (le l allowed _).trans ?_
    have left : goal.length - tr.length = goal.length - (e :: tr).length + 1 := by
      have := next.length_le
      simp only [List.length_cons] at this ⊢
      omega
    have back : g l ≤ x + refund ans ⊤ x q g :=
      (le_add_self.trans (Laws.le_fn_on (p := 0) allowed)).trans (by simpa [Fn.paying] using le_add_tsub)
    rw [left, Nat.cast_succ]
    exact (add_le_add_right back _).trans_eq (by ring)
  refine le_trans (add_le_add_right ?_ y) (add_assoc ..).ge
  obtain ⟨_, _ | q⟩ := q <;> exact iSup₂_le fun _ next => step _ _ next

/-- If no initial part of an execution of the text makes the exchanges `goal`, these are not completed. -/
private theorem wp_barred {u : Alg (ghostSig G) β} {ans : AllowedAnswers (ghostSig G)} {f}
    {tr : Transcript (oracleAndCoin 64)}
    (never : ∀ l, u.Shown ((ghostDisplay G 64).within (wordsIn (W := 64) ⊤)) l none →
      (Machine.exchanges (l.map (·.1))).reverse ++ tr ≠ goal)
    (whole : ∀ l a, u.Shown ((ghostDisplay G 64).within (wordsIn (W := 64) ⊤)) l (some a) →
      f a ((Machine.exchanges (l.map (·.1))).reverse ++ tr) = 0) : u.wp (meeting ans (barred goal)) 0 f tr = 0 := by
  induction u generalizing tr with
  | pure a => exact whole [] a ⟨rfl, by simp⟩
  | ask q =>
    have step e a (call : (bitCall 64 q.2) [(.call e, ∅)] (some a)) (word : wordsIn (W := 64) ⊤ q a) :
        (⨅ _ : e :: tr ≠ goal, ⨆ _ : ans q a, f a (e :: tr)) ≤ 0 :=
      (iInf_le _ (never _ ⟨((closed_ghostDisplay G 64).call q).whole call, nofun⟩)).trans
        (iSup_le fun _ => (whole _ a ⟨call, fun _ e => Option.some.inj e ▸ word⟩).le)
    obtain ⟨_, _ | q⟩ := q <;> refine le_zero_iff.1 (iSup₂_le fun a _ =>
      step _ _ (.inr ⟨_, ⟨a, rfl, rfl⟩, fun _ e => (Option.some.inj e).symm⟩) ?_)
    exacts [List.length_ofFn, ⟨a, rfl, trivial⟩]
  | note v =>
    have records : (List.map (fun w => (Event.note w, ∅)) (wordsOf v) : List (Sight (oracleAndCoin 64))).map (·.1) =
        (wordsOf v).map .note := by simp
    simpa [records, Machine.exchanges] using whole _ () ⟨[], _, rfl, Machine.idle_nil, .inr ⟨(), records, by simp⟩⟩
  | bind t k ih ih' =>
    refine ih (fun l h => never l (.inl ⟨h, rfl⟩)) fun l a h => ih' a (fun l' h' => ?_) fun l' b h' => ?_ <;>
      rw [← List.append_assoc, ← List.reverse_append, ← Machine.exchanges_seen_append]
    exacts [never _ (h.bind h'), whole _ b (h.bind h')]
  | loop b s ih =>
    let D := (ghostDisplay G 64).within (wordsIn (W := 64) ⊤)
    let Safe s (tr : Transcript (oracleAndCoin 64)) :=
      (∀ l, (loop b s).Shown D l none → (Machine.exchanges (l.map (·.1))).reverse ++ tr ≠ goal) ∧
        ∀ l a, (loop b s).Shown D l (some a) → f a ((Machine.exchanges (l.map (·.1))).reverse ++ tr) = 0
    refine le_zero_iff.1 ((wp_loop_le_apply (fun s tr => fine (Safe s tr)) (fun s tr => ?_) s tr).trans_eq
      (fine_eq_zero.2 ⟨never, whole⟩))
    by_cases safe : Safe s tr
    · refine (zero_add _).trans_le (Eq.trans_le (ih s (fun l h => safe.1 l (.within h)) ?_) zero_le)
      rintro l (s' | a) h
      · refine fine_eq_zero.2 ⟨fun l' h' => ?_, fun l' a h' => ?_⟩ <;>
          rw [← List.append_assoc, ← List.reverse_append, ← Machine.exchanges_seen_append]
        exacts [safe.1 _ (h.more h'), safe.2 _ a (h.more h')]
      · exact safe.2 l a h.last
    · exact le_top.trans (fine_of_not safe).ge

end

omit [Enc γ] in
/-- Toward exchanges that keep to `ans`: if counted calls pay for `R` events, there are few events for each exchange. -/
private theorem wp_paced (labels : Labels label t) (narrow : ∀ y : I, leafCount y ≤ 32) (coins : ∀ n a, ans (.inl n) a)
    {F R : ℕ} (few : ∀ q, t.Asked ans q → (spell q).events (.on (spoken ans)) ≤ F)
    {goal : Transcript (oracleAndCoin 64)} (keeps : KeepsTo ans label goal.base.log) {cnt}
    (some : ∀ n, cnt (.inl n) → n ≠ 0) (spaced : ∀ τ : ℝ≥0∞, t.wp ((refund ans cnt (R * τ)).price τ) τ 0 ≤ R * τ)
    (y : ℝ≥0∞) :
    (t.subst spell).wp ((keeping (spoken ans) (following (· <:+ goal))).price y) y 0 [] ≤
      y * ((goal.length + 1) * (R + 1) * (F + 1)) := by
  let z : ℝ≥0∞ := (F + 1) * y
  have calls q (counted : cnt q) a : ¬(spell q).Out (uncounted (spoken ans) ⊤) a := by
    obtain (_ | n) | q := q
    · exact (some 0 counted rfl).elim
    · rintro ⟨_, ⟨_, rounds, round⟩, -⟩
      rw [List.range_succ_eq_map] at rounds
      obtain same | ⟨_, ⟨_, ⟨_, call, -⟩, -⟩, -⟩ := rounds.cases_head
      · obtain ⟨_, ⟨_, call, -⟩, -⟩ := (same ▸ round :)
        exact call.2 trivial
      · exact call.2 trivial
    · rintro ⟨_, call, -⟩
      exact call.2 trivial
  have words : (t.subst spell).wp (refund (spoken ans) ⊤ (F * y + R * z)) y 0 ≤ R * z := by
    refine (wp_subst ..).trans_le (le_trans (wp_mono_fn (Fn.good_paying.price z) (le_mul_of_one_le_left' le_add_self)
      fun q asked f => ?_) (spaced z))
    exact (wp_mono_fn (Fn.good_paying.price y) le_rfl fun _ _ _ => le_add_self).trans
      ((wp_refund_le (sure_spell coins q) (few q asked) (calls q) le_rfl f).trans
        (add_le_add_left (mul_le_mul_left le_self_add _) _))
  refine (wp_meeting labels narrow keeps (w := fun _ => id) (fun _ => monotone_id) good_following (fun _ _ => rfl)
    y).trans ((wp_meeting_le _ y).trans ((add_le_add_right words _).trans ?_))
  have more : y ≤ z := le_mul_of_one_le_left' le_add_self
  exact (add_le_add_left (add_le_add_left more _) _).trans_eq (by simp only [z]; ring)

/-! ### What a run shows -/

section
variable {μ l : List (Sight (oracleAndCoin 64))} {goal : Transcript (oracleAndCoin 64)}

/-- The exchanges with the oracle among the events `μ`, the latest first. -/
private abbrev seen (μ : List (Sight (oracleAndCoin 64))) : List (BitVec 64 × BitVec 64) :=
  (Transcript.base ((Machine.exchanges (μ.map (·.1))).reverse : Transcript (oracleAndCoin 64))).log

private theorem seen_note {v} (note : (Display.plain (ar := oracleAndCoin 64)).note v l (some ())) :
    seen (μ ++ l) = seen μ := by
  have toward : Toward _ (μ ++ l) :=
    toward_note v (show Toward (Machine.exchanges (μ.map (·.1))) μ from List.prefix_rfl) note
  exact congrArg (fun es => (Transcript.base (List.reverse es : Transcript (oracleAndCoin 64))).log)
    (toward.eq_of_length_le
    (by rw [Machine.exchanges_seen_append, List.length_append]; exact Nat.le_add_right ..))

private theorem seen_call {e} (call : l.map (·.1) = [.call e]) : seen (μ ++ l) =
    (Transcript.base (e :: (Machine.exchanges (μ.map (·.1))).reverse : Transcript (oracleAndCoin 64))).log := by
  rw [seen, Machine.exchanges_seen_append, call, List.reverse_append]
  rfl

/-- Any words. -/
private abbrev anyWord : AllowedAnswers (Spoken Λ I) := wordsIn (W := 64) ⊤

omit [Enc I] in
/-- If the calls toward `goal` have answers in `ans'`, no call goes wrong. -/
private theorem along_le {ans' : AllowedAnswers (Spoken Λ I)} {q f f'} (le : ∀ a l, bitCall 64 q.2 l (some a) →
      Toward goal (μ ++ l) → ans' q a ∧ anyWord q a ∧ f a (μ ++ l) ≤ f' a (μ ++ l)) :
    (ghostDisplay _ 64).along ans' (Toward goal) ((ghostDisplay _ 64).wrong ans') q f μ ≤
      (ghostDisplay _ 64).along anyWord (Toward goal) ⊥ q f' μ :=
  le_iInf fun ⟨start, _⟩ => iInf_le_of_le ⟨start, fun l ⟨a, call, no⟩ toward => no (le a l call toward).1⟩ <|
    iSup₂_le fun a l => iSup_le fun ⟨_, call, toward⟩ => have ⟨_, any, le⟩ := le a l call toward
      le.trans (le_iSup₂_of_le a l (le_iSup_of_le (f := fun _ => _) ⟨any, call, toward⟩ le_rfl))

omit [Enc γ] in
/-- The text on words shows an execution of the text. -/
private theorem shown_of_spell (narrow : ∀ y : I, leafCount y ≤ 32) {o}
    (run : (t.subst spell).Shown ((ghostDisplay _ 64).within anyWord) l o) :
    (t.subst unlabel).Shown (askDisplay (fun _ => 32) 64) l o := by
  refine Shown.subst (D' := askDisplay (fun _ => 32) 64) rfl (by rintro (_ | _) _ _ <;> exact id)
    (run.of_subst (ans' := ⊤) (by rfl) (fun _ _ _ _ => trivial) fun q _ l o call => ?_)
  refine (shown_of_inWords (t := .ask q) (ans := askAns fun _ => 32) (allowed := ⊤) (fun _ _ _ => trivial)
    (fun y _ => ?_) (fun _ _ => le_rfl) admitted_askAns.ge ?_).1
  · exact Nat.mul_le_mul_left 2 (narrow y.query)
  · exact Shown.of_subst (h := withLabel q.getRight?) (D := (ghostDisplay _ 64).within anyWord)
      (D' := Machine.wordDisplay ⊤) (ans' := bitAns ⊤) rfl (fun _ _ _ h => h.2 _ rfl)
      (fun _ _ _ _ call => call) call

end

omit [Enc γ] in
/-- Toward exchanges that keep to `ans` the text on words does not stray. -/
private theorem wp_along (labels : Labels label t) (narrow : ∀ y : I, leafCount y ≤ 32)
    {goal : Transcript (oracleAndCoin 64)}
    (keeps : KeepsTo ans label (Transcript.base (goal.reverse : Transcript (oracleAndCoin 64))).log) :
    let D := ghostDisplay (Option (Labeled Λ I)) 64
    @Alg.wp _ _ _ _ ((closed_ghostDisplay (Option (Labeled Λ I)) 64).marking ⊤)
    (D.along (spoken ans) (Toward goal) (D.wrong (spoken ans))) 0
      _ (t.subst spell) (fun y μ => fine ((t.subst unlabel).Shown (askDisplay (fun _ => 32) 64) μ (some y))) [] =
        0 := by
  intro D
  have closed := closed_ghostDisplay (Option (Labeled Λ I)) 64
  let _ := closed.marking ⊤
  have free := closed.wp_along (ans := anyWord) (on := Toward goal) (bad := ⊥) (μ := []) (t := t.subst spell)
    (f := fun y μ => fine ((t.subst unlabel).Shown (askDisplay (fun _ => 32) 64) μ (some y)))
    (fun _ v _ now note => toward_note v now note) List.nil_prefix
    (fun _ strays => have ⟨_, _, _, _, _, bad⟩ := strays.exists_call; bad.elim)
    fun _ _ run _ => fine_eq_zero.2 (shown_of_spell narrow run)
  let R (l : Heard I O) (μ ν : List (Sight (oracleAndCoin 64))) := ν = μ ∧ Hears (seen μ) l
  have notes v l μ ν (f f' : List (Sight (oracleAndCoin 64)) → ℝ≥0∞) (now : R l μ ν)
      (le : ∀ μ ν, R l μ ν → f μ ≤ f' ν) :
      Marking.mark v f μ ≤ Marking.mark v f' ν := by
    obtain ⟨rfl, now⟩ := now
    exact iSup₂_mono fun _ _ => iSup_mono fun o => add_le_add_right (le _ _ ⟨rfl, (seen_note o.2).symm ▸ now⟩) _
  rw [wp_subst] at free ⊢
  refine le_zero_iff.1 ((labels.wp_le (ans := ⊤) R (Display.good_along.subst spell) le_rfl notes ?_
    (fun _ _ _ _ _ _ now => now.1 ▸ le_rfl) (μ := []) ⟨rfl, .nil⟩).trans_eq free)
  rintro (n | q) - l _ μ f f' ⟨rfl, now⟩ named le
  · refine Tells.still.wp_le (ans := ⊤) R Display.good_along le_rfl notes ?_
      (fun a _ _ _ _ e now => le a trivial _ _ (e ▸ now)) ⟨rfl, now⟩
    rintro q asked l μ _ f f' ⟨rfl, now⟩ - le
    obtain rfl := asks_spell q asked
    refine along_le ?_
    rintro _ l' (⟨-, ⟨⟩⟩ | ⟨_, ⟨a, rfl, call⟩, whole⟩) -
    obtain rfl := whole _ rfl
    exact ⟨⟨List.length_ofFn, nofun⟩, List.length_ofFn, le _ trivial _ _ ⟨rfl, seen_call call ▸ now⟩⟩
  · refine along_le ?_
    rintro _ l' (⟨-, ⟨⟩⟩ | ⟨_, ⟨a, rfl, call⟩, whole⟩) toward
    obtain rfl := whole _ rfl
    have heard : Hears (seen (μ ++ l')) (⟨q.query, readUp 32 (bitList a)⟩ :: l) :=
      (seen_call call).symm ▸ now.cons (narrow q.query) a
    have allowed := (keeps.mono (log_base_suffix (List.reverse_suffix.2 toward))).head named heard
    exact ⟨spoken_word allowed, ⟨a, rfl, trivial⟩, le _ trivial _ _ ⟨rfl, heard⟩⟩

/-! ### The chance of a good output -/

/-- The coin is fair. -/
theorem fn_coin_le {K : AnswerLaw 64} {f g tr}
    (le : ∀ a : Word, f (bitList a) (⟨none, (0 : BitVec 0), a⟩ :: tr) ≤ g (bitList a)) :
    Machine.bitFn K none f tr ≤ (bitLaws (W := 64) ⊤).fn 0 none g := by
  refine le_trans ?_ (le_add_self.trans (Laws.le_fn (L := bitLaws (W := 64) ⊤) (q := none) rfl))
  rw [PMF.tsum_map_mul]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (le a) _

omit [Enc γ] in
/-- An oracle on words that answers as `F` is worth at most what `F` is worth. -/
private theorem wp_heard (labels : Labels label t) (narrow : ∀ y : I, leafCount y ≤ 32) (coins : ∀ n a, ans (.inl n) a)
    {N : ℕ} (few : ∀ q, t.Asked ans q → (spell q).events (.on (spoken ans)) ≤ N) {K : AnswerLaw 64}
    {F : Heard I O → ∀ y, PMF (Option (O y))}
    (law : ∀ tr l q y, Hears tr.base.log l → IsQuery q y → (K tr q).map (fun a => readUp 32 (bitList a)) = F l y)
    (allowed : ∀ l y, ∀ o ∈ (F l y).support, ans (.inr ⟨label l y, y⟩) o) (y : ℝ≥0∞) {f f'}
    (ends : ∀ a, t.Out ans a → ∀ tr l, Hears (Transcript.base tr).log l → f a tr ≤ f' a l) :
    (t.subst spell).wp ((keeping (spoken ans) (Machine.bitFn K)).price y) y f [] ≤
      (t.subst unlabel).wp ((logFn fun l => Heard.step F l).price (y * (N + 1))) (y * (N + 1)) f' [] := by
  have more : y ≤ y * (N + 1) := le_mul_of_one_le_right' le_add_self
  have good : (logFn fun l => Heard.step F l).Good ⊤ := good_kernel
  rw [wp_subst, wp_subst]
  refine labels.wp_le (ans := ans) (fun l (tr : Transcript (oracleAndCoin 64)) l' => l' = l ∧ Hears tr.base.log l)
    ((good.price _).subst unlabel) more
    (fun _ _ _ _ _ _ now le => le _ _ now) ?_ (fun a out _ _ _ _ now => now.1 ▸ ends a out _ _ now.2) ⟨rfl, .nil⟩
  rintro (n | q) asked _ tr l f g ⟨rfl, now⟩ named le
  · refine (wp_spell_coins Machine.good_bitFn (L := bitLaws (W := 64) ⊤) (J := fun tr => Hears tr.base.log l)
      (fun _ _ _ now le => fn_coin_le fun a => le a now) (few _ asked) y (g := (g · l)) now
      fun a tr now => le a (coins n a) tr l ⟨rfl, now⟩).trans (add_le_add (mul_le_mul_right le_self_add _) ?_)
    exact (wp_flips n _).trans ((by simp [Laws.fn, Laws.fair] : _ ≤ _).trans_eq (logFn_inl ..).symm)
  · have read := law tr l _ _ now (isQuery_word (Nat.mul_le_mul_left 2 (narrow q.query)))
    refine add_le_add more (le_trans ?_ (PMF.tsum_map_mul ..).ge)
    rw [← read, PMF.tsum_map_mul]
    refine PMF.tsum_mul_mono fun a possible => ?_
    have kept : ans (.inr q) (readUp 32 (bitList a)) := by
      obtain ⟨_, q⟩ := q
      obtain rfl : _ = label l q := named
      exact allowed l q _ (read ▸ (PMF.mem_support_map_iff ..).2 ⟨a, possible, rfl⟩)
    exact (iInf_le _ (spoken_word kept)).trans (le _ kept _ _ ⟨rfl, now.cons (narrow q.query) a⟩)

/-- A price `c` for each event. -/
private theorem wp_price_ofKernel {S : Interface} {ω β : Type} {K : ∀ p : S.Query × ω, PMF (S.Answer p.1 × ω)}
    {u : Alg S β} (c : ℝ≥0∞) (μ) : u.wp ((Fn.ofKernel K).price c) c 0 μ ≤ c * u.wp ((Fn.ofKernel K).price 1) 1 0 μ := by
  refine wp_le_map (φ := fun (X : ω → ℝ≥0∞) μ => c * X μ) (τ := 1) (τ' := c) (g := 0)
    (good_kernel.price 1)
    (fun _ _ le μ => mul_le_mul_right (le μ) c) (fun _ _ => by simp [mul_add]) (fun q _ f g le μ => ?_)
    (fun _ _ _ => zero_le) μ
  simp only [Fn.price_apply, Fn.ofKernel, mul_add, mul_one, ← ENNReal.tsum_mul_left]
  exact add_le_add_right (ENNReal.tsum_le_tsum fun z : S.Answer q × ω =>
    (mul_le_mul_right (le z.1 trivial z.2) _).trans_eq (mul_left_comm ..)) c

omit [∀ x, Dec (O x)] in
private theorem Hears.unique [Enc.Injective I] {log} {l l' : Heard I O} (h : Hears log l) (h' : Hears log l') :
    l = l' := by
  refine Relator.RightUnique.forall₂ ?_ h h'
  rintro e ⟨x, o⟩ ⟨x', o'⟩ ⟨query, answer⟩ ⟨query', answer'⟩
  obtain rfl : x = x' := query.unique query'
  exact congrArg _ (Option.ext fun y => (answer y).trans (answer' y).symm)

/-- The word of ones, which holds nothing, was never returned. -/
private def Clean (tr : Transcript (oracleAndCoin 64)) : Prop := ∀ e ∈ tr.base.log, e.2 ≠ .allOnes 64

omit [∀ x, Dec (O x)] in
private theorem Hears.clean {tr : Transcript (oracleAndCoin 64)} {l : Heard I O} (h : Hears tr.base.log l)
    (whole : ∀ e ∈ l, e.2 ≠ none) : Clean tr := by
  rw [Clean]
  generalize tr.base.log = log at h ⊢
  induction h with
  | nil => nofun
  | cons head _ ih =>
    obtain ⟨now, earlier⟩ := List.forall_mem_cons.1 whole
    obtain ⟨y, read⟩ := Option.ne_none_iff_exists'.1 now
    exact List.forall_mem_cons.2 ⟨fun ones => not_holds_allOnes y (ones ▸ ((head.2 y).1 read).1 :), ih earlier⟩

open Classical in
/-- The oracle `K`; an answer that is not to be kept is replaced by the word of ones. -/
private noncomputable def cut (K : AnswerLaw 64) (keep : Heard I O → ∀ y, O y → Bool) : AnswerLaw 64 := fun tr q =>
  (K tr q).map fun a => if ∀ l y, Hears tr.base.log l → IsQuery q y → ∀ o ∈ readUp 32 (bitList a), keep l y o then a
    else .allOnes 64

section
variable {K : AnswerLaw 64} {keep : Heard I O → ∀ y, O y → Bool}

private theorem map_cut [Enc.Injective I] {tr l q y} (heard : Hears tr.base.log l) (query : IsQuery q y) :
    (cut K keep tr q).map (fun a => readUp 32 (bitList a)) =
      (K tr q).map fun a => (readUp 32 (bitList a)).filter (keep l y) := by
  rw [cut, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun a => ?_)
  rw [Function.comp_apply]
  split_ifs with all
  · cases read : (readUp 32 (bitList a) : Option (O y)) with
    | none => rfl
    | some o => rw [Option.filter_some, ite_eq_left (all l y heard query o read)]
  · refine (Option.eq_none_iff_forall_ne_some.2 fun o read => not_holds_allOnes o (readUp_eq_some.1 read).1).trans
      (Option.filter_eq_none_iff.2 fun o read kept => all fun l' y' heard' query' o' read' => ?_).symm
    obtain rfl := heard.unique heard'
    obtain rfl := query.unique query'
    exact Option.some.inj (read.symm.trans read') ▸ kept

private theorem chance_cut_le : ∀ tr, Clean tr → (cut K keep).law.chance tr ≤ K.law.chance tr
  | [], _ => le_rfl
  | ⟨none, _, _⟩ :: tr, clean => mul_le_mul_left (chance_cut_le tr clean) _
  | ⟨some none, q, a⟩ :: tr, clean => by
    refine mul_le_mul' (chance_cut_le tr fun e he => clean e (List.mem_cons_of_mem _ he)) ?_
    have proper : a ≠ .allOnes 64 := clean (q, a) List.mem_cons_self
    refine (PMF.map_apply ..).trans_le (le_trans (ENNReal.tsum_le_tsum fun b => ?_) (tsum_ite_eq' a (K tr q)).le)
    rcases eq_or_ne b a with rfl | other
    · refine le_trans ?_ (ite_eq_left rfl).ge
      split_ifs <;> first | exact le_rfl | exact zero_le
    · refine (ite_eq_right fun same => ?_).trans_le zero_le
      split_ifs at same
      exacts [other same.symm, proper same]

/-- Only the exchanges that are `on` count, and these are at least as likely with `K'`. -/
theorem _root_.QL.OracleLaw.mean_le_of_chance {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {K K' : OracleLaw ar}
    {on : Transcript ar → Prop} (le : ∀ tr, on tr → K.chance tr ≤ K'.chance tr) {P ps T input m}
    {f : RunOutcome ar m → ℝ≥0∞} (off : ∀ r, ¬on r.side → f r = 0) :
    K.mean P ps T input f ≤ K'.mean P ps T input f := by
  unfold OracleLaw.mean
  split
  · refine ENNReal.tsum_le_tsum fun tr => ?_
    by_cases h : on tr
    · exact mul_le_mul_left (le tr h) _
    · refine (mul_eq_zero_of_right _ (ENNReal.iSup_eq_zero.2 fun _ => List.sum_eq_zero fun _ mem => ?_)).trans_le
        zero_le
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 mem
      split_ifs with side
      · rw [off r (side ▸ h), mul_zero]
      · rfl
  · rfl

end

/-- The program finds a `good` output with the oracle `K` at least as often as the text does with `K`, cut. -/
private theorem finds_of_enacted [Enc.Injective I] (labels : Labels label t) (narrow : ∀ y : I, leafCount y ≤ 32)
    (coins : ∀ n a, ans (.inl n) a) {N : ℕ} (few : ∀ q, t.Asked ans q → (spell q).events (.on (spoken ans)) ≤ N)
    {P : Prog Machine.Names Empty} {x : α} {k : ℕ}
    (enacted : ∀ K : AnswerLaw (64 * 1), Enacted P x K (keeping (spoken ans) (Machine.bitFn K)) k (t.subst spell))
    (K : AnswerLaw (64 * 1)) (keep : Heard I O → ∀ y, O y → Bool) (F : Heard I O → ∀ y, PMF (Option (O y)))
    (law : ∀ tr l q y, Hears tr.base.log l → IsQuery q y →
      (K tr q).map (fun a => (readUp 32 (bitList a)).filter (keep l y)) = F l y)
    (allowed : ∀ l y, ∀ o ∈ (F l y).support, ans (.inr ⟨label l y, y⟩) o)
    (ends : (t.subst unlabel).wp ((logFn fun l => Heard.step F l).price 1) 1 0 [] ≠ ⊤) (good : γ → Prop) (m : ℕ)
    (fits : t.Sure ans (bitSize · < m)) :
    1 ≤ (⨆ T, K.law.prob (m := m) P [(wordsOf x).length] T (wordsOf x) fun r => ∃ y, good y ∧ Says r.out y) +
      (t.subst unlabel).wp (logFn fun l => Heard.step F l) 0
        (fun y l => ⨆ _ : ¬(good y ∧ ∀ e ∈ l, e.2 ≠ none), 1) [] := by
  classical
  have text y f f' := wp_heard labels narrow coins few (K := cut K keep)
    (fun tr l q y heard query => (map_cut heard query).trans (law tr l q y heard query)) allowed y (f := f) (f' := f')
  have run := enacted (cut K keep)
  have halts := run.halts (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) ends)
    ((text 1 0 0 fun _ _ _ _ _ => le_rfl).trans (wp_price_ofKernel ..))) m
  refine le_of_tendsto' halts fun T => ?_
  let wins (r : RunOutcome (oracleAndCoin 64) m) := Clean r.side ∧ ∃ y, good y ∧ Says r.out y
  have lose := run.mean 0 (fun y tr => ⨆ _ : ¬(Clean tr ∧ good y ∧ bitSize y < m), 1) T m
    (fun r => if wins r then 0 else 1) fun r y spelt => le_add_left <| by
      split_ifs with won
      · exact zero_le
      · exact le_iSup_of_le (f := fun _ => 1) (fun h => won ⟨h.1, y, h.2.1, spelt.says h.2.2⟩) le_rfl
  have lost := text 0 (fun y tr => ⨆ _ : ¬(Clean tr ∧ good y ∧ bitSize y < m), 1)
    (fun y l => ⨆ _ : ¬(good y ∧ ∀ e ∈ l, e.2 ≠ none), 1) fun y out tr l heard =>
      iSup_mono' fun bad => ⟨fun fine => bad ⟨heard.clean fine.2, fine.1, fits y out⟩, le_rfl⟩
  simp only [mul_zero, zero_mul, zero_add, Fn.price_zero] at lose lost
  have either (r : RunOutcome (oracleAndCoin 64) m) :
      (1 : ℝ≥0∞) ≤ (if wins r then 1 else 0) + if wins r then 0 else 1 := by
    split_ifs <;> simp
  refine (OracleLaw.mean_mono either).trans (OracleLaw.mean_add_le.trans (add_le_add ?_ (lose.trans lost)))
  refine (OracleLaw.mean_le_of_chance chance_cut_le fun r unclean => ite_eq_right fun won => unclean won.1).trans
    (le_iSup_of_le T (OracleLaw.mean_mono fun r => ?_))
  by_cases won : wins r
  · rw [ite_eq_left won, ite_eq_left won.2]
  · exact (ite_eq_right won).trans_le zero_le

theorem chance_coin {K : AnswerLaw 64} {tr} (h : K.law.chance tr ≠ 0) (a : Word) :
    K.law.chance (⟨none, (0 : BitVec 0), a⟩ :: tr) ≠ 0 :=
  mul_ne_zero h ((PMF.mem_support_iff ..).1 (PMF.mem_support_uniformOfFintype a))

omit [Enc γ] in
/-- If all exchanges that can occur keep to `ans`, the labels and `ans` do not matter; a call has at most `F` events. -/
private theorem wp_possible (labels : Labels label t) (narrow : ∀ y : I, leafCount y ≤ 32)
    (coins : ∀ n a, ans (.inl n) a) {F : ℕ} (few : ∀ q, t.Asked ans q → (spell q).events (.on (spoken ans)) ≤ F)
    {K : AnswerLaw 64} (keeps : ∀ tr, K.law.chance tr ≠ 0 → KeepsTo ans label tr.base.log) (y : ℝ≥0∞) (f) :
    (t.subst spell).wp ((keeping (spoken ans) (Machine.bitFn K)).price y) y f [] ≤
      (t.subst unlabel).wp ((callFn K).price (y * (F + 1))) (y * (F + 1)) f [] := by
  have good := Machine.good_bitFn (κ := K)
  let R (l : Heard I O) (tr tr' : Transcript (oracleAndCoin 64)) := tr' = tr ∧ K.law.chance tr ≠ 0 ∧ Hears tr.base.log l
  rw [wp_subst, wp_subst]
  refine labels.wp_le (ans := ans) R ((good_callFn.price _).subst _) (le_mul_of_one_le_right' le_add_self)
    (fun _ _ _ _ _ _ now le => le _ _ now) (fun q asked l _ tr f g ⟨same, now⟩ named le => ?_)
    (fun _ _ _ _ _ _ now => now.1 ▸ le_rfl) ⟨rfl, one_ne_zero, .nil⟩
  subst same
  refine (wp_price_le_add (good_keeping good) (few q asked) ..).trans ?_
  rw [Fn.price_zero]
  obtain n | q := q <;> refine add_le_add (mul_le_mul_right le_self_add _) ?_
  · refine (congrFun (wp_subst ..) tr).trans_le (Tells.still.wp_le (ans := ⊤) R good le_rfl
      (fun _ _ _ _ _ _ now le => le _ _ now) ?_ (fun a _ _ _ _ e now => le a (coins n a) _ _ (e ▸ now)) ⟨rfl, now⟩)
    rintro c asked l _ tr f g ⟨same, possible, now⟩ - le
    subst same
    obtain rfl := asks_flips c asked
    refine ENNReal.tsum_le_tsum fun a : Word => mul_le_mul_right ((iInf_le _ ⟨List.length_ofFn, nofun⟩).trans ?_) _
    exact le _ trivial (⟨none, (0 : BitVec 0), a⟩ :: _) _ ⟨rfl, chance_coin possible a, now⟩
  · refine PMF.tsum_mul_mono fun a possible => ?_
    have next := mul_ne_zero now.1 possible
    have heard := now.2.cons (narrow q.query) a
    have allowed := (keeps (⟨some none, _, a⟩ :: tr) next).head named heard
    exact (iInf_le _ (spoken_word allowed)).trans (le _ allowed _ _ ⟨rfl, next, heard⟩)

end

/-- If the text has `N` events on average, each worth `F + 1` events on words, the program is a Las Vegas program. -/
private theorem vegas_of_enacted {S : Interface} {α γ : Type} [Enc α] [Enc γ] {P : Prog Machine.Names Empty} {x : α}
    {K : AnswerLaw (64 * 1)} {V : FnT S _} {k F : ℕ} {t : Alg S γ} (run : Enacted P x K V k t) {N M : ℝ≥0∞}
    (finite : N ≠ ⊤) (events : ∀ y, t.wp (V.price y) y 0 [] ≤ y * (F + 1) * N)
    (price : k * (bitSize x + 1 + (F + 1)) ≤ M) : K.law.LasVegas P [(wordsOf x).length] (wordsOf x) ((N + 1) * M) := by
  refine ⟨?_, fun T => ?_⟩
  · simpa [OracleLaw.Terminates, OracleLaw.prob] using
      run.halts (ne_top_of_le_ne_top (by finiteness) (events 1)) 0
  calc _ ≤ k * 1 * (bitSize x + 1) + t.wp (V.price (k * 1)) (k * 1) 0 [] :=
        run.mean 1 0 T 0 _ fun r _ _ => by simp
    _ ≤ k * 1 * (bitSize x + 1) + k * 1 * (F + 1) * N := add_le_add_right (events _) _
    _ ≤ (N + 1) * (k * (bitSize x + 1)) + (N + 1) * (k * (F + 1)) := by
        rw [mul_one, mul_comm _ N]
        exact add_le_add (le_mul_of_one_le_left' le_add_self) (mul_le_mul_left le_self_add _)
    _ ≤ (N + 1) * M := by
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_right price _

/-- A call on words takes polynomial time. -/
private theorem brisk_spell {Γ : Ctx} {Λ I : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)]
    [∀ i x, Dec (O i x)] {ans : ∀ i, AllowedAnswers (Talk (Λ i) (I i) (O i))}
    (P : ∀ i, (Talk (Λ i) (I i) (O i)).Query → Prop) (read : PolyDec (Γ.all I) fun p => O p.1 p.2.1) :
    Brisk (Γ.query (fun i => Talk (Λ i) (I i) (O i)) P) (fun p => spoken (ans p.1)) fun p => spell p.2.1 := by
  refine Feas.query_add (S := fun _ => coinSig) (S' := fun i => askSig (Labeled (Λ i) (I i)) fun y => O i y.query)
    (ans := fun i => spoken (ans i)) (h := fun i => spell (O := O i)) ?coins ?query
  case coins =>
    refine (Feas.flips_query (Γ := Γ) (allowed := fun _ => (⊤ : BitVec 64 → BitVec 64 → Prop))).subst
      (.ask (@Poly.var _ _ (fun _ => ⟨InterfaceCode.q (S := bitSig)⟩) _) ((Small.length_le (.const 64)).mono ?_))
      (fun _ _ _ _ o => o.1) fun _ _ => trivial
    rintro ⟨_, _ | _, _⟩ l ⟨word, -⟩
    · exact le_of_eq word
    · obtain ⟨a, rfl, -⟩ := word
      exact List.length_ofFn.le
  case query =>
    let Δ := Γ.ext (fun i => Labeled (Λ i) (I i)) fun i y => P i (.inr y)
    have query : Δ.Le (Γ.all I) fun p => ⟨p.1, p.2.1.query, trivial⟩ :=
      Ctx.Le.refl.ext.cut (Poly.var (Γ := Γ) (α := fun i => Labeled (Λ i) (I i))) _
    have decode : PolyDec Δ fun p => O p.1 p.2.1.query := read.feed query.ext .var
    refine .bind (.ask (Poly.some (.val_prefixCode .var)) ((Small.length_eq (.const 64)).mono ?_))
      (.pure (Poly.readUp decode.weaken (.un_const 32) .var))
    rintro _ _ ⟨⟨a, rfl, -⟩, -⟩
    exact List.length_ofFn

/-- The rounds as a power of a number `B ≥ 3`, for which `2³ ≤ B²` and `(B + 1)³ ≤ B⁴`. -/
private theorem roundsAt_le {c : ℕ × ℕ} {n B : ℕ} (three : 3 ≤ B) (le : n + 2 ≤ B + 1) :
    Machine.roundsAt c n ≤ B ^ ((2 * c.1 + 4 * c.2) / 3 + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le three
  have two : 2 ^ 3 ≤ (3 + k) ^ 2 := by nlinarith
  have cube : (n + 2) ^ 3 ≤ (3 + k) ^ 4 :=
    (Nat.pow_le_pow_left le 3).trans (by nlinarith [Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3)])
  refine (Nat.pow_le_pow_iff_left three_ne_zero).1 ?_
  calc (2 ^ c.1 * (n + 2) ^ c.2) ^ 3 = (2 ^ 3) ^ c.1 * ((n + 2) ^ 3) ^ c.2 := by
        rw [mul_pow, pow_right_comm 2, pow_right_comm (n + 2)]
    _ ≤ ((3 + k) ^ 2) ^ c.1 * ((3 + k) ^ 4) ^ c.2 := by gcongr
    _ = (3 + k) ^ (2 * c.1 + 4 * c.2) := by rw [pow_add, pow_mul, pow_mul]
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)

variable {ι : Type} {α γ Λ I : ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Enc (I i)]
  [∀ i x, Enc (O i x)] [∀ i x, Dec (O i x)] [∀ i, Enc.Injective (I i)] {x : ∀ i, α i}

/-- Closing, for a talk in single words. An event of the text takes time polynomial in `b` and the length of the input,
if the answers lie in `ans b`; if all but `E` events are paid for by the queries, a run with `Q` queries takes `Q + 1`
times such a polynomial. -/
theorem exists_playing {t : ∀ i, Alg (Talk (Λ i) (I i) (O i)) (γ i)}
    {ans : ∀ i, ℕ → AllowedAnswers (Talk (Λ i) (I i) (O i))} {label : ∀ i, Heard (I i) (O i) → I i → Λ i}
    {u : ι → ℕ → ℕ} {E : ι × ℕ → ℕ} {d : ℕ}
    (h : Feas (untoldCtx (fun p : ι × ℕ => u p.1 p.2 + p.2) fun p => x p.1) (fun p => ans p.1 p.2) fun p => t p.1)
    (coins : ∀ i b n a, ans i b (.inl n) a)
    (read : PolyDec ((untoldCtx (fun p : ι × ℕ => u p.1 p.2 + p.2) fun p => x p.1).all fun p => I p.1) fun p =>
      O p.1.1 p.2.1) (narrow : ∀ i (y : I i), leafCount y ≤ 32)
    (hE : PBd (untoldCtx (fun p : ι × ℕ => u p.1 p.2 + p.2) fun p => x p.1) E) (labels : ∀ i, Labels (label i) (t i)) :
    ∃ᵈ s : Source × ℕ, ∀ i, (asker s).Plays (u i) (x i) (ans i) (label i) (t i) ∧
      ((∀ b, (t i).unpaid (ans i b) ((d * E (i, b) : ℝ≥0∞) • queryPrice) ≤ E (i, b)) →
        (asker s).Talks (u i) (x i) (ans i) (label i) d (t i)) := by
  let Γ := untoldCtx (fun p : ι × ℕ => u p.1 p.2 + p.2) fun p => x p.1
  let words (p : ι × ℕ) := spoken (ans p.1 p.2)
  have call := brisk_spell (Γ := Γ) (ans := fun p => ans p.1 p.2) (fun p => (t p.1).Asked (ans p.1 p.2)) read
  obtain ⟨_, each, steps⟩ := call.events
  obtain ⟨F, hF, most⟩ := each.of_ext h.asks
  have few (p : ι × ℕ) q o : (spell q).events (.on (words p)) ≤ F p :=
    (steps ⟨p, q, o⟩).trans (Nat.cast_le.2 (most p q o))
  have text := h.subst call.feas (fun p q _ => sure_spell (coins p.1 p.2) q) (by rintro p (n | y) <;> trivial)
  let sz i b := u i b + leafCount (x i)
  have le : (shown (fun p : ι × ℕ => x p.1) fun p => sz p.1 p.2 + p.2).Le Γ fun p => p :=
    .of_sz .inp (PBd.sz.of_le fun _ => (Nat.add_right_comm ..).le)
  obtain ⟨s, c, H⟩ := ((text.le le).big_given (M := 0) (fun _ _ _ => ⟨rfl, fun _ => rfl⟩)
    (PBd.sz.of_le fun _ => (Nat.le_add_left ..).trans (Nat.le_add_right ..))).exists_oracle
  have len : PBd Γ fun p => bitSize (x p.1) := .bitSize poly_untold.2
  obtain ⟨e, bound⟩ := ((len.add (.const 2)).add ((hF.add (.const 1)).mul (hE.add (.const 1)))).exists_le
  let C := (2 * c.1 + 4 * c.2) / 3 + 1 + e
  refine ⟨(s, C), fun i => ?_⟩
  have price b : Machine.roundsAt c (sz i b + b) * (bitSize (x i) + 2 + (F (i, b) + 1) * (E (i, b) + 1)) ≤
      (bitSize (x i) + u i b + b + 2) ^ C := by
    have short : leafCount (x i) ≤ bitSize (x i) := leafCount_le_length_bitsOf _
    have pos : 0 < leafCount (x i) := (enc (x i)).size_pos
    rw [Nat.add_right_comm (u i b)]
    exact (Nat.mul_le_mul (roundsAt_le (by omega) (by omega)) ((bound (i, b)).trans
      (Nat.pow_le_pow_left (show u i b + b + leafCount (x i) + 2 ≤ _ by omega) e))).trans_eq (pow_add ..).symm
  have acts b (K : AnswerLaw (64 * 1)) :=
    (H (i, b) 0 le_rfl).enacted K _ (good_keeping Machine.good_bitFn) (le_keeping Machine.good_bitFn)
  have possible b {K} := wp_possible (K := K) (labels i) (narrow i) (coins i b) (few (i, b))
  have plays : (asker (s, C)).Plays (u i) (x i) (ans i) (label i) (t i) := by
    refine ⟨fun Z m keeps => Priced.executes_fitting fun T goal fair no => ?_, fun b K keeps f T m g hg => ?_,
      fun b K keeps N finite events => ?_, fun b T m O r hr keeps cnt R some spaced => ?_,
      fun b T m O r hr keeps => ?_, fun b T m O r hr keeps => ?_, fun b => ?_⟩
    · obtain ⟨b, keeps⟩ := keeps goal no
      exact (H (i, b) 0 le_rfl).traced T goal fair _ (wp_along (labels i) (narrow i) keeps)
    · have mean := (acts b K).mean 0 (fun y tr => ⨅ _ : (t i).Out (ans i b) y, f y tr) T m g fun r y spelt =>
        le_add_left (le_iInf fun out => hg r y out spelt)
      have occurs : ((t i).subst spell).Sure (words (i, b)) ((t i).Out (ans i b)) :=
        .subst (sure_spell (coins i b)) fun _ => id
      have unpriced := possible b keeps 0 f
      simp only [mul_zero, zero_mul, zero_add, Fn.price_zero] at mean unpriced
      rw [wp_subst (t := (t i).subst unlabel)]
      exact mean.trans ((wp_mono_apply (good_keeping Machine.good_bitFn) (fun y out _ => iInf_le _ (occurs y out))
        []).trans unpriced)
    · exact vegas_of_enacted (acts b K) finite (fun y => (possible b keeps y 0).trans (events _))
        (mod_cast (Nat.mul_le_mul_left _ (by nlinarith)).trans (price b))
    · refine (((H (i, b) 0 le_rfl).timed (· <:+ r.side) ((r.side.length + 1) * (R + 1) * (F (i, b) + 1)) fun y =>
        (wp_paced (labels i) (narrow i) (coins i b) (few (i, b)) keeps some spaced y).trans_eq
          (by push_cast; rfl)).cost T m O r hr fun _ => id).trans (le_trans ?_ (Nat.mul_le_mul_left _ (price b)))
      obtain ⟨n, count⟩ : ∃ n, (r.side.length + 1) * (R + 1) = n + 1 := ⟨_, (Nat.succ_pred (by positivity)).symm⟩
      rw [count, mul_left_comm (n + 1)]
      exact Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (n * bitSize (x i)), Nat.zero_le (n * E (i, b))])
    · refine by_contra fun never => ?_
      have unseen l run (same : (Machine.exchanges (List.map (·.1) l)).reverse ++ [] = r.side) :=
        never ⟨l, shown_of_spell (narrow i) run, by simp [← same]⟩
      have free := wp_meeting (labels i) (narrow i) keeps (w := fun tr v => ⨅ _ : tr ≠ r.side, v)
        (fun _ _ _ le => iInf_mono fun _ => le) good_barred (fun _ _ => rfl) 0
      rw [Fn.price_zero, Fn.price_zero, wp_barred unseen fun _ _ _ => rfl] at free
      exact unseen [] ((closed_ghostDisplay _ 64).within.shown _).start
        ((H (i, b) 0 le_rfl).misses _ (ne_top_of_le_ne_top ENNReal.zero_ne_top free) T m O r hr rfl).symm
    · have free := (wp_meeting (labels i) (narrow i) keeps (w := fun _ v => v) (fun _ _ _ => id) good_following
        (fun _ _ => rfl) 0).trans (wp_meeting_le 0 0)
      rw [Fn.price_zero, refund_zero, wp_zero] at free
      refine ((H (i, b) 0 le_rfl).housed _ (ne_top_of_le_ne_top (by simp) free) T m O r hr fun _ => id).trans
        (le_trans ?_ (Nat.mul_le_mul_left 2 (price b)))
      rw [mul_left_comm 2]
      exact Nat.mul_le_mul_left _ (by dsimp only; nlinarith [Nat.zero_le (F (i, b) * E (i, b))])
    · exact finds_of_enacted (labels i) (narrow i) (coins i b) (few (i, b)) (acts b)
  refine ⟨plays, fun net => ?_⟩
  have time b Q : Machine.roundsAt c (sz i b + b) * (bitSize (x i) + 1 + ((F (i, b) + 1) * E (i, b) +
      (F (i, b) + 1) * (d * E (i, b)) * Q)) ≤ (d * Q + 1) * (bitSize (x i) + u i b + b + 2) ^ C := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (price b))
    rw [mul_left_comm (d * Q + 1)]
    exact Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (d * Q * bitSize (x i)), Nat.zero_le (d * Q * F (i, b))])
  have counted b {y Q on} := wp_counted (y := y) (Q := Q) (on := on) (labels i) (narrow i) (coins i b) (few (i, b))
    (c := d * E (i, b)) (Nat.cast_mul (α := ℝ≥0∞) d _ ▸ net b)
  refine ⟨plays, fun b T m O r hr keeps going Q asks ends => ?_, fun b on keeps zero => ?_⟩
  · refine (((H (i, b) 0 le_rfl).timed (· <:+ r.side) _ fun y => (counted b (Q := Q)
      (fun _ h => keeps.mono (log_base_suffix h)) asks fun _ _ _ l next heard goes => ?_).trans_eq
        (by push_cast; rfl)).cost T m O r hr fun _ => id).trans (time b Q)
    exact_mod_cast ends _ l ((List.suffix_cons ..).trans (log_base_suffix next)) heard goes
  · subst zero
    exact ((H (i, b) 0 le_rfl).timed _ ((F (i, b) + 1) * E (i, b)) fun y => (counted b (Q := ⊤) keeps tells_always
      fun _ _ _ _ _ _ _ => le_top).trans_eq (by simp)).mono (by simpa [asker] using time b 0)

/-- The same, if the bound for the events holds throughout. -/
theorem exists_talker {t : ∀ i, Alg (Talk (Λ i) (I i) (O i)) (γ i)}
    {ans : ∀ i, ℕ → AllowedAnswers (Talk (Λ i) (I i) (O i))} {label : ∀ i, Heard (I i) (O i) → I i → Λ i} {u : ι → ℕ}
    {E : ι × ℕ → ℕ} {d : ℕ}
    (h : Feas (untoldCtx (fun p : ι × ℕ => u p.1 + p.2) fun p => x p.1) (fun p => ans p.1 p.2) fun p => t p.1)
    (coins : ∀ i b n a, ans i b (.inl n) a)
    (read : PolyDec ((untoldCtx (fun p : ι × ℕ => u p.1 + p.2) fun p => x p.1).all fun p => I p.1) fun p =>
      O p.1.1 p.2.1) (narrow : ∀ i (y : I i), leafCount y ≤ 32)
    (hE : PBd (untoldCtx (fun p : ι × ℕ => u p.1 + p.2) fun p => x p.1) E)
    (net : ∀ p, (t p.1).unpaid (ans p.1 p.2) ((d * E p : ℝ≥0∞) • queryPrice) ≤ E p)
    (labels : ∀ i, Labels (label i) (t i)) :
    ∃ᵈ s : Source × ℕ, ∀ i, (asker s).Talks (fun _ => u i) (x i) (ans i) (label i) d (t i) := by
  obtain ⟨s, plays⟩ := exists_playing (u := fun i _ => u i) (d := d) h coins read narrow hE labels
  exact ⟨s, fun i => (plays i).2 fun b => net (i, b)⟩

/-! ## The same on long data -/

/-- A text that asks for no coin leaves no coin among the exchanges. -/
private theorem wp_silent {β : Type} {K : AnswerLaw 64} {u : Alg bitSig β} (quiet : u.Asks ⊤ (· ≠ none)) :
    u.wp (Machine.bitFn K) 0 (fun _ tr => ⨅ _ : tr.log = [], 0) [] = 0 := by
  refine le_zero_iff.1 ((wp_le_of_inv (fun tr : Transcript (oracleAndCoin 64) => tr.log = []) (good_on ⊤ 0) ?_ (g := 0)
    (fun _ _ _ silent => iInf_le _ silent) rfl).trans_eq wp_zero)
  rintro (_ | q) asked f tr silent
  · exact (quiet _ asked rfl).elim
  · exact PMF.tsum_mul_le fun a _ => le_trans (le_iSup₂_of_le (f := fun tr (_ : tr.log = []) => f (bitList a) tr)
      (⟨some none, _, a⟩ :: tr) silent le_rfl) (le_add_self.trans (Laws.le_fn_on (S := bitSig) (q := some q)
        (f := fun l => ⨆ (tr : Transcript (oracleAndCoin 64)) (_ : tr.log = []), f l tr) trivial))

/-- The program `P`, given `x`, carries out the text `t` in `N` steps, as long as the answers lie in `ans`. -/
structure TalksIn {α γ Λ I : Type} {O : I → Type} [Enc α] [Enc γ] [Enc I] [∀ x, Enc (O x)]
    (P : Prog Machine.Names Empty) (x : α) (ans : AllowedAnswers (Talk Λ I O)) (label : Heard I O → I → Λ) (N : ℕ)
    (t : Alg (Talk Λ I O) γ) : Prop where
  executes : ∀ (Z : Transcript (oracleAndCoin (64 * 1)) → Prop) m,
    (∀ goal, ¬Z goal → KeepsTo ans label (Transcript.base (goal.reverse : Transcript (oracleAndCoin 64))).log) →
    QL.Executes (oracleAndCoin (64 * 1)) ⊤ [(wordsOf x).length] (wordsOf x) P
      (((t.subst unlabel).Shown (askDisplay (fun _ => 32) _)).unless Z) (m := m)
      fun r o => ∀ y ∈ o, bitSize y < m → Says r y
  timed : ∀ on, (∀ tr, on tr → KeepsTo ans label tr.base.log) → Timed (L := 1) P x N on
  sure : t.Asks ⊤ (·.isRight) → ∀ K : AnswerLaw (64 * 1), (∀ tr, K.law.chance tr ≠ 0 → KeepsTo ans label tr.base.log) →
    ∀ T m (g : RunOutcome (oracleAndCoin (64 * 1)) m → ℝ≥0∞),
      (∀ r y, t.Out ans y → Machine.Agrees (true :: bitsOf y) r.out → r.side.log = [] → g r = 0) →
      K.law.mean P [(wordsOf x).length] T (wordsOf x) g = 0

omit [∀ i, Enc.Injective (I i)] in
/-- Closing, for a talk in single words by a text on long data. The input is short. -/
theorem exists_talksIn {t : ∀ i, Alg (Talk (Λ i) (I i) (O i)) (γ i)}
    {ans : ∀ i, AllowedAnswers (Talk (Λ i) (I i) (O i))} {label : ∀ i, Heard (I i) (O i) → I i → Λ i} {sz T : ι → ℕ}
    (h : Paced ((bare sz).ext α fun i a => a = x i) (fun _ => []) (fun p => T p.1) (fun p => T p.1) (fun p => ans p.1)
      fun p => t p.1)
    (hx : PBd (bare sz) fun i => leafCount (x i)) (coins : ∀ i n a, ans i (.inl n) a)
    (read : PolyDec (((bare sz).ext α fun i a => a = x i).all fun p => I p.1) fun p => O p.1.1 p.2.1)
    (small : Small (((bare sz).ext α fun i a => a = x i).query (fun p => Talk (Λ p.1) (I p.1) (O p.1))
      fun p => (t p.1).Asked (ans p.1)) (fun p => (Talk (Λ p.1.1) (I p.1.1) (O p.1.1)).Answer p.2.1)
      fun p => ans p.1.1 p.2.1)
    (narrow : ∀ i (y : I i), leafCount y ≤ 32) (labels : ∀ i, Labels (label i) (t i)) :
    ∃ᵈ (s : Tape.Source) (c : ℕ), ∀ i,
      TalksIn s.oracle (x i) (ans i) (label i) ((T i + 1) * (sz i + 2) ^ c) (t i) := by
  let Γ := (bare sz).ext α fun i a => a = x i
  have call := brisk_spell (Γ := Γ) (ans := fun p => ans p.1) (fun p => (t p.1).Asked (ans p.1)) read
  have text := h.subst_short (.feas call fun _ _ _ => ⟨rfl, fun _ => rfl⟩)
    (by rintro _ (_ | _) <;> exact ⟨rfl, fun _ => rfl⟩) small fun p q _ => sure_spell (coins p.1) q
  obtain ⟨u, n, big, time, costed⟩ := Paced.load (T := T) (M := fun i => T i) (ans := fun i => spoken (ans i))
    (f := fun i _ => (t i).subst spell) (Bead.var (V := fun _ => []) hx).lng hx text.tail
  obtain ⟨s, C, H⟩ := big.exists_oracle
  obtain ⟨c, hc⟩ := ((PBd.sz.roundsAt C).mul (hx.bitSize.add (.const 1))).exists_le
  obtain ⟨c', hc'⟩ := time.succ.exists_pow
  obtain ⟨E, -, events⟩ := h.events
  obtain ⟨F, -, few⟩ : ∃ F, PBd Γ F ∧ ∀ (p : Γ.ι) q, (t p.1).Asked (ans p.1) q →
      (spell q).events (.on (spoken (ans p.1))) ≤ F p := by
    obtain ⟨_, _, big, -, costed⟩ := h
    obtain ⟨A, hA, asks⟩ := big.asks
    obtain ⟨_, each, steps⟩ := call.events
    obtain ⟨F, hF, most⟩ := each.of_ext ⟨A, hA, fun p q o => (asks p q ((costed p).mimics.asked.2 o)).1⟩
    exact ⟨F, hF, fun p q o => (steps ⟨p, q, o⟩).trans (Nat.cast_le.2 (most p q o))⟩
  refine ⟨s, c' + c, fun i => ?_⟩
  obtain ⟨acts, timed, traced, -, -⟩ := H i (T i) le_rfl
  have same {ω} {m : Marking (ω → ℝ≥0∞)} {V : FnT _ ω} (good : V.Good (spoken (ans i))) f μ :=
    (costed i).mimics ω m V f μ good
  refine ⟨fun Z m keeps => Priced.executes_fitting fun T goal fair no => traced T goal fair _
    ((same Display.good_along ..).trans (wp_along (labels i) (narrow i) (keeps goal no))),
    fun on keeps => (timed on (n i) fun y => ?_).mono ?_, fun quiet K keeps T m g hg => le_zero_iff.1 ?_⟩
  · have free := wp_counted (y := 0) (c := 0) (Q := ⊤) (labels i) (narrow i) (coins i) (few ⟨i, _, rfl⟩)
      ((wp_unpaid_le (events ⟨i, _, rfl⟩) fun _ _ => le_rfl).trans_eq (zero_add _)) keeps tells_always
      fun _ _ _ _ _ _ _ => le_top
    simp only [Nat.cast_zero, zero_mul] at free
    refine (wp_price_le_add (good_keeping good_following) (costed i).events ..).trans ?_
    rw [same ((good_keeping good_following).price 0), le_zero_iff.1 free, add_zero]
  · rw [pow_add, ← mul_assoc, mul_comm (Machine.roundsAt ..)]
    refine le_trans ?_ (Nat.mul_le_mul (hc' i) (hc i))
    nlinarith [Nat.zero_le (n i * bitSize (x i) * Machine.roundsAt C (sz i))]
  · have mean := (acts K _ (good_keeping Machine.good_bitFn) (le_keeping Machine.good_bitFn)).mean 0
      (fun y tr => ⨅ (_ : (t i).Out (ans i) y) (_ : tr.log = []), 0) T m g fun r y spelt =>
        le_add_left (le_iInf₂ fun out silent => (hg r y out spelt silent).le)
    simp only [mul_zero, zero_mul, zero_add, Fn.price_zero] at mean
    have occurs : ((t i).subst spell).Sure (spoken (ans i)) ((t i).Out (ans i)) :=
      .subst (sure_spell (coins i)) fun _ => id
    have words : (((t i).subst unlabel).subst (inWords fun _ => 32)).Asks ⊤ (· ≠ none) := by
      rw [subst_subst]
      refine .subst_asked (ans := ⊤) (fun _ _ _ _ => trivial) ?_
      rintro (_ | _) asked
      exacts [absurd (quiet _ asked) nofun, (Asks.ask (S := bitSig) nofun).bind fun _ _ => .pure]
    have plain := wp_possible (labels i) (narrow i) (coins i) (few ⟨i, _, rfl⟩) keeps 0 fun _ tr => ⨅ _ : tr.log = [], 0
    simp only [zero_mul, Fn.price_zero] at plain
    exact (mean.trans_eq (same (good_keeping Machine.good_bitFn) ..)).trans
      ((wp_mono_apply (good_keeping Machine.good_bitFn) (fun y out _ => iInf_le _ (occurs y out)) []).trans
      (plain.trans_eq ((congrFun (wp_subst ..) _).symm.trans (wp_silent words))))

end Common

end QL

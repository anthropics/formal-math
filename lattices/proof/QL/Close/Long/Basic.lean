/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Stacks.Plain
import QL.Text.Alg.Compare.Costed
public import QLStatement.Base.Tie.Guest.Called
import QL.Run.Long.Rules.Call
import QL.Run.Long.Rules.Rename
import QL.Data.Basic.Prefix
public import QL.Host.Device.Input
import QL.Text.Alg.Loops.Counter
import QL.Text.Alg.Memory.Array.Basic
public import QL.Close.Long.Performs

/-! # From programs with stacks to the trusted machine -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg Tape Crypto
open Machine (roundsAt roundsAt_le_pow)

namespace Tape

/-- The deterministic program, with the subroutines `A false` and `A true`. -/
@[expose] def Source.either (s : Source) (A : Bool → Prog Empty Empty) : Prog Empty Empty :=
  s.prog fun b => closedC (A b).tame

/-- The program with coins, with the subroutine `A`. -/
@[expose] def Source.coinWith (s : Source) (A : CoinProgram) : CoinProgram := s.prog (extLend A.tame)

/-- The program with coins. -/
@[expose] def Source.coin (s : Source) : CoinProgram := s.coinWith .nil

theorem Source.classical_coinWith (s : Source) (A : CoinProgram) : (s.coinWith A).Classical :=
  s.classical_prog (classical_extLend A.classical_tame)

/-- Calls of a given program: its input, and the number of words of its output. -/
abbrev progSig (α β : Type) : Interface := bigSig (α × UnaryNumber) fun _ => β

/-- The laws of the outputs of `A`. -/
@[expose] def progLaws (A : CoinProgram) (α β : Type) [Enc α] [Enc β] : Laws (progSig α β) :=
  fun q : α × UnaryNumber => {μ : PMF β | ∀ y, (μ y).toReal = chance A q.1 (· = y)}

/-- The price of a call: one event, and the time `TA` of the given program. -/
noncomputable abbrev withCost {S₀ : Interface} {α β : Type} (TA : α → ℕ) : (S₀ ⊞ progSig α β).Query → ℝ≥0∞ :=
  Sum.elim 1 fun q : α × UnaryNumber => (TA q.1 + 1 : ℕ)

/-- The probabilities of the outputs of `P` on `x` are within the bounds that `t` has under the laws `L`. -/
@[expose] def Samples {S : Interface} {α β : Type} [Enc α] [Enc β] (P : CoinProgram) (x : α) (L : Laws S)
    (t : Alg S β) : Prop :=
  ∀ good, 1 - t.prob L (¬good ·) ≤ .ofReal (chance P x good) ∧ .ofReal (chance P x good) ≤ t.prob L good

section
variable {S : Interface} {α β : Type} [Enc α] [Enc β] {P : CoinProgram} {x : α} {L : Laws S} {t : Alg S β}

theorem Samples.mimic {ans} {u : Alg S β} (h : Samples P x L u) (same : Mimics ans u t)
    (supp : ∀ q a, L.ans q a → ans q a) : Samples P x L t := fun good =>
  same.prob supp _ ▸ same.prob supp _ ▸ h good

theorem Samples.le_chance (h : Samples P x L t) {good : β → Prop} {r : ℝ} (r₀ : 0 ≤ r)
    (hr : t.prob L (¬good ·) ≤ .ofReal r) : 1 - r ≤ chance P x good := by
  have total : 1 ≤ ENNReal.ofReal (chance P x good) + .ofReal r :=
    tsub_le_iff_right.1 ((tsub_le_tsub_left hr 1).trans (h good).1)
  rw [← ENNReal.ofReal_add (chance_nonneg ..) r₀, ENNReal.one_le_ofReal] at total
  linarith

theorem Samples.chance_eq (h : Samples P x L t) {μ : PMF β} (hμ : ∀ R, t.prob L R = .ofReal (μ.prob {y | R y}))
    (good : β → Prop) : chance P x good = μ.prob {y | good y} := by
  have upper : chance P x good ≤ μ.prob {y | good y} :=
    (ENNReal.ofReal_le_ofReal_iff (μ.pr_nonneg _)).1 (hμ good ▸ (h good).2)
  have lower : 1 - μ.prob {y | ¬good y} ≤ chance P x good := h.le_chance (μ.pr_nonneg _) (hμ (¬good ·)).le
  have total : μ.prob {y | good y} + μ.prob {y | ¬good y} = 1 := μ.pr_add_pr_compl _
  linarith

end

/-! ## Calls of a given program -/

/-- A program `A` that the host runs by the code `xc`; if `c`, the host also draws `coins`. -/
structure Helper (Ω : Type) where
  ar : Arity Ω Empty
  xc : Ext Ω
  A : Prog Ω Empty
  coins : ℕ → Comp ar.qsig (List Crypto.Word)
  c : Prop
  serves : ∀ N S, Lends xc (given A ar.qsig N S coins c) S
  length : (xc false).length + (xc true).length ≤ 500 + A.length

/-- The interface of the host. -/
abbrev Helper.Θ {Ω : Type} (H : Helper Ω) : QSig Ω Empty := H.ar.qsig

/-- The calls of the host, if the program takes time `N` and space `S`. -/
noncomputable abbrev Helper.outside {Ω : Type} (H : Helper Ω) (N S : ℕ) : Outside H.Θ := given H.A H.Θ N S H.coins H.c

/-- A deterministic program; no coins. -/
private abbrev Helper.det (A : Prog Empty Empty) : Helper Empty :=
  ⟨.empty, extDet A.tame, A, fun _ => .done [], False, lends_given_det A, length_extDet_tame A⟩

/-- A program with coins, and coins. -/
private noncomputable abbrev Helper.coin (A : CoinProgram) : Helper (Adjoin Empty) :=
  ⟨Arity.empty.withCoin, extLend A.tame, A, coinWords .empty, True, lends_given_coin A, length_extLend_tame A⟩

section
variable {S₀ : Interface} {α β γ : Type} {ans : AllowedAnswers (S₀ ⊞ progSig α β)} {t : Alg (S₀ ⊞ progSig α β) γ}
  {TA : α → ℕ} {N SA : ℕ}

/-- The time of the given program. -/
private def withPrice (β : Type) (TA : α → ℕ) : (S₀ ⊞ progSig α β).Query → ℝ≥0∞ :=
  Sum.elim (fun _ => 0) fun q : α × UnaryNumber => TA q.1

private theorem withPrice_le (TA : α → ℕ) (q : (S₀ ⊞ progSig α β).Query) : 1 + withPrice β TA q ≤ withCost TA q := by
  cases q
  · exact (add_zero _).le
  · exact ((add_comm ..).trans (Nat.cast_succ _).symm).le

private theorem withPrice_zero (q : (S₀ ⊞ progSig α β).Query) : 1 + withPrice β (fun q => 0 * TA q) q ≤ 1 := by
  cases q
  · exact (add_zero _).le
  · exact (congrArg (1 + ·) (Nat.cast_eq_zero.2 (zero_mul _))).trans_le (add_zero _).le

/-- A call takes at most the whole time. -/
theorem time_le_with (h : t.wp ((Laws.on ans).fn (withCost TA)) 1 0 ≤ N) (q : α × UnaryNumber)
    (o : t.Asked ans (.inr q)) : TA q.1 ≤ N :=
  Nat.le_of_succ_le (Nat.cast_le.1 ((o.le_wp_on (p := withCost TA)).trans h))

variable [Enc α] [Enc β] {Ω : Type}

/-- On every query of `t` the program `A` writes an allowed answer, in time `TA` and space `SA`. -/
abbrev Replies [DecidableEq Ω] (ar : Arity Ω Empty) (A : Prog Ω Empty) (ans : AllowedAnswers (S₀ ⊞ progSig α β))
    (t : Alg (S₀ ⊞ progSig α β) γ) (TA : α → ℕ) (SA : ℕ) : Prop :=
  ∀ q : α × UnaryNumber, t.Asked ans (.inr q) →
    TimeWithOracles ar A q.1 (TA q.1) (space := SA) fun y : β => ans (.inr q) y ∧ bitSize y < 64 * q.2.n

/-- The host reads at least as many words as the query asks for. -/
theorem le_words (k : Bool) (q : α × UnaryNumber) : q.2.n ≤ (progCall k q).2.1 := by
  have len := length_prefixCode (ofUnary q.2.n)
  simp only [progCall, size_ofUnary] at *
  omega

theorem lt_words {m : ℕ} {q : α × UnaryNumber} (short : m < 64 * q.2.n) (k : Bool) : m < 64 * (progCall k q).2.1 :=
  short.trans_le (Nat.mul_le_mul_left _ (le_words k q))

section
variable {G ω : Type} {Θ : QSig Ω Empty} {X : Outside Θ} {T : ℕ} {k : Bool} {q : α × UnaryNumber} {ok : β → Prop}
  {seen : β → Comp.Trace Θ → Prop} {good : G → List Bool → Prop} {g : G} {τ x : ℝ≥0∞}

/-- The bits begin with an output that is `ok`. -/
@[expose] def StartsWith (ok : β → Prop) (a : List Bool) : Prop := ∃ y, ok y ∧ true :: (enc y).prefixCode <+: a

variable (X T k q ok seen) in
/-- The call of kind `k` is allowed, takes the time `T`, and returns an output that is `ok` and `seen` in the run. -/
structure Fetched : Prop where
  allowed : X.ok k (enc q.1).prefixCode (progCall k q).2.1
  time : X.time k (enc q.1).prefixCode (progCall k q).2.1 ≤ T
  classical : (X.run k (enc q.1).prefixCode (progCall k q).2.1).Classical
  returns : ∀ es ws, (X.run k (enc q.1).prefixCode (progCall k q).2.1).Path es ws →
    ws.length = (progCall k q).2.1 ∧ ∃ y, (ok y ∧ seen y es) ∧ true :: bitsOf y <+: unpack ws

/-- A run as a guest is the run that the host sees. -/
theorem Returns.fetched {A : Prog Ω Empty} {u coins c} {S : ℕ}
    (h : Returns A Θ (wordsOf q.1) (progCall true q).2.1 u T (S + (wordsOf q.1).length)) (le : T ≤ N)
    (all : u.All fun es ws => ∃ y, (ok y ∧ seen y es) ∧ true :: bitsOf y <+: unpack ws) :
    Fetched (Tape.given A Θ N S coins c) T true q ok seen := by
  obtain ⟨allowed, run, time⟩ := (wordsOf_eq q.1 ▸ h).given (coins := coins) (c := c) le
  exact ⟨allowed, time, run ▸ h.classical, fun _ _ path => ⟨h.length (run ▸ path), all.path (run ▸ path)⟩⟩

theorem Fetched.stretch (h : Fetched X T k q ok seen) (u : ℕ) : Fetched (X.stretch u) (u * T) k q ok seen :=
  { h with time := Nat.mul_le_mul_left u h.time }

theorem Fetched.loud {ar : Arity Ω Empty} {X : Outside ar.qsig} {seen} (h : Fetched X T k q ok seen) :
    Fetched X.loud T k q ok fun y p => ∃ es, seen y es ∧ Machine.eventsOf 0 p = (Comp.Trace.exchanges es).map .call :=
  ⟨h.allowed, h.time, h.classical.mapNames _, fun _ ws path =>
    have ⟨es, inner, calls⟩ := calls_heard h.classical path
    (h.returns es ws inner).imp_right (.imp fun _ ⟨⟨fine, related⟩, start⟩ => ⟨⟨fine, es, related, calls⟩, start⟩)⟩

variable [Enc.Injective β] {_ : Marking (ω → ℝ≥0∞)} (h : Fetched X T k q ok seen) (begins : good g = StartsWith ok)
include h begins

/-- The call costs its time, and work that is linear in the query. -/
theorem Fetched.wp_le {V : FnT (effSig Θ) ω} (hV : V.Good ⊤) (le : τ ≤ x) (f μ) :
    (progServe g k β q).wp ((rawVal X V τ ⊤ good).price x) x f μ ≤ (1100 * ((seg (enc q)).length + 1) : ℕ) * x +
      (τ * T + Tape.val V (X.run k (enc q.1).prefixCode (progCall k q).2.1) (fun ws μ => said (f · μ) (unpack ws))
        μ) := by
  refine (prog_le hV le trivial h.allowed h.time (fun _ ha => (begins ▸ ha :).imp fun _ => And.right) f μ).trans
    (add_le_add_right (add_le_add_right (val_mono hV (fun es ws path _ => ?_) μ) _) _)
  obtain ⟨length, y, ⟨fine, -⟩, start⟩ := h.returns es ws path
  exact iInf₂_le length (begins ▸ ⟨y, fine, bitsOf_eq y ▸ start⟩)

omit begins [Enc.Injective β] in
/-- In the worst case the output is some object that is `ok`. -/
theorem Fetched.worst_le {f : β → ℝ≥0∞} {c} (le : ∀ y, ok y → f y ≤ c) :
    Tape.val (worst Θ) (X.run k (enc q.1).prefixCode (progCall k q).2.1) (fun ws _ => said f (unpack ws)) () ≤ c :=
  val_worst_le fun es ws path =>
    have ⟨_, y, ⟨fine, _⟩, start⟩ := h.returns es ws path
    (said_le start).trans (le y fine)

end

/-- The call is shown as `B` says, if `B` allows what is `seen`. -/
theorem Fetched.logged_le [Enc.Injective β] {G : Type} {ar : Arity Ω Empty} {X : Outside (Machine.Rec ar)} {T k}
    {q : α × UnaryNumber} {ok : β → Prop} {seen} (h : Fetched X T k q ok seen) {good : G → List Bool → Prop} {g}
    (begins : good g = StartsWith ok) {B : Behavior (Sight ar) β}
    (shown : ∀ y p ws l, (X.run k (enc q.1).prefixCode (progCall k q).2.1).Path p ws → seen y p →
      l.map (·.1) = Machine.eventsOf 0 p → B l (some y))
    {on goals} {_ : Marking (List (Sight ar) → ℝ≥0∞)} (x : ℝ≥0∞) (f μ) :
    (progServe g k β q).wp ((rawVal X (logging on goals) 0 ⊤ good).price x) x f μ ≤
      (1100 * ((seg (enc q)).length + 1) : ℕ) * x + B.worth ok ⊤ f μ := by
  refine (h.wp_le begins good_logging zero_le f μ).trans (add_le_add_right ?_ _)
  rw [zero_mul, zero_add]
  refine val_logging_le h.classical fun p ws l path events _ => ?_
  obtain ⟨-, y, ⟨fine, related⟩, start⟩ := h.returns p ws path
  exact (said_le start).trans
    (le_iSup₂_of_le y l (le_iSup_of_le ⟨fine, shown y p ws l path related events⟩ le_add_self))

variable {H : Helper Ω} {V : FnT (effSig H.Θ) Unit} {L : Laws (S₀ ⊞ progSig α β)} {τ : ℝ≥0∞} {K : ℕ}
  {h₀ : ∀ q, Alg (rawSig (S₀ ⊞ progSig α β).Query) (S₀.Answer q)}

/-- The given program writes an allowed answer. -/
@[expose] def progAnswers (ans : AllowedAnswers (S₀ ⊞ progSig α β)) : (S₀ ⊞ progSig α β).Query → List Bool → Prop :=
  Sum.elim (fun _ _ => True) fun q => StartsWith (β := β) (ans (.inr q))

/-- The calls of the first kind are answered by `h₀`, the others by the given program. -/
@[expose] noncomputable def withServe (h₀ : ∀ q, Alg (rawSig (S₀ ⊞ progSig α β).Query) (S₀.Answer q)) :
    ∀ q, Alg (rawSig (S₀ ⊞ progSig α β).Query) ((S₀ ⊞ progSig α β).Answer q) :=
  Sum.rec h₀ fun q => progServe (.inr q) true β q

private theorem Replies.words [DecidableEq Ω] {ar : Arity Ω Empty} {A : Prog Ω Empty} (h : Replies ar A ans t TA SA)
    {q : α × UnaryNumber} (o : t.Asked ans (.inr q)) :
    TimeWithOracles ar A q.1 (TA q.1) (space := SA) fun y :
      β => ans (.inr q) y ∧ bitSize y < 64 * (progCall true q).2.1 :=
  (h q o).mono le_rfl le_rfl fun _ hy => ⟨hy.1, lt_words hy.2 true⟩

/-- The exchanges of a call are those of a run of the given program. -/
private theorem Replies.fetched [DecidableEq Ω] (h : Replies H.ar H.A ans t TA SA) {q : α × UnaryNumber}
    (o : t.Asked ans (.inr q)) (le : TA q.1 ≤ N) :
    Fetched (β := β) (H.outside N SA) (TA q.1) true q (ans (.inr q)) fun y es => ∀ l : List (Sight H.ar),
      l.map (·.1) = (Comp.Trace.exchanges es).map .call → (Display.program H.A α β).call q l (some y) := by
  obtain ⟨u, returns, ran⟩ := (h.words o).ran
  refine returns.fetched le (ran.mono ?_)
  rintro es ws ⟨y, allowed, start, O, n, m, r, run, halted, spelt, side⟩
  exact ⟨y, ⟨allowed, fun l events => ⟨[], l, rfl, Machine.idle_nil, .inr ⟨y,
    ⟨returns.plain, O, n, m, r, run, halted, spelt, side ▸ events⟩, fun _ e => (Option.some.inj e).symm⟩⟩⟩, start⟩

/-- The steps for each bit of a call, if at most `K` coins are drawn at once. -/
abbrev callRate (K : ℕ) : ℕ := 64 * K + 1100

variable (H V L ans t N SA K h₀) in
/-- The valuation `V` of the machine is bounded by the laws `L`, on the calls of both kinds. -/
private structure Weighs : Prop where
  good : V.Good ⊤
  supp : ∀ q, ∀ μ ∈ L q, ∀ a, μ a ≠ 0 → ans q a
  left : ∀ u τ x, τ ≤ x → ∀ q, t.Asked ans (.inl q) → ∀ f,
    (h₀ q).wp ((rawVal ((H.outside N SA).stretch u) V τ ⊤ (progAnswers ans)).price x) x f () ≤
      callRate K * x + L.fn 0 (.inl q) (f · ())
  right : ∀ q : α × UnaryNumber, t.Asked ans (.inr q) → ∀ f : β → ℝ≥0∞,
    Tape.val V ((H.outside N SA).run true (enc q.1).prefixCode (progCall true q).2.1)
      (fun ws _ => said f (unpack ws)) () ≤
      L.fn 0 (.inr q) f

variable [SigBig S₀] [Enc.Injective β] [DecidableEq Ω] (hA : Replies H.ar H.A ans t TA SA)
  (fast : ∀ q : α × UnaryNumber, t.Asked ans (.inr q) → TA q.1 ≤ N)
include hA fast

/-- What the calls are worth; their time is counted `u` times. -/
private theorem Weighs.worth (J : Weighs ans t N SA H V L K h₀) (u : ℕ) :
    Worth ((H.outside N SA).stretch u) V τ ans t (withServe h₀) (rawAns (progAnswers ans)) (callRate K)
      (L.fn (τ • withPrice β fun y => u * TA y)).toT := by
  refine ⟨(Laws.good_of J.supp _).toT, rawVal _ V τ ⊤ (progAnswers ans), good_rawVal J.good, le_rawVal J.good,
    fun x hx => ?_⟩
  rintro (q | q) o f ⟨⟩
  · exact (J.left u τ x hx q o f).trans (add_le_add
      (mul_le_mul_left (Nat.cast_le.2 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) _) (Laws.fn_mono le_rfl zero_le))
  · exact (((hA.fetched o (fast q o)).stretch u).wp_le (good := progAnswers ans) (g := .inr q) rfl J.good hx f ()).trans
      (add_le_add
      (mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.le_add_left ..))) _)
      (add_le_add_right ((J.right q o fun y => f y ()).trans_eq (zero_add _)) _))

/-- The calls of the first kind are shown as `D₀` says, the others as calls of the given program. -/
private theorem displays_with {D₀ : Display S₀ (Sight H.ar)} (closed : D₀.Closed) (notes : D₀.note = Display.plain.note)
    (left : ∀ T on (_ : Marking (List (Sight H.ar) → ℝ≥0∞)) x q, t.Asked ans (.inl q) → ∀ f μ,
      (h₀ q).wp ((rawVal (H.outside N SA).loud (logging on T) 0 ⊤ (progAnswers ans)).price x) x f μ ≤
        callRate K * x + D₀.fn (fun q => ans (.inl q)) ⊤ q f μ) :
    Displays ⊤ (D₀.add (.program H.A α β)) ans (H.outside N SA) t (withServe h₀) (rawAns (progAnswers ans))
      (callRate K) := by
  have program : (Display.program (ar := H.ar) H.A α β).Closed := Machine.closed_onMachine fun _ =>
      Machine.closed_once _
  refine ⟨⟨Sum.rec closed.call program.call, closed.note, closed.records⟩, notes, fun T goal _ =>
    @Repays.mk _ _ _ _ _ _ _ _ _ _ _ _ _ (_) Display.good_fn ⟨rawVal _ _ 0 ⊤ (progAnswers ans),
      good_rawVal good_logging, le_rawVal good_logging, fun x _ => ?_⟩⟩
  rintro (q | q) o f μ
  · exact (left T _ _ x q o f μ).trans (add_le_add_left
      (mul_le_mul_left (Nat.cast_le.2 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) _) _)
  · exact ((hA.fetched o (fast q o)).loud.logged_le (good := progAnswers ans) (g := .inr q) rfl
      (fun _ _ _ l _ ⟨_, shown, calls⟩ events => shown l (events.trans calls)) x f μ).trans
      (add_le_add_left (mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.le_add_left ..))) _) _)

omit [SigBig S₀] [Enc.Injective β] in
/-- In the worst case the given program writes some allowed answer. -/
private theorem Weighs.worst (left : ∀ u τ x, τ ≤ x → ∀ q, t.Asked ans (.inl q) → ∀ f,
      (h₀ q).wp ((rawVal ((H.outside N SA).stretch u) (worst _) τ ⊤ (progAnswers ans)).price x) x f () ≤
        callRate K * x + (Laws.on ans).fn 0 (.inl q) (f · ())) : Weighs ans t N SA H (worst H.Θ) (.on ans) K h₀ :=
  ⟨good_worst, fun _ _ h => h, left, fun q o _ => (hA.fetched o (fast q o)).worst_le fun _ allowed =>
    (zero_add _).ge.trans (Laws.le_fn_on (ans := ans) (q := Sum.inr q) (p := 0) allowed)⟩

end

/-- The numbers of a program of length `len` with a subroutine of length `a` on an input of `n` bits: a round takes `ρ`
steps, an event `z` steps; `B` is the polynomial factor, `S` the bound for the memory. -/
structure Rates (len a n B S ρ z room : ℕ) : Prop where
  round_le : ρ ≤ z
  time_le : ∀ N, len + (n + 1) + 2 * (z * (N + n + 1)) ≤ (N + n + a + 1) * B
  space : len + room ≤ S

/-- The memory: the stacks of the text, whose height is bounded through `R`, the pointers, and the given program. -/
abbrev ownSpace (c : ℕ × ℕ) (s n R N a SA : ℕ) : ℕ := (R + n + (R + N + n).log2 + 1) * roundsAt c s + a + 3 * SA

end Tape

variable {ι : Type} {α β α' β' : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (α' i)] [∀ i, Enc (β' i)]
  [∀ i, Enc.Injective (β' i)] {x : ∀ i, α i} {sz T : ι → ℕ} {M : ι → ℕ∞}

/-- The program with the code `xc` for its calls, which cost `p` and take at most `N` steps each, under every valuation
by laws; `p₀` is the price if the time of the calls is not counted. -/
theorem Big.exists_served {S : ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {t : ∀ i, Alg (S i) (β i)} (h : Big (bare sz) (fun i => [enc (x i)]) M ans t)
    {G : ι → Type} {rans : ∀ i, AllowedAnswers (rawSig (G i))} {serve : ∀ i q, Alg (rawSig (G i)) ((S i).Answer q)}
    {a : ι → ℕ} (ha : PBd (bare sz) a) (server : Server (bare sz) (fun i => (t i).Asked (ans i)) rans serve)
    (sure : ∀ i q, (t i).Asked (ans i) q → (serve i q).Sure (rans i) (ans i q)) :
    ∃ᵈ (s : Tape.Source) (c : ℕ × ℕ), ∀ i (Ω : Type) (ar : Arity Ω Empty) (X : Outside ar.qsig) (xc : Ext Ω)
      (len R N SA : ℕ) (p₀ p : (S i).Query → ℝ≥0∞), Tape.Lends xc X SA →
      (xc false).length + (xc true).length ≤ 500 + len →
      (∀ b q n, X.ok b q n → X.time b q n ≤ N) → (∀ q, 1 + p₀ q ≤ 1) →
      Worth (X.stretch 0) (worst _) 1 (ans i) (t i) (serve i) (rans i) (a i)
        ((Laws.on (ans i)).fn ((1 : ℝ≥0∞) • p₀)).toT →
      M i ≤ R ∨ (t i).events (.on (ans i)) ≤ R →
      ∃ ρ z room : ℕ, Rates (s.prog xc).length len (bitSize (x i)) (roundsAt c (sz i))
          (ownSpace c (sz i) (bitSize (x i)) R N len SA) ρ z room ∧
        (∀ V L, V.Good ⊤ → (∀ τ, Worth X V τ (ans i) (t i) (serve i) (rans i) (a i) (L.fn (τ • p)).toT) →
          Valued (s.prog xc) room V (x i) L p (t i) ρ z) ∧
        ∀ [DecidableEq Ω] fair D, Displays fair D (ans i) X (t i) (serve i) (rans i) (a i) →
          Performs fair D (ans i) (s.prog xc) (x i) (t i) := by
  obtain ⟨s, c, ready⟩ := h.exists_performs ha server sure
  refine ⟨s, c, fun i Ω ar X xc len R N SA p₀ p serves code time free worstCase mem => ?_⟩
  have within (h : (t i).events (.on (ans i)) ≤ R) :
      Tape.Within (X.stretch 0) (ans i) (t i) (serve i) (rans i) (a i) R :=
    ⟨_, worstCase, fun y hy => (wp_price_le (p' := 1) (mod_cast hy) free).trans (mul_le_mul_right h _)⟩
  obtain ⟨ρ, z, room, one, round, short, event, space, priced, performs⟩ :=
    ready i _ _ _ xc SA serves R N time (mem.imp_right fun h => ⟨h, within h⟩)
  have pos : 1 ≤ z := one.trans round
  have length : (s.prog xc).length ≤ z + len :=
    (s.length_prog serves.tame code).trans (Nat.add_le_add_right short _)
  refine ⟨ρ, z, room, ⟨round, fun n => le_trans (by nlinarith) (Nat.mul_le_mul_left _ event), ?_⟩,
    fun V L good worth τ f => priced _ V τ _ f () good (worth _), fun fair D => (performs fair D).1⟩
  unfold ownSpace
  omega

/-- The program with a given subroutine `A`, whose calls take at most `N` steps, under every valuation by laws. -/
private theorem Big.exists_valued {S₀ : Interface} [InterfaceCode S₀] [SigBig S₀]
    {ans : ∀ i, AllowedAnswers (S₀ ⊞ progSig (α' i) (β' i))} {t : ∀ i, Alg (S₀ ⊞ progSig (α' i) (β' i)) (β i)}
    (h : Big (bare sz) (fun i => [enc (x i)]) M ans t)
    {h₀ : ∀ i q, Alg (rawSig (S₀ ⊞ progSig (α' i) (β' i)).Query) (S₀.Answer q)} {K : ι → ℕ}
    (hK : PBd (bare sz) K) (serve : Server (S := fun _ => S₀) (bare sz)
      (fun i q => (t i).Asked (ans i) (.inl q)) (fun i => rawAns (progAnswers (ans i))) h₀)
    (sure : ∀ i q, (h₀ i q).Sure (rawAns (progAnswers (ans i))) (ans i (.inl q))) :
    ∃ᵈ (s : Tape.Source) (c : ℕ × ℕ), ∀ i (Ω : Type) [DecidableEq Ω] (H : Helper Ω) (R N SA : ℕ) (TA : α' i → ℕ),
      Replies H.ar H.A (ans i) (t i) TA SA → (∀ q, (t i).Asked (ans i) (.inr q) → TA q.1 ≤ N) →
      Weighs (ans i) (t i) N SA H (worst H.Θ) (.on (ans i)) (K i) (h₀ i) →
      M i ≤ R ∨ (t i).events (.on (ans i)) ≤ R →
      ∃ ρ z room : ℕ, Rates (s.prog H.xc).length H.A.length (bitSize (x i)) (roundsAt c (sz i))
          (ownSpace c (sz i) (bitSize (x i)) R N H.A.length SA) ρ z room ∧
        (∀ V L, Weighs (ans i) (t i) N SA H V L (K i) (h₀ i) →
          Valued (s.prog H.xc) room V (x i) L (withPrice (β' i) TA) (t i) ρ z) ∧
        ∀ D, Displays ⊤ D (ans i) (H.outside N SA) (t i) (withServe (h₀ i)) (rawAns (progAnswers (ans i)))
          (callRate (K i)) → Performs ⊤ D (ans i) (s.prog H.xc) (x i) (t i) := by
  have both : Server (bare sz) (fun i => (t i).Asked (ans i)) (fun i => rawAns (progAnswers (ans i)))
      fun i => withServe (h₀ i) :=
    Server.add (Γ := bare sz) (S := fun _ => S₀) (S' := fun i => progSig (α' i) (β' i)) serve
      (.prog true fun _ _ _ _ h => ⟨(And.left h).le, (And.right h).imp fun _ h => h.2⟩)
  have sure' i q (_ : (t i).Asked (ans i) q) : (withServe (h₀ i) q).Sure (rawAns (progAnswers (ans i))) (ans i q) := by
    cases q
    exacts [sure i _, sure_progServe (β := β' i) fun _ h => h]
  obtain ⟨s, C, served⟩ := h.exists_served (((PBd.const 64).mul hK).add (.const 1100)) both sure'
  refine ⟨s, C, fun i Ω _ H R N SA TA hA fast worstCase mem => ?_⟩
  obtain ⟨ρ, z, room, rates, valued, performs⟩ := served i _ _ _ H.xc _ R N SA _ (withPrice (β' i) TA)
    (H.serves N SA) H.length time_given withPrice_zero (worstCase.worth hA fast 0) mem
  refine ⟨ρ, z, room, rates, fun V L weighs => valued V L weighs.good fun τ => ?_,
    fun D => performs ⊤ D⟩
  simpa only [Outside.stretch_one, one_mul] using weighs.worth (τ := τ) hA fast 1

namespace Tape

/-- The memory is cut by the time. -/
private theorem mem_or {S : Interface} {γ : Type} {ans : AllowedAnswers S} {t : Alg S γ} {M : ℕ∞} {N R : ℕ}
    (hN : t.events (.on ans) ≤ N) (h : min M N ≤ R) : M ≤ (min R N : ℕ) ∨ t.events (.on ans) ≤ (min R N : ℕ) := by
  have le : min M N ≤ (min R N : ℕ) := by
    rcases le_total R N with e | e <;> simp only [e, min_eq_left, min_eq_right]
    exacts [h, min_le_right ..]
  exact (min_le_iff.1 le).imp_right fun h => hN.trans (Nat.cast_le.2 (Nat.cast_le.1 h))

/-- The memory, if the time `N` bounds `R`. -/
private theorem space_le {c : ℕ × ℕ} {s S SA N n a : ℕ} :
    ownSpace c s n (min S N) N a SA ≤ (S + SA + a + n + (N + n).log2 + 1) * roundsAt (c.1 + 2, c.2) s := by
  have words : (min S N + N + n).log2 ≤ (N + n).log2 + 2 := Nat.log2_le_succ (by omega)
  have four : roundsAt (c.1 + 2, c.2) s = 4 * roundsAt c s := by unfold roundsAt; ring
  have one : 1 ≤ roundsAt c s := Nat.mul_pos c.1.two_pow_pos (Nat.pow_pos (by omega))
  calc _ ≤ (S + n + ((N + n).log2 + 2) + 1) * roundsAt c s + a * roundsAt c s + 3 * SA * roundsAt c s := by
        exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.le_mul_of_pos_right _ one))
          (Nat.le_mul_of_pos_right _ one)
    _ ≤ _ := by
        rw [four, ← add_mul, ← add_mul, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)

private theorem time_le {c : ℕ × ℕ} {s m : ℕ} : m * roundsAt c s ≤ m * roundsAt (c.1 + 2, c.2) s := by
  unfold roundsAt
  gcongr; omega

/-- The memory, if the time bounds that of the text. -/
theorem ownSpace_le {c : ℕ × ℕ} {s n R N a S W : ℕ} (h : R + N + n + a + 3 * S < W) :
    ownSpace c s n R N a S ≤ W * (3 * roundsAt c s) := by
  have one : 1 ≤ roundsAt c s := Nat.mul_pos c.1.two_pow_pos (Nat.pow_pos (by omega))
  have pointer := Nat.log2_le_self (R + N + n)
  calc _ ≤ 2 * W * roundsAt c s + W * roundsAt c s := by
        rw [ownSpace, add_assoc]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (le_trans (by omega) (Nat.le_mul_of_pos_right _ one))
    _ = _ := by ring

end Tape

section Det

variable {ans : ∀ i, AllowedAnswers (noInterface ⊞ progSig (α' i) (β' i))}
  {t : ∀ i, Alg (noInterface ⊞ progSig (α' i) (β' i)) (β i)}

/-- Closing, deterministic, with a given program `A` as a subroutine; a call costs the time of `A`. The number `R`
bounds the memory or the events of `t`. -/
theorem Big.exists_dtime_own (h : Big (bare sz) (fun i => [enc (x i)]) M ans t) :
    ∃ᵈ (s : Tape.Source) (c : ℕ × ℕ), ∀ (A : Prog Empty Empty) i (R N SA : ℕ) (TA : α' i → ℕ),
      Replies .empty A (ans i) (t i) TA SA →
      (t i).wp ((Laws.on (ans i)).fn (withCost TA)) 1 0 ≤ N → M i ≤ R ∨ (t i).events (.on (ans i)) ≤ R →
      DeterministicTime (s.detWith A) (x i) ((N + bitSize (x i) + A.length + 1) * roundsAt c (sz i) : ℕ)
        (space := ownSpace c (sz i) (bitSize (x i)) R N A.length SA) ((t i).Out (ans i)) ∧
      Performs ⊤ ((Display.plain (ar := .empty)).add
        (.program A (α' i) (β' i))) (ans i) (s.detWith A) (x i) (t i) := by
  obtain ⟨s, C, H⟩ := h.exists_valued (h₀ := fun _ q => q.elim) (.const 0) .none fun _ q => q.elim
  refine ⟨s, C, fun A i R N SA TA hA hN mem => ?_⟩
  have worstCase : Weighs (ans i) (t i) N SA (.det A) (worst _) (.on (ans i)) 0 fun q => q.elim :=
    .worst hA (time_le_with hN) fun _ _ _ _ q => q.elim
  obtain ⟨ρ, z, room, rates, valued, performs⟩ := H i _ (.det A) R N SA TA hA (time_le_with hN) worstCase mem
  have priced := (valued _ _ worstCase).time (fun _ _ h => h) rates.round_le (withPrice_le TA) hN
  have run := priced.timeWith (s.classical_detWith A) (p := 0) nofun (wt_length_wordsOf_le _)
  refine ⟨run.mono (Nat.cast_le.2 (le_trans ?_ (rates.time_le N))) (Nat.cast_le.2 rates.space) fun _ h => h,
    performs _ (displays_with (H := .det A) hA (time_le_with hN) closed_plain rfl
      fun _ _ _ _ (q : Empty) => q.elim)⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ one_le_two) _

/-- Closing, deterministic; at most `N` events. The memory `S` is any number above `M i` or `N`. -/
theorem Big.exists_dtime {t : ∀ i, Alg noInterface (β i)} (h : Big (bare sz) (fun i => [enc (x i)]) M (fun _ => ⊤) t) :
    ∃ᵈ (s : Tape.Source) (c : ℕ × ℕ), ∀ i (N S : ℕ), (t i).events (.on ⊤) ≤ N → min (M i) N ≤ S →
      DeterministicTime s.det (x i) ((N + bitSize (x i) + 1) * roundsAt c (sz i) : ℕ)
        (space := ((S + bitSize (x i) + (N + bitSize (x i)).log2 + 1) * roundsAt c (sz i) : ℕ)) ((t i).Out ⊤) ∧
      Performs ⊤ (.plain (ar := .empty)) ⊤ s.det (x i) (t i) := by
  obtain ⟨s, c, H⟩ :=
    (Big.inl (D := fun _ => progSig Bool Bool) (ans := fun _ => AllowedAnswers.add ⊤ fun _ _ => False)
      h).exists_dtime_own
  refine ⟨s, (c.1 + 2, c.2), fun i N S hN hS => ?_⟩
  obtain ⟨run, performs⟩ := H .nil i (min S N) N 0 (fun _ => 0) (fun _ o => have ⟨_, _, e⟩ := asked_subst o; nomatch e)
    ((wp_inl _).trans_le hN) (mem_or ((wp_inl _).trans_le hN) hS)
  exact ⟨run.mono (Nat.cast_le.2 time_le) (Nat.cast_le.2 space_le) fun _ => out_inl.1, performs.of_inl⟩

/-- Closing, deterministic. The memory `S` is any number above `M i` or `T i`. -/
theorem Lng.exists_dtime {f : ∀ i, β i} (h : Lng (bare sz) (fun i => [enc (x i)]) T M f) :
    ∃ᵈ (s : Tape.Source) (c : ℕ × ℕ), ∀ i (S : ℕ), min (M i) (T i) ≤ S →
      DeterministicTime s.det (x i) ((T i + bitSize (x i) + 2) * roundsAt c (sz i) : ℕ)
        (space := ((S + bitSize (x i) + (T i + 1 + bitSize (x i)).log2 + 2) * roundsAt c (sz i) : ℕ)) (· = f i) := by
  obtain ⟨s, c, H⟩ := h.big.exists_dtime
  refine ⟨s, c, fun i S hS => ?_⟩
  have mem : min (M i) (T i + 1 : ℕ) ≤ (S + 1 : ℕ) :=
    calc min (M i) (T i + 1 : ℕ) ≤ min (M i + 1) (T i + 1) := min_le_min le_self_add (Nat.cast_succ _).le
      _ = min (M i) (T i) + 1 := min_add_add_right ..
      _ ≤ _ := by push_cast; gcongr
  refine (H i (T i + 1) (S + 1) ((wp_charge ..).trans_le (by simp)) mem).1.mono
      (Nat.cast_le.2 (Nat.mul_le_mul_right _ ?_))
    (Nat.cast_le.2 (Nat.mul_le_mul_right _ ?_)) fun _ o => out_charge.1 o
  all_goals omega

end Det

section Coins

variable [∀ i, Enc.Injective (β i)] {ans : ∀ i, AllowedAnswers (coinSig ⊞ progSig (α' i) (β' i))}
  {t : ∀ i, Alg (coinSig ⊞ progSig (α' i) (β' i)) (β i)}

/-- At most `K` coins are drawn by the host. -/
private theorem coins_le {α β Ω ω : Type} [Enc β] {ans : AllowedAnswers (coinSig ⊞ progSig α β)} {Θ : QSig Ω Empty}
    {X : Outside Θ} {_ : Marking (ω → ℝ≥0∞)} {V : FnT _ ω} {τ y : ℝ≥0∞} {K n : ℕ} (hV : V.Good ⊤) (le : τ ≤ y)
    (small : n ≤ K) (ok : X.ok false [] n) (time : X.time false [] n = 0)
    (whole : ∀ es ws, (X.run false [] n).Path es ws → ws.length = n) (f μ) {c} (law : Tape.val V (X.run false [] n)
      (fun ws => f fun i : Fin n => (unpack ws).getD (64 * i) false) μ ≤ c) :
    (coinServe (.inl n) n).wp ((rawVal X V τ ⊤ (progAnswers ans)).price y) y f μ ≤ callRate K * y + c :=
  (coin_le (good := progAnswers ans) (g := .inl n) hV le trivial (fun _ => trivial) ok time whole f μ).trans (add_le_add
    (mul_le_mul_left (Nat.cast_le.2 (Nat.add_le_add (Nat.mul_le_mul_left 64 small) (by decide))) _) law)

/-- Closing, with coins and a given program `A` with coins as a subroutine. The number `R` bounds the memory or the
events of `t`. -/
theorem Big.exists_rtime_own (h : Big (bare sz) (fun i => [enc (x i)]) M ans t) (coins : ∀ i n a, ans i (.inl n) a) :
    ∃ᵈ (s : Tape.Source) (c : ℕ × ℕ), ∀ (A : CoinProgram) i (R N SA : ℕ) (TA : α' i → ℕ),
      Replies Arity.empty.withCoin A (ans i) (t i) TA SA →
      (t i).wp ((Laws.on (ans i)).fn (withCost TA)) 1 0 ≤ N → M i ≤ R ∨ (t i).events (.on (ans i)) ≤ R →
      RandomizedTime (s.coinWith A) (x i) ((N + bitSize (x i) + A.length + 1) * roundsAt c (sz i) : ℕ)
        (space := ownSpace c (sz i) (bitSize (x i)) R N A.length SA) ((t i).Out (ans i)) ∧
      Samples (s.coinWith A) (x i) (Laws.fair.add (progLaws A (α' i) (β' i))) (t i) ∧
      Performs ⊤ ((Display.coin (ar := .empty)).add
        (.program A (α' i) (β' i))) (ans i) (s.coinWith A) (x i) (t i) := by
  obtain ⟨K, hK, asks⟩ := h.asks
  obtain ⟨s, C, H⟩ := h.exists_valued (h₀ := fun _ n => coinServe (.inl n) n) hK
    (Server.coin (Γ := bare sz) (rans := fun i => rawAns (progAnswers (ans i))) (g := fun _ => Sum.inl)
      fun _ _ _ _ h => (And.left h).le) fun _ _ _ _ => coins ..
  refine ⟨s, C, fun A i R N SA TA hA hn mem => ?_⟩
  have hN := time_le_with hn
  let L := Laws.fair.add (progLaws A (α' i) (β' i))
  have few n (o : (t i).Asked (ans i) (.inl n)) : n ≤ K i := le_trans (by simp [InterfaceCode.q]; omega) (asks i _ o).1
  let X := (Helper.coin A).outside N SA
  let L' : Laws (coinSig ⊞ progSig (α' i) (β' i)) := fun q => L q ∩ Laws.on (ans i) q
  have worstCase : Weighs (ans i) (t i) N SA (.coin A) (worst _) (.on (ans i)) (K i) fun n => coinServe (.inl n) n :=
    .worst (H := .coin A) hA hN fun u _ _ le n o f => coins_le (X := X.stretch u) good_worst le (few n o) ⟨trivial, rfl⟩
      (mul_zero u) (fun _ _ => length_coinWords _) f () (val_worst_le fun _ _ _ =>
        le_add_self.trans (Laws.le_fn_on (ans := ans i) (q := Sum.inl n) (f := (f · ())) (coins i n _)))
  have meanCase : Weighs (ans i) (t i) N SA (.coin A) fair L' (K i) fun n => coinServe (.inl n) n := by
    refine ⟨good_fair, fun _ _ h => h.2, fun u _ _ le n o f => ?_, fun q o f => ?_⟩
    · refine coins_le (X := X.stretch u) good_fair le (few n o) ⟨trivial, rfl⟩ (mul_zero u)
        (fun _ _ => length_coinWords _) f () ?_
      exact (val_fair_coins n (f · ())).trans_le
        ((zero_add _).ge.trans (Laws.le_fn (L := L') (q := Sum.inl n) (p := 0) ⟨rfl, fun _ _ => coins ..⟩))
    · obtain ⟨v, run, -, ν, law, supp, mean⟩ := RandomizedTime.returns (hA.words o)
      rw [wordsOf_eq] at run
      rw [(run.given (coins := coinWords .empty) (c := True) (hN q o)).2.1]
      exact (mean f).trans ((zero_add _).ge.trans (Laws.le_fn (L := L') (q := Sum.inr q) (p := 0) ⟨law, supp⟩))
  obtain ⟨ρ, z, room, rates, valued, performs⟩ := H i _ (.coin A) R N SA TA hA hN worstCase mem
  have mean := valued _ _ meanCase
  have plain := s.classical_coinWith A
  have ends := mean.time (fun _ _ h => h.2) rates.round_le (withPrice_le TA)
    ((wp_mono_laws (fun _ => Set.inter_subset_right) le_rfl le_rfl).trans hn)
  have sub q : L' q ⊆ L q := Set.inter_subset_left
  refine ⟨?_, fun good => ⟨(mean.prob sub (¬good ·)).le_chance plain ends, (mean.prob sub good).chance_le⟩,
    performs _ (displays_with (H := .coin A) hA hN closed_coin rfl fun _ _ _ y n o f μ =>
      coins_le (X := X.loud) good_logging zero_le (few n o) ⟨trivial, rfl⟩ rfl (fun _ _ path => (coins_heard path).2)
        f μ (val_logging_coins n (coins i n) f μ))⟩
  exact (((valued _ _ worstCase).time (fun _ _ h => h) rates.round_le (withPrice_le TA) hn).timeWith plain coin_price
    (wt_length_wordsOf_le _)).mono (Nat.cast_le.2 (rates.time_le N)) (Nat.cast_le.2 rates.space) fun _ h => h

variable {t : ∀ i, Alg coinSig (β i)}

/-- No program is called. -/
private abbrev coinAns : AllowedAnswers (coinSig ⊞ progSig Bool Bool) := AllowedAnswers.add ⊤ fun _ _ => False

private theorem not_asked_inl {γ : Type} {t : Alg coinSig γ} {q} : ¬t.inl.Asked coinAns (.inr q) := fun o =>
  have ⟨_, _, e⟩ := asked_subst o; nomatch e

private theorem Tape.Samples.of_inl {α β : Type} [Enc α] [Enc β] {P : CoinProgram} {x : α} {t : Alg coinSig β} {L}
    (h : Samples P x (Laws.fair.add L) (t.inl (S' := progSig Bool Bool))) : Samples P x .fair t := fun good =>
  have e (R : β → Prop) : (t.inl (S' := progSig Bool Bool)).prob (Laws.fair.add L) R = t.prob .fair R := wp_inl _
  e _ ▸ e _ ▸ h good

/-- Closing, with coins; at most `N` events in every execution. -/
theorem Big.exists_rtime (h : Big (bare sz) (fun i => [enc (x i)]) M (fun _ => ⊤) t) :
    ∃ᵈ (s : Tape.Source) (c : ℕ × ℕ), ∀ i (N S : ℕ), (t i).events (.on ⊤) ≤ N → min (M i) N ≤ S →
      RandomizedTime s.coin (x i) ((N + bitSize (x i) + 1) * roundsAt c (sz i) : ℕ)
        (space := ((S + bitSize (x i) + (N + bitSize (x i)).log2 + 1) * roundsAt c (sz i) : ℕ)) ((t i).Out ⊤) ∧
      Samples s.coin (x i) .fair (t i) ∧ Performs ⊤ (.coin (ar := .empty)) ⊤ s.coin (x i) (t i) := by
  obtain ⟨s, c, H⟩ := (Big.inl (ans := fun _ => coinAns) h).exists_rtime_own fun _ _ _ => trivial
  refine ⟨s, (c.1 + 2, c.2), fun i N S hN hS => ?_⟩
  obtain ⟨run, samples, performs⟩ := H .nil i (min S N) N 0 (fun _ => 0) (fun _ o => (not_asked_inl o).elim)
    ((wp_inl _).trans_le hN) (mem_or ((wp_inl _).trans_le hN) hS)
  exact ⟨run.mono (Nat.cast_le.2 time_le) (Nat.cast_le.2 space_le) fun _ => out_inl.1, samples.of_inl,
    performs.of_inl⟩

end Coins

end QL

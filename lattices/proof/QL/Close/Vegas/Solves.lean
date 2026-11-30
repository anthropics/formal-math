/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Series.Basic
public import QL.Run.Texts.Sampling
public import QLStatement.Base.Tie.Text.Vegas
import QL.Text.Alg.Vegas.Composition
import QL.Text.Alg.Runs.Attained
import QL.Text.Alg.Law.Weights
public import QL.Text.Alg.Compare.Alike
import QL.Text.Alg.Hosted.Attempted
import QL.Text.Alg.Value.Always
public import QL.Num.Series.Extended

/-! # Programs that solve a problem in an expected number of steps, and their composition

These are P01 Definition 9.7 and P01 Lemma 23.3 for the tree machine. Its steps are counted by the rounds of a text
(`Takes`), so that the lemma applies to them. -/

public section

open scoped ENNReal Topology

/-! ## P01 Lemma 23.3 for the bounds `Sure` and `events`

These bounds are the suprema over the oracles with history. The queries that no oracle of a class can answer are removed
first: such a call ends the execution. -/

namespace QL.Counting

open Alg

variable {S S' : Interface} {α : Type}

/-- The queries that an oracle with laws in `M` can answer. -/
private abbrev Live (M : Laws S) : Interface := ⟨{q // (M q).Nonempty}, fun q => S.Answer q.1⟩

private def live (M : Laws S) : Laws (Live M) := fun q => M q.1

open Classical in
private noncomputable def try₀ (M : Laws S) (w : S.Query → ℕ) (q : S.Query) : Alg (Live M) (Option (S.Answer q)) :=
  if h : (M q).Nonempty then (ask (S := Live M) ⟨q, h⟩).bind fun a => .pure (some a)
    else (ticks (w q)).bind fun _ => .pure none

/-- The answer `none` stands for the end of the execution within a call. -/
private abbrev Opt (S : Interface) : Interface := ⟨S.Query, fun q => Option (S.Answer q)⟩

private noncomputable def try₁ (M : Laws S) (w : S.Query → ℕ) :
    ∀ q : (S ⊞ S').Query, Alg (Live M ⊞ Opt S') (Option ((S ⊞ S').Answer q))
  | .inl q => (try₀ M w q).inl
  | .inr q => ask (S := Live M ⊞ Opt S') (.inr q)

private def opt (cor : AllowedAnswers S') : AllowedAnswers (Opt S') := fun q o => ∀ a, o = some a → cor q a

variable {M : Laws S} {w : S.Query → ℕ} {cor : AllowedAnswers S'} {t : Alg (S ⊞ S') α}
  {h : ∀ q : S'.Query, Alg S (S'.Answer q)} {ok : S'.Query → Prop}

private theorem out_try₀ {q a} : (try₀ M w q).Out (live M).ans (some a) ↔ M.ans q a := by
  unfold try₀
  split_ifs with e
  · simp [Laws.ans, live]
  · simpa using fun ⟨μ, hμ, _⟩ => e ⟨μ, hμ⟩

private theorem wp_try₀ (c q f) :
    (try₀ M w q).wp ((live M).fn fun q => w q.1 * c) c (·.elim 0 f) = M.fn (fun q => w q * c) q f := by
  unfold try₀
  split_ifs with e
  · rfl
  · simp [Laws.fn, Set.not_nonempty_iff_eq_empty.1 e, wp_ticks]

private theorem out_try₁ : ∀ q a, (try₁ M w q).Out ((live M).add (.on (opt cor))).ans (some a) → M.ans.add cor q a
  | .inl _, _, o => out_try₀.1 (out_inl.1 o)
  | .inr _, a, o => (Laws.ans_on (ans := opt cor)).1 o a rfl

private theorem elim_zero : (fun o : Option α => o.elim 0 0) = (0 : Option α → ℝ≥0∞) :=
  funext fun o => by cases o <;> rfl

private theorem wp_live₀ (c) (u : Alg S α) :
    (u.attempted (try₀ M w)).wp ((live M).fn fun q => w q.1 * c) c 0 = u.wp (M.fn fun q => w q * c) c 0 := by
  simp only [wp_attempted, wp_try₀, Pi.zero_def]

private theorem wp_live₁ (c) (p : S'.Query → ℝ≥0∞) :
    (t.attempted (try₁ M w)).wp (((live M).add (.on (opt cor))).fn (Sum.elim (fun q => w q.1 * c) p)) c 0 ≤
      t.wp ((M.add (.on cor)).fn (Sum.elim (fun q => w q * c) p)) c 0 := by
  rw [wp_attempted]
  refine wp_mono_fn (Laws.good ..) le_rfl ?_
  rintro (q | q) - f
  · exact ((wp_inl _).trans (wp_try₀ c q f)).le
  · refine Laws.fn_le_const ?_
    rintro (_ | a) o
    exacts [zero_le, (le_add_self.trans (Laws.le_fn_on (ans := cor) (p := 0) (q := q) (f := f)
      ((Laws.ans_on (ans := opt cor)).1 o a rfl))).trans_eq (zero_add _)]

private theorem asks_live (h₃ : t.Asks (M.ans.add cor) (Sum.elim ⊤ ok)) (O : (Live M ⊞ Opt S').Oracle)
    (hO : ∀ k q, O k q ∈ (Laws.on (live M).ans).add (.on (opt cor)) q) (n x)
    (hx : (t.attempted (try₁ M w)).run O n [] 0 x ≠ 0) (q a) (e : ⟨.inr q, a⟩ ∈ x.history) : ok q := by
  obtain ⟨q' | q', o, o'⟩ := asks_attempted _ ((asked_of_run hO hx e).resolve_left nofun)
  · obtain ⟨_, -, ⟨⟩⟩ := asked_subst o'
  · cases o'
    refine h₃ _ (o.mono fun q a e => out_try₁ q a (e.mono ?_))
    rintro (q | q) a
    exacts [(Laws.ans_on (ans := (live M).ans)).1, id]

private theorem sure_live {q} (hs : (h q).Sure M.ans (cor q)) :
    ((h q).attempted (try₀ M w)).Sure (live M).ans (opt cor q) := by
  rintro _ o a rfl
  exact hs a ((out_attempted.1 o).mono fun _ _ => out_try₀.1)

/-- P01 Lemma 23.3, the outputs, by the first part of its proof. -/
theorem sure_cut {ans : AllowedAnswers S} {P : α → Prop} (h₁ : t.Sure (ans.add cor) P)
    (h₃ : t.Asks (ans.add cor) (Sum.elim ⊤ ok)) (h₃' : ∀ q, ok q → (h q).Sure ans (cor q)) :
    (t.answer h).Sure ans P := by
  have on : (Laws.on ans).ans = ans := funext₂ fun _ _ => propext Laws.ans_on
  have := Alg.sure_of_run (ans := fun q : (Live (.on ans)).Query => ans q.1) (fun q => q.2)
    fun O hO n => out_cut (t := t.attempted (try₁ (.on ans) 0))
      (h := fun q : (Opt S').Query => (h q).attempted (try₀ (.on ans) 0))
      (P := fun o => ∀ a, o = some a → P a) (fun _ => ()) (fun _ => ⟨none, nofun⟩)
      (fun O hO n x o hx e a ha => h₁ a (on ▸ (out_attempted.1 (ha ▸ out_of_run hO hx e)).mono out_try₁))
      (fun O hO => asks_live (on.symm ▸ h₃) O fun k => fun
        | .inl q => fun a ha => ⟨_, hO k (.inl q), ha⟩
        | .inr q => hO k (.inr q))
      (fun q o O hO _ _ _ _ _ hx e => sure_live (on.symm ▸ h₃' q o) _ (out_of_run hO hx e)) O hO n [] 0
  have out q a (o : ans q a) : (try₀ (.on ans) 0 q).Out (fun q : (Live (.on ans)).Query => ans q.1) (some a) :=
    (out_try₀.2 (on.symm ▸ o)).mono fun q _ => (Laws.ans_on (ans := ans) (q := q.1)).1
  refine fun a o => this _ (out_subst.2 (out_attempted.2 ((out_subst.1 o).mono ?_))) a rfl
  rintro (q | q) a o
  · exact out_inl.2 (out q a o)
  · exact have ⟨u, _, o⟩ := o; ⟨u, out_tick, out_attempted.2 (o.mono out)⟩

private theorem cast_calls {ι : Type} [DecidableEq ι] (kind : S'.Query → ι) (i) (x : Run (S ⊞ S') α) :
    (calls kind i x.history : ℝ≥0∞) = x.cost (Sum.elim (fun _ => 0) fun q => if kind q = i then 1 else 0) 0 0 := by
  simp only [Run.cost, mul_zero, add_zero, congrFun elim_zero, Pi.zero_apply]
  induction x.history with
  | nil => simp [calls]
  | cons e k ih => obtain ⟨_ | _, _⟩ := e <;> simp [calls, ih, add_comm]

/-- P01 Lemma 23.3, the calls and rounds of loops; a call `q` to `S` counts as `w q` steps. The number of calls to `S'`
is at most the number of steps outside them. -/
theorem price_cut (w : S.Query → ℕ) {T₀ T : ℝ≥0∞} (pos : T₀ ≠ 0)
    (h₂ : t.wp ((M.add (.on cor)).fn (Sum.elim (w ·) 1)) 1 0 ≤ T₀) (h₃ : t.Asks (M.ans.add cor) (Sum.elim ⊤ ok))
    (h₃' : ∀ q, ok q → (h q).Sure M.ans (cor q) ∧ (h q).wp (M.fn (w ·)) 1 0 ≤ T) :
    (t.answer h).wp (M.fn (w ·)) 1 0 ≤ T₀ * (1 + T) := by
  obtain top | fin := eq_or_ne (T₀ * (1 + T)) ⊤
  · exact top ▸ le_top
  have finT : T ≠ ⊤ := fun e => fin (by simp [e, pos])
  let kind : S'.Query → Unit := fun _ => ()
  have h₂' (i) : t.wp ((M.add (.on cor)).fn (Sum.elim 0 fun q => if kind q = i then 1 else 0)) 0 0 ≤ T₀ :=
    (wp_mono_laws (fun _ => le_rfl) (by rintro (q | q) <;> simp) zero_le_one).trans h₂
  have one : (fun q => (w q : ℝ≥0∞)) = fun q => (w q : ℝ≥0∞) * 1 := funext fun _ => (mul_one _).symm
  rw [mul_one_add] at fin ⊢
  rw [one] at h₂ h₃' ⊢
  have cut : LasVegas (live M).ans (live M) (fun q => w q.1)
      ((t.attempted (try₁ M w)).answer fun q : (Opt S').Query => (h q).attempted (try₀ M w))
        ⊤ (T₀ + ∑ _ : Unit, T₀ * T) := by
    refine composition (Live M) (Opt S') _ _ _ _ _ _ _ kind (opt cor) ok _ _ (fun _ => T₀) (fun _ => T)
      ⟨fun q => ⟨fun μ hμ a ha => ⟨μ, hμ, ha⟩, q.2⟩, fun _ _ => ⟨none, nofun⟩, fun _ _ _ _ _ _ _ => trivial,
        fun O hO n => ⟨?_, fun i => ?_⟩, asks_live h₃,
        fun q o => .of_wp (sure_live (h₃' q o).1) (by simpa using (wp_live₀ 1 _).trans_le (h₃' q o).2) finT⟩
      (by simpa using fin)
    · refine le_trans (le_of_eq ?_) (((expectation_le_wp (n := n) (h := []) (r := 0) hO _ 1 0).trans
        (add_le_add_right ((wp_live₁ 1 1).trans h₂) _)).trans_eq (by simp))
      simp only [cast_steps]
      congr! 3 with x
      congr 1
      funext q
      cases q <;> simp
    · simpa [cast_calls] using (expectation_le_wp (n := n) (h := []) (r := 0) hO _ 0 0).trans
        (add_le_add_right ((wp_live₁ (w := w) 0 _).trans (c := T₀) (by simp only [mul_zero]; exact h₂' i)) _)
  refine le_trans (le_of_eq ?_) (Alg.wp_le_of_run (L := live M) (p := fun q : (Live M).Query => w q.1 * 1) (τ := 1)
    (f := 0)
    (t := (t.attempted (try₁ M w)).answer fun q : (Opt S').Query => (h q).attempted (try₀ M w))
      (fun q => q.2) fun O hO n =>
      le_trans (by simp [cast_steps]) ((cut.steps O hO n [] 0).trans_eq (by simp [cost])))
  rw [Alg.answer, Alg.answer, wp_subst, wp_subst, wp_attempted]
  congr 1
  funext q f
  obtain q | q := q
  · exact ((wp_inl _).trans (wp_try₀ (M := M) 1 q f)).symm
  · refine (wp_tick _).trans (.symm ((wp_tick _).trans ?_))
    exact congrArg _
      ((wp_attempted ..).trans (by simp only [Option.elim_none, Option.elim_some, Pi.zero_apply, wp_try₀]))

end QL.Counting

namespace QL

open QL.BinaryTree Alg Filter

/-! ## Texts with further rounds -/

namespace Alg

variable {S : Interface} {α : Type}

/-- The text `t` with `K` further rounds before each call and in each round of a loop. -/
private def slow (K : ℕ) : {α : Type} → Alg S α → Alg S α
  | _, .pure a => .pure a
  | _, .note v => .note v
  | _, .ask q => (ticks K).bind fun _ => .ask q
  | _, .bind t k => (slow K t).bind fun a => slow K (k a)
  | _, .loop b s => .loop (fun s => (ticks K).bind fun _ => slow K (b s)) s

private theorem wp_slow {V : Type} [CompleteLattice V] [HAdd ℝ≥0∞ V V] [Payoff V] {_ : Marking V} (E : Fn S V) (τ)
    (K : ℕ) (t : Alg S α) (f) :
    (slow K t).wp E τ f = t.wp (E.price (K * τ)) ((K + 1) * τ) f := by
  induction t with
  | pure | note => rfl
  | ask => exact wp_ticks ..
  | bind t k ih ih' => simp only [slow, wp_bind, ih, ih']
  | loop b s ih => simp only [slow, wp, wp_ticks, ih, add_one_mul, add_comm _ τ, Payoff.add_assoc]

end Alg

/-- A class of oracles: the answers of all of them, the laws of those for which expectations are bounded, and the number
of further steps that a call counts for. -/
structure Oracles (S : Interface) [InterfaceCode S] : Type where
  ans : AllowedAnswers S
  laws : Laws S
  price : S.Query → ℕ
  le : ∀ q a, laws.ans q a → ans q a
  price_le : ∀ q, price q ≤ (InterfaceCode.q q).size

variable {S S' : Interface} [InterfaceCode S] [InterfaceCode S'] {α β : Type} [Enc α] [Enc β]

/-- The sampling oracles and the Gaussian ones for the constant `c_s`; a request for random bits counts as their
number. -/
@[expose, reducible] noncomputable def gaussian (cs : ℕ) : Oracles SamplingAndCoins where
  ans := baseAns cs
  laws := gaussBits cs
  price := Sum.elim 0 id
  le := gaussBits_ans cs
  price_le
    | .inl _ => Nat.zero_le _
    | .inr n => (Nat.le_succ n).trans ((BinaryTree.size_ofUnary n).ge.trans (Nat.le_add_left ..))

namespace Oracles

/-- With a further oracle, whose answers are correct and may depend on the history. -/
@[expose, reducible] def add (𝒪 : Oracles S) (cor : AllowedAnswers S') : Oracles (S ⊞ S') where
  ans := 𝒪.ans.add cor
  laws := 𝒪.laws.add (.on cor)
  price := Sum.elim 𝒪.price 0
  le := Laws.ans_add_on 𝒪.le
  price_le
    | .inl q => (𝒪.price_le q).trans (Nat.le_add_left ..)
    | .inr _ => Nat.zero_le _

/-- The expected number of steps that the calls and the rounds of loops of `t` count for. -/
@[expose] noncomputable def cost (𝒪 : Oracles S) {α : Type} (t : Alg S α) : ℝ≥0∞ :=
  t.wp (𝒪.laws.fn fun q => (1 + 𝒪.price q : ℕ)) 1 0

theorem events_le_cost (𝒪 : Oracles S) {α : Type} (t : Alg S α) : t.events 𝒪.laws ≤ 𝒪.cost t :=
  wp_mono_laws (fun _ => le_rfl) (fun _ => by simp) le_rfl

/-- If no call has a price above `K`, an event counts for at most `K + 1` steps. -/
theorem cost_le {𝒪 : Oracles S} {α : Type} {t : Alg S α} {K : ℕ} (h : t.Asks 𝒪.ans (𝒪.price · ≤ K)) :
    𝒪.cost t ≤ (K + 1) * t.events 𝒪.laws := by
  refine wp_le_mul_events (by simp) fun q o => ?_
  simpa [add_comm] using Nat.cast_le.2 (Nat.succ_le_succ (h q (o.mono 𝒪.le)))

end Oracles

/-- The text `u` makes a round for every step of the program `c` on `x` outside the calls, however these are answered
within `ans`; the instruction that makes a call is one step. -/
@[expose] def CountsSteps (ans : AllowedAnswers S) (c x : BinaryTree) (u : Alg S α) : Prop :=
  ∀ W κ E, E.Good ans → Answers W κ E → ∀ n k, W.T n (κ ⫶ x) (c ⫶ k) ≤ u.wp E W.τ fun a => W.T n (enc a) k

/-- The program `c` carries out `t` on `x` for all answers in `ans`, and the expected number of its steps outside the
calls is at most `T` for the oracles with laws in `L`: the steps are counted by the rounds of a text. -/
@[expose] def Takes (ans : AllowedAnswers S) (L : Laws S) (c x : BinaryTree) (t : Alg S α) (T : ℝ≥0∞) : Prop :=
  ∀ ε ≠ 0, ∃ u : Alg S α, Mimics ⊤ u t ∧ CountsSteps ans c x u ∧ u.wp (L.fn 0) 1 0 ≤ T + ε

/-- The algorithm `t`, carried out by the program `c`, solves `P` on the input `x` in an expected number of at most `T`
steps outside the calls. The execution of `c` meets `Counting.LasVegas` with `2 T + 1` steps (`Solves.lasVegas`). -/
structure Solves (𝒪 : Oracles S) (c x : BinaryTree) (t : Alg S α) (P : α → Prop) (T : ℝ≥0∞) : Prop where
  sure : t.Sure 𝒪.ans P
  cost : 𝒪.cost t ≤ T
  takes : Takes 𝒪.ans 𝒪.laws c x t T

variable {𝒪 : Oracles S} {L : Laws S} {ans : AllowedAnswers S} {c c' d z w x x' : BinaryTree} {t u : Alg S α}
  {P P' : α → Prop} {T T' B : ℝ≥0∞} {K r s m : ℕ}

theorem CountsSteps.pre (h : CountsSteps ans c' x' u) (p : ∀ κ k, Steps s (κ ⫶ x) (c ⫶ k) (κ ⫶ x') (c' ⫶ k)) :
    CountsSteps ans c x ((ticks s).bind fun _ => u) := fun W κ E hE hκ n k => by
  grw [W.steps (p κ k) n, h W κ E hE hκ n k, wp_bind, wp_ticks]

theorem Takes.mono (h : Takes ans L c x t T) (e : T ≤ T') : Takes ans L c x t T' := fun ε hε =>
  (h ε hε).imp fun _ h => ⟨h.1, h.2.1, h.2.2.trans (by gcongr)⟩

theorem Takes.pre (h : Takes ans L c' x' t T) (p : ∀ κ k, Steps s (κ ⫶ x) (c ⫶ k) (κ ⫶ x') (c' ⫶ k)) :
    Takes ans L c x t (s + T) := fun ε hε => by
  obtain ⟨u, delays, counts, rounds⟩ := h ε hε
  refine ⟨_, delays.ticks, counts.pre p, ?_⟩
  grw [wp_bind, wp_ticks, mul_one, add_assoc, ← rounds]

theorem Takes.map {f : α → β} (h : Takes ans L c x t T) (hw : ∀ a, t.Out ans a → Eval w (x ⫶ enc a) (enc (f a)) m) :
    Takes ans L (c.andThen w) x (t.bind fun a => .pure (f a)) ((m + 20 : ℕ) + T) := by
  intro ε hε
  obtain ⟨u, delays, counts, rounds⟩ := h ε hε
  refine ⟨(ticks 4).bind fun _ => u.bind fun a => (ticks (m + 16)).bind fun _ => .pure (f a),
    (delays.bind fun _ _ => Alike.refl.ticks).ticks, fun W κ E hE hκ n k => ?_, ?_⟩
  · have start :
        Steps 4 (κ ⫶ x) (c.andThen w ⫶ k) (κ ⫶ x) (c ⫶ (ofUnary 6 ⫶ κ ⫶ x) ⫶ comp (.pair (comp fst snd) snd) w ⫶ k) :=
      .tag (.tag (.tag (.tag .refl)))
    have finish (a) (o : u.Out ans a) : W.T n (enc a) ((ofUnary 6 ⫶ κ ⫶ x) ⫶ comp (.pair (comp fst snd) snd) w ⫶ k) ≤
        (m + 16 : ℕ) * W.τ + W.T n (enc (f a)) k :=
      W.steps (StepsIf.mono (.tag (((Eval.pair (.comp .fst .snd) .snd).comp
        (hw a ((delays.anti fun _ _ _ => trivial).out.1 o))) k)) (by omega)) n
    simp only [wp_bind, wp_ticks]
    grw [W.steps start n, counts W κ E hE hκ n _, wp_mono hE finish]
    rfl
  · simp only [wp_bind, wp_ticks]
    refine (add_le_add_right (wp_le_add (L.good 0) (g := 0) fun _ _ => le_rfl) _).trans ?_
    grw [rounds]
    exact le_of_eq (by push_cast; ring)

theorem Takes.bind {k : α → Alg S β} (h : Takes ans L c x t T) (hL : ∀ q a, L.ans q a → ans q a)
    (h' : ∀ a, t.Out ans a → Takes ans L d (x ⫶ enc a) (k a) T') :
    Takes ans L (c.seq d) x (t.bind k) ((19 : ℕ) + T + T') := by
  intro ε hε
  have half : ε / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hε, ENNReal.ofNat_ne_top⟩
  obtain ⟨u, delays, counts, rounds⟩ := h _ half
  have next (a) : ∃ v, Mimics ⊤ v (k a) ∧
      (t.Out ans a → CountsSteps ans d (x ⫶ enc a) v ∧ v.wp (L.fn 0) 1 0 ≤ T' + ε / 2) := by
    by_cases o : t.Out ans a
    exacts [(h' a o _ half).imp fun _ e => ⟨e.1, fun _ => e.2⟩, ⟨_, .refl, fun e => (o e).elim⟩]
  choose v delays' timed using next
  refine ⟨(ticks 4).bind fun _ => u.bind fun a => (ticks 15).bind fun _ => v a,
    (delays.bind fun a _ => (delays' a).ticks).ticks, fun W κ E hE hκ n l => ?_, ?_⟩
  · let rest := comp (.pair (comp fst fst) (.pair (comp fst snd) snd)) d
    have start : Steps 4 (κ ⫶ x) (c.seq d ⫶ l) (κ ⫶ x) (c ⫶ (ofUnary 6 ⫶ κ ⫶ x) ⫶ rest ⫶ l) :=
      .tag (.tag (.tag (.tag .refl)))
    have finish (a) (o : u.Out ans a) : W.T n (enc a) ((ofUnary 6 ⫶ κ ⫶ x) ⫶ rest ⫶ l) ≤
        (15 : ℕ) * W.τ + (v a).wp E W.τ fun b => W.T n (enc b) l := by
      have enter : Steps 15 (enc a) ((ofUnary 6 ⫶ κ ⫶ x) ⫶ rest ⫶ l) (κ ⫶ x ⫶ enc a) (d ⫶ l) :=
        .tag (.tag (Eval.pair (.comp .fst .fst) (.pair (.comp .fst .snd) .snd) _))
      grw [W.steps enter n, (timed a ((delays.anti fun _ _ _ => trivial).out.1 o)).1 W κ E hE hκ n l]
    simp only [wp_bind, wp_ticks]
    grw [W.steps start n, counts W κ E hE hκ n _, wp_mono hE finish]
  · have finish (a) (o : u.Out L.ans a) : (15 : ℕ) * 1 + (v a).wp (L.fn 0) 1 0 ≤ (15 : ℕ) * 1 + (T' + ε / 2) + 0 := by
      grw [(timed a ((delays.anti fun _ _ _ => trivial).out.1 (o.mono hL))).2, add_zero]
    simp only [wp_bind, wp_ticks]
    grw [wp_le_add (L.good 0) (g := 0) finish, rounds]
    conv_rhs => rw [← ENNReal.add_halves ε]
    exact le_of_eq (by push_cast; ring)

theorem Sim.takes (h : Sim ans c x t K) : Takes ans L c x t (K + (K + 1) * t.events L) := fun ε _ => by
  refine ⟨(ticks K).bind fun _ => slow K t, .ticks fun _ _ _ _ _ _ => by simp [wp_slow, Fn.price_zero],
    fun W κ E hE hκ n k => ?_, ?_⟩
  · grw [h.quiet W κ E hE hκ n k, wp_bind, wp_ticks, wp_slow]
    exact add_le_add_right (wp_mono_fn (hE.price _) (by gcongr; exact le_self_add) fun _ _ _ => le_rfl) _
  · rw [wp_bind, wp_ticks, wp_slow, mul_one, mul_one]
    exact le_add_right (add_le_add_right (wp_charged_le le_rfl fun _ => by simp) _)

/-- Steps = (steps for an event) · (1 + events). -/
theorem Sim.solves (h : Sim 𝒪.ans c x t K) (hP : t.Sure 𝒪.ans P) (hp : t.Asks 𝒪.ans (𝒪.price · ≤ K))
    (hB : t.events 𝒪.laws ≤ B) : Solves 𝒪 c x t P ((K + 1) * (1 + B)) := by
  refine ⟨hP, (Oracles.cost_le hp).trans (by gcongr; exact hB.trans le_add_self), h.takes.mono ?_⟩
  grw [hB, mul_one_add (K + 1 : ℝ≥0∞)]
  exact add_le_add_left le_self_add _

namespace Solves

theorem events (h : Solves 𝒪 c x t P T) : t.events 𝒪.laws ≤ T := (𝒪.events_le_cost t).trans h.cost

theorem mono (h : Solves 𝒪 c x t P T) (e : T ≤ T') : Solves 𝒪 c x t P T' := ⟨h.1, h.2.trans e, h.3.mono e⟩

theorem imp (h : Solves 𝒪 c x t P T) (e : ∀ a, P a → P' a) : Solves 𝒪 c x t P' T := { h with sure := h.sure.mono e }

theorem and (h : Solves 𝒪 c x t P T) (e : t.Sure 𝒪.ans P') : Solves 𝒪 c x t (fun a => P a ∧ P' a) T :=
  { h with sure := h.sure.and e }

theorem pre (h : Solves 𝒪 c' x' t P T) (p : ∀ κ k, Steps s (κ ⫶ x) (c ⫶ k) (κ ⫶ x') (c' ⫶ k)) :
    Solves 𝒪 c x t P (s + T) := ⟨h.1, h.2.trans le_add_self, h.3.pre p⟩

/-- The input is computed first. -/
theorem via (h : Solves 𝒪 c x' t P T) (e : Eval z x x' s) :
    Solves 𝒪 (z.before c) x t P ((s + 8 : ℕ) + T) :=
  h.pre fun κ k => ((Eval.fst.pair (Eval.snd.comp e)).andThen c k).mono (by omega)

/-- A computation on the output follows. -/
theorem map {f : α → β} {R : β → Prop} (h : Solves 𝒪 c x t P T) (hw : ∀ a, P a → Eval w (x ⫶ enc a) (enc (f a)) m)
    (hR : ∀ a, t.Out 𝒪.ans a → R (f a)) : Solves 𝒪 (c.andThen w) x (t.bind fun a => .pure (f a)) R ((m + 20 : ℕ) + T) :=
  ⟨fun _ ⟨a, o, e⟩ => e ▸ hR a o, h.cost.trans le_add_self, h.takes.map fun a o => hw a (h.sure a o)⟩

theorem bind {k : α → Alg S β} {R : β → Prop} (h : Solves 𝒪 c x t P T)
    (h' : ∀ a, t.Out 𝒪.ans a → Solves 𝒪 d (x ⫶ enc a) (k a) R T') :
    Solves 𝒪 (c.seq d) x (t.bind k) R ((19 : ℕ) + T + T') :=
  ⟨fun b ⟨a, o, o'⟩ => (h' a o).sure b o',
    (wp_bind_le (𝒪.laws.good _) h.cost fun a o => (h' a (o.mono 𝒪.le)).cost).trans
      (by rw [add_assoc]; exact le_add_self), h.takes.bind 𝒪.le fun a o => (h' a o).takes⟩

/-- There is a least bound. -/
theorem sInf {A : Set ℝ≥0∞} (hA : A.Nonempty) (h : ∀ T ∈ A, Solves 𝒪 c x t P T) : Solves 𝒪 c x t P (sInf A) := by
  refine ⟨(h _ hA.some_mem).sure, le_sInf fun T hT => (h T hT).cost, fun ε hε => ?_⟩
  have half : ε / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hε, ENNReal.ofNat_ne_top⟩
  obtain ⟨T, hT, near⟩ : ∃ T ∈ A, T ≤ InfSet.sInf A + ε / 2 := by
    obtain top | fin := eq_or_ne (InfSet.sInf A) ⊤
    · exact ⟨_, hA.some_mem, by simp [top]⟩
    · exact (sInf_lt_iff.1 (ENNReal.lt_add_right fin half)).imp fun _ e => ⟨e.1, e.2.le⟩
  refine ((h T hT).takes _ half).imp fun u ⟨delays, counts, rounds⟩ => ⟨delays, counts, ?_⟩
  grw [rounds, near, add_assoc, ENNReal.add_halves]

end Solves

/-! ## Calls that are answered by a program -/

section
variable {t : Alg (S ⊞ S') α} {h : ∀ q : S'.Query, Alg S (S'.Answer q)} {cor : AllowedAnswers S'} {ok : S'.Query → Prop}
  {D : BinaryTree → BinaryTree}

/-- The text `u` makes a round for every step of the program `c` on `x` outside the calls; for a call to `S'` the
program makes one more step and executes the program `d`. -/
@[expose] def CountsStepsOutside (ans : AllowedAnswers (S ⊞ S')) (c d x : BinaryTree) (u : Alg (S ⊞ S') α) : Prop :=
  ∀ W κ E, E.Good ans → Answers W κ (fun q => E (.inl q)) →
    (∀ q n k, W.τ + W.T n (κ ⫶ InterfaceCode.q q) (d ⫶ k) ≤ E (.inr q) fun a => W.T n (enc a) k) → ∀ n k,
      W.T n (κ ⫶ x) (c ⫶ k) ≤ u.wp E W.τ fun a => W.T n (enc a) k

/-- The program `c` carries out `t` on `x` and executes the program `d` for a call to `S'`; the expected number of its
steps outside the calls is at most `T` whenever the calls are answered as by oracles with laws in `L`. -/
@[expose]
def TakesOutside (ans : AllowedAnswers (S ⊞ S')) (L : Laws (S ⊞ S')) (c d x : BinaryTree) (t : Alg (S ⊞ S') α)
    (T : ℝ≥0∞) : Prop :=
  ∀ ε ≠ 0, ∃ u : Alg (S ⊞ S') α, Mimics ⊤ u t ∧ CountsStepsOutside ans c d x u ∧ u.wp (L.fn (Sum.elim 0 1)) 1 0 ≤ T + ε

theorem TakesOutside.mono {ans : AllowedAnswers (S ⊞ S')} {L : Laws (S ⊞ S')} (h : TakesOutside ans L c d x t T)
    (e : T ≤ T') :
    TakesOutside ans L c d x t T' := fun ε hε => (h ε hε).imp fun _ h => ⟨h.1, h.2.1, h.2.2.trans (by gcongr)⟩

/-- The program `c'` builds in `s` steps the program that passes the calls on, in at most `r + 1` steps each, and runs
`c`. -/
theorem Takes.outside {ans : AllowedAnswers (S ⊞ S')} {L : Laws (S ⊞ S')} (ht : Takes ans L c x t T)
    (hB : t.events L ≤ B) (hc : ∀ κ k, Steps s (κ ⫶ x) (c' ⫶ k) (cond κ (D κ) ⫶ x) (c ⫶ k))
    (hD : ∀ q κ k, Steps r q (D κ ⫶ k) (κ ⫶ q) (d ⫶ k)) :
    TakesOutside ans L c' d x t (s + T + (r + 1) * B) := by
  intro ε hε
  obtain ⟨u, delays, counts, rounds⟩ := ht ε hε
  let wait : (S ⊞ S').Query → ℕ := Sum.elim 1 fun _ => r
  have passed (E τ f) : (u.subst fun q => (ticks (wait q)).bind fun _ => ask q).wp E τ f =
      u.wp (fun q g => wait q * τ + E q g) τ f := by simp only [wp_subst, wp_ticks, wp]
  refine ⟨(ticks s).bind fun _ => u.subst fun q => (ticks (wait q)).bind fun _ => ask q,
    .ticks (subst_ask t ▸ delays.subst (fun _ _ _ _ => trivial) fun _ _ => Alike.refl.ticks),
    fun W κ E hE hκ hd n k => ?_, ?_⟩
  · rw [wp_bind, wp_ticks, passed]
    refine (W.steps (hc κ k) n).trans (add_le_add_right (counts W _ _ ⟨fun q f g c e => ?_⟩ ?_ n k) _)
    · exact (add_le_add_right (hE.le q f g c e) _).trans_eq (add_left_comm ..)
    · rintro (q | q) n k
      · exact (W.steps (.tag .refl) n).trans (add_le_add_right (hκ q n k) _)
      · refine (W.steps (.tag (hD _ κ k)) n).trans (le_trans (le_of_eq ?_) (add_le_add_right (hd q n k) _))
        rw [Nat.cast_add_one, add_one_mul, add_assoc]
        rfl
  · let p : (S ⊞ S').Query → ℝ≥0∞ := Sum.elim 1 fun _ => r + 1
    have calls : t.wp (L.fn p) 0 0 ≤ (r + 1) * B :=
      (wp_le_mul_events zero_le (by rintro (q | q) - <;> simp [p])).trans (mul_le_mul_right hB _)
    have price : (fun q g => wait q * 1 + L.fn (Sum.elim 0 1) q g) = L.fn p := by
      ext (q | q) <;> simp [wait, p, Laws.fn, add_assoc]
    grw [wp_bind, wp_ticks, passed, price, delays.wp_le, rounds, calls]
    exact le_of_eq (by ring)

/-- The steps of a call are those of the program that answers it. -/
theorem CountsStepsOutside.answer {u : Alg (S ⊞ S') α} (outer : CountsStepsOutside (ans.add cor) c d x u)
    (asks : u.Asks (ans.add cor) (Sum.elim ⊤ ok)) (sure : ∀ q, ok q → (h q).Sure ans (cor q))
    (inner : ∀ q, ok q → CountsSteps ans d (InterfaceCode.q q) (h q)) : CountsSteps ans c x (u.answer h) := by
  intro W κ E hE hκ n k
  let E' : Fn (S ⊞ S') := fun | .inl q => E q | .inr q => fun f => ⨅ _ : ok q, W.τ + (h q).wp E W.τ f
  have good : E'.Good (ans.add cor) := by
    refine ⟨?_⟩
    rintro (q | q) f g c e
    · exact hE.le q f g c e
    · by_cases o : ok q <;> simp only [E', o, iInf_pos, iInf_false, add_top, le_top]
      exact (add_le_add_right (wp_le_add hE fun a ha => e a (sure q o a ha)) _).trans_eq (add_left_comm ..)
  refine (outer W κ E' good hκ (fun q n k => le_iInf fun o => add_le_add_right (inner q o W κ E hE hκ n k) _)
    n k).trans ?_
  rw [Alg.answer, wp_subst]
  refine wp_mono_fn (hE.subst _) le_rfl ?_
  have sure' := sure_answer (ans := ans) (h := h) fun q o => sure q (asks _ o)
  rintro (q | q) o f
  · exact le_rfl
  · exact (iInf_le _ (asks _ ((mono_of_asked sure').2 _ o))).trans (le_wp_tick (f := fun _ => (h q).wp E W.τ f))

private theorem exists_margin {T₀ ε : ℝ≥0∞} (pos : T₀ ≠ 0) (hε : ε ≠ 0) :
    ∃ δ ≠ 0, (T₀ + δ) * (1 + (T + δ)) ≤ T₀ * (1 + T) + ε := by
  obtain top | fin := eq_or_ne (T₀ * (1 + T)) ⊤
  · exact ⟨1, one_ne_zero, by simp [top]⟩
  have limit : Tendsto (fun δ => (T₀ + δ) * (1 + (T + δ))) (𝓝 0) (𝓝 ((T₀ + 0) * (1 + (T + 0)))) :=
    ENNReal.Tendsto.mul (tendsto_id.const_add _) (.inl (by simpa)) ((tendsto_id.const_add _).const_add _)
      (.inl (by simp))
  rw [add_zero, add_zero] at limit
  obtain ⟨δ, near, hδ⟩ := (((limit.eventually_lt_const (ENNReal.lt_add_right fin hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ.ne', near.le⟩

/-- P01 Lemma 23.3 for the steps of the programs: it is applied to the texts that count them. -/
theorem TakesOutside.cut {T₀ : ℝ≥0∞} (outer : TakesOutside (ans.add cor) (L.add (.on cor)) c d x t T₀) (pos : T₀ ≠ 0)
    (hL : ∀ q a, L.ans q a → ans q a) (asks : t.Asks (ans.add cor) (Sum.elim ⊤ ok))
    (sure : ∀ q, ok q → (h q).Sure ans (cor q)) (inner : ∀ q, ok q → Takes ans L d (InterfaceCode.q q) (h q) T) :
    Takes ans L c x (t.answer h) (T₀ * (1 + T)) := by
  intro ε hε
  obtain ⟨δ, hδ, margin⟩ := exists_margin (T := T) pos hε
  obtain ⟨u, delays, counts, steps⟩ := outer δ hδ
  have called (q) :
      ∃ v, Mimics ⊤ v (h q) ∧ (ok q → CountsSteps ans d (InterfaceCode.q q) v ∧ v.wp (L.fn 0) 1 0 ≤ T + δ) := by
    by_cases o : ok q
    exacts [(inner q o δ hδ).imp fun _ e => ⟨e.1, fun _ => e.2⟩, ⟨_, .refl, fun e => (o e).elim⟩]
  choose v delays' timed using called
  have sure' (q) (o : ok q) : (v q).Sure ans (cor q) := ((delays' q).anti fun _ _ _ => trivial).sure (sure q o)
  refine ⟨u.answer v, delays.subst (fun _ _ _ _ => trivial) fun
      | .inl _, _ => .refl
      | .inr q, _ => Alike.refl.bind fun _ _ => delays' q,
    counts.answer ((delays.anti fun _ _ _ => trivial).asks asks) sure' fun q o => (timed q o).1, ?_⟩
  have lawful : u.Asks (L.ans.add cor) (Sum.elim ⊤ ok) := fun q o =>
    (delays.anti fun _ _ _ => trivial).asks asks q (o.mono (by rintro (q | q) a; exacts [hL q a, id]))
  have free : (fun q => ((0 : S.Query → ℕ) q : ℝ≥0∞)) = 0 := funext fun _ => Nat.cast_zero
  exact (free ▸ Counting.price_cut (M := L) 0 (by simp [hδ]) (free ▸ steps) lawful
    fun q o => ⟨fun a e => sure' q o a (e.mono hL), free ▸ (timed q o).2⟩).trans margin

/-- The hypotheses (i) and (ii) of P01 Lemma 23.3 for the program `c`, which executes the program `d` for its calls to
`S'`: if these are answered correctly, every output is correct, and the expected number of steps outside the calls,
hence also that of the calls, is at most `T`. -/
structure SolvesOutside (𝒪 : Oracles S) (cor : AllowedAnswers S') (c d x : BinaryTree) (t : Alg (S ⊞ S') α)
    (P : α → Prop) (T : ℝ≥0∞) : Prop where
  sure : t.Sure (𝒪.add cor).ans P
  cost : (𝒪.add cor).cost t ≤ T
  takes : TakesOutside (𝒪.add cor).ans (𝒪.add cor).laws c d x t T

theorem SolvesOutside.mono (h : SolvesOutside 𝒪 cor c d x t P T) (e : T ≤ T') : SolvesOutside 𝒪 cor c d x t P T' :=
  ⟨h.1, h.2.trans e, h.3.mono e⟩

/-- The program `c'` builds in `s` steps the program that passes the calls on to `d`, and runs `c`. -/
theorem Solves.outside (h : Solves (𝒪.add cor) c x t P T)
    (hc : ∀ κ k, Steps s (κ ⫶ x) (c' ⫶ k) (cond κ (D κ) ⫶ x) (c ⫶ k))
    (hD : ∀ q κ k, Steps r q (D κ ⫶ k) (κ ⫶ q) (d ⫶ k)) :
    SolvesOutside 𝒪 cor c' d x t P (s + (r + 2) * T) :=
  ⟨h.sure, h.cost.trans (le_add_self.trans' (le_mul_of_one_le_left' (one_le_two.trans le_add_self))),
    (h.takes.outside h.events hc hD).mono (le_of_eq (by ring))⟩

/-- P01 Lemma 23.3 for programs. -/
theorem SolvesOutside.cut {T₀ : ℝ≥0∞} (outer : SolvesOutside 𝒪 cor c d x t P T₀) (pos : T₀ ≠ 0)
    (asks : t.Asks (𝒪.add cor).ans (Sum.elim ⊤ ok))
    (inner : ∀ q, ok q → Solves 𝒪 d (InterfaceCode.q q) (h q) (cor q) T) :
    Solves 𝒪 c x (t.answer h) P (T₀ * (1 + T)) := by
  have asks' : t.Asks (𝒪.laws.ans.add cor) (Sum.elim ⊤ ok) := fun q o =>
    asks q (o.mono (by rintro (q | q) a; exacts [𝒪.le q a, id]))
  have sure (q) (o : ok q) : (h q).Sure 𝒪.laws.ans (cor q) := fun a e => (inner q o).sure a (e.mono 𝒪.le)
  refine ⟨Counting.sure_cut outer.sure asks fun q o => (inner q o).sure, ?_,
    outer.takes.cut pos 𝒪.le asks (fun q o => (inner q o).sure) fun q o => (inner q o).takes⟩
  exact Counting.price_cut (1 + 𝒪.price ·) pos
    (le_trans (le_of_eq (by unfold Oracles.cost; congr 2; funext q; cases q <;> simp)) outer.cost) asks'
    fun q o => ⟨sure q o, (inner q o).cost⟩

end

/-! ## The space -/

/-- The program `c` carries out `t` on `x` for all oracles, in space `Z` and in at most `Z` steps between two events. -/
abbrev Thrifty (ans : AllowedAnswers S) (c x : BinaryTree) (t : Alg S α) (Z : ℕ) : Prop := SimZ ans c x t Z Z

section
variable {Z Z' n : ℕ}

theorem Thrifty.mono (h : Thrifty ans c x t Z) (le : Z ≤ Z') : Thrifty ans c x t Z' := Tape.SimB.mono h le le

theorem Thrifty.pre (h : Thrifty ans c' x' t Z) (p : ∀ κ k, Steps s (κ ⫶ x) (c ⫶ k) (κ ⫶ x') (c' ⫶ k)) :
    Thrifty ans c x t (s + Z) := (Tape.SimA.pre h p).mono le_rfl le_add_self le_rfl

/-- The input is computed first. -/
theorem Thrifty.via (h : Thrifty ans c x' t Z) (e : Eval z x x' s) : Thrifty ans (z.before c) x t (s + 8 + Z) :=
  h.pre fun κ k => ((Eval.fst.pair (Eval.snd.comp e)).andThen c k).mono (by omega)

/-- A computation on the output follows. -/
theorem Thrifty.map {f : α → β} (h : Thrifty ans c x t Z)
    (hw : ∀ a, t.Out ans a → Eval w (x ⫶ enc a) (enc (f a)) m ∧ leafCount a ≤ m) :
    Thrifty ans (c.andThen w) x (t.bind fun a => .pure (f a)) (2 * m + 20 + Z) :=
  (Tape.SimA.map h (fun a o => .inr ((New.size ..).mono (hw a o).2)) fun a o => ⟨(hw a o).1, rfl⟩).mono (by omega)
    (by omega) (by omega)

theorem Thrifty.bind {k : α → Alg S β} (h : Thrifty ans c x t Z) (short : t.Sure ans (leafCount · ≤ m))
    (h' : ∀ a, t.Out ans a → Thrifty ans d (x ⫶ enc a) (k a) Z') :
    Thrifty ans (c.seq d) x (t.bind k) (Z + Z' + (m + 19)) :=
  ((Tape.SimA.mono h le_rfl le_self_add le_rfl).bind (fun a o => .inr ((New.size ..).mono (short a o)))
    fun a o => Tape.SimA.mono (h' a o) le_rfl le_add_self le_rfl).mono (by omega) (by omega) (by omega)

variable {t : Alg (S ⊞ S') α} {cor : AllowedAnswers S'} {D : BinaryTree → BinaryTree}

/-- The program `c` carries out `t` on `x` and executes the program `d` for a call to `S'`; it needs the space `n`
beside that of the calls. -/
@[expose] def ThriftyOutside (ans : AllowedAnswers S) (cor : AllowedAnswers S') (c d x : BinaryTree)
    (t : Alg (S ⊞ S') α) (n : ℕ) : Prop :=
  ∀ (h : ∀ q : S'.Query, Alg S (S'.Answer q)) (Z : ℕ), (∀ q, t.Asked (ans.add cor) (.inr q) →
    (h q).Sure ans (cor q) ∧ Thrifty ans d (InterfaceCode.q q) (h q) Z) → Thrifty ans c x (t.answer h) (Z + n)

theorem ThriftyOutside.mono (h : ThriftyOutside ans cor c d x t n) (le : n ≤ m) : ThriftyOutside ans cor c d x t m :=
  fun u Z calls => (h u Z calls).mono (Nat.add_le_add_left le _)

/-- The program `c'` builds in `s` steps the program that passes the calls on to `d`, and runs `c`. -/
theorem Thrifty.outside (h : Thrifty (ans.add cor) c x t n)
    (hc : ∀ κ k, Steps s (κ ⫶ x) (c' ⫶ k) (cond κ (D κ) ⫶ x) (c ⫶ k))
    (hD : ∀ q κ k, Steps r q (D κ ⫶ k) (κ ⫶ q) (d ⫶ k)) : ThriftyOutside ans cor c' d x t (n + (2 * (s + r) + 1)) :=
  fun _ _ calls => Tape.SimA.mono (SimY.answer h (s := s + r) (fun κ k => (hc κ k).mono (by omega))
    (fun q κ k => (hD _ κ k).mono (by omega)) (fun q o => (calls q o).1) fun q o => (calls q o).2) (by omega)
    (by omega) (by omega)

end

/-! ## The execution of the program, step by step -/

open Function

/-- One step of the tree machine on a value and a stack: an instruction, a call, or the end. A run that asks what is
not a query, or ends on what is not an output, does not terminate. -/
@[expose] noncomputable def Machine.move : BinaryTree × BinaryTree → Alg S ((BinaryTree × BinaryTree) ⊕ α)
  | (v, nil) => .pure ((partialInv enc v).elim (.inl (v, nil)) .inr)
  | (v, c ⫶ k) => if c.Own then .pure (.inl (next v c k)) else
      (partialInv InterfaceCode.q v).elim (.pure (.inl (v, c ⫶ k))) fun q =>
        (ask q).bind fun a => .pure (.inl (enc a, k))

/-- The execution of the program `c` on the input `x`: every step of the machine is one round of the loop. -/
@[expose] noncomputable def Machine.execution (S : Interface) [InterfaceCode S] (α : Type) [Enc α] (c x : BinaryTree) :
    Alg S α :=
  .loop Machine.move (circ ⫶ x, c ⫶ nil)

section
variable {p : S.Query → ℝ≥0∞} {E : Fn S} {τ : ℝ≥0∞} {f : α → ℝ≥0∞}

variable (E τ f) in
private noncomputable def len : ℕ → BinaryTree × BinaryTree → ℝ≥0∞
  | 0, _ => 0
  | n + 1, s => τ + (Machine.move s).wp E τ (Sum.elim (len n) f)

private theorem len_mono (hE : E.Good ans) (n s) : len E τ f n s ≤ len E τ f (n + 1) s := by
  induction n generalizing s with
  | zero => exact zero_le
  | succ n ih => exact add_le_add_right (wp_mono hE (by rintro (s | a) -; exacts [ih s, le_rfl])) _

omit [InterfaceCode S] in
/-- The valuation by laws commutes with limits of increasing sequences. -/
private theorem fn_iSup_le (q) {g : ℕ → S.Answer q → ℝ≥0∞} (hg : Monotone g) :
    L.fn p q (fun a => ⨆ n, g n a) ≤ ⨆ n, L.fn p q (g n) := by
  simp only [Laws.fn, ← ENNReal.add_iSup]
  refine add_le_add_right (iSup₂_le fun μ hμ => ?_) _
  exact (ENNReal.tsum_iSup_mul hg μ).trans_le (iSup_mono fun n => le_iSup₂_of_le μ hμ le_rfl)

/-- The execution is worth at most what bounds the runs in the worlds in which a step, a call and the end cost `τ`. -/
private theorem wp_execution_le [InterfaceCode.Inj S] [Enc.Injective α] (hE : (L.fn p).Good ans)
    (run : ∀ W : World, W.τ = τ → Answers W circ ((L.fn p).price τ) → (∀ n a, W.T n (enc a) nil ≤ τ + f a) →
      ∀ n, W.T n (circ ⫶ x) (c ⫶ nil) ≤ B) : (Machine.execution S α c x).wp (L.fn p) τ f ≤ B := by
  let E := L.fn p
  let W : World := ⟨fun n v k => len E τ f n (v, k), τ, fun _ _ => rfl, fun n v k => len_mono hE n _,
    fun n v c k hc => by simp only [len, Machine.move, ite_eq_left hc]; rfl⟩
  refine (wp_loop_le (fun s => ⨆ n, len E τ f n s) (fun s => ?_) _).trans
    (iSup_le (run W rfl (fun q n k => ?_) fun n a => ?_))
  · refine le_trans ?_ (iSup_le fun n => le_iSup (len E τ f · s) (n + 1))
    simp only [len, ← ENNReal.add_iSup]
    refine add_le_add_right ?_ _
    obtain ⟨v, _ | ⟨c, k⟩⟩ := s <;> rw [Machine.move]
    · cases partialInv (enc : α → BinaryTree) v
      exacts [le_rfl, le_iSup_of_le 0 le_rfl]
    · split_ifs
      · exact le_rfl
      cases partialInv (InterfaceCode.q (S := S)) v
      exacts [le_rfl, fn_iSup_le _ (monotone_nat_of_le_succ fun n a => len_mono hE n _)]
  · cases n with
    | zero => exact zero_le
    | succ n =>
      have : ¬circ.Own := by simp [circ]
      simp only [W, len, Machine.move, ite_eq_right this, partialInv_left InterfaceCode.Inj.inj]
      exact add_le_add_right (hE.le_of_le q fun a _ => len_mono hE n _) _
  · cases n with
    | zero => exact zero_le
    | succ n => simp only [W, len, Machine.move, partialInv_left Enc.Injective.inj]; rfl

/-- What `CountsSteps` says of the execution of the program. -/
theorem CountsSteps.wp_execution [InterfaceCode.Inj S] [Enc.Injective α] (h : CountsSteps ans c x u)
    (hL : ∀ q a, L.ans q a → ans q a) :
    (Machine.execution S α c x).wp (L.fn p) τ f ≤ u.wp (L.fn fun q => τ + p q) τ fun a => τ + f a := by
  have good := (L.good fun q => τ + p q).mono hL
  refine wp_execution_le ((L.good p).mono hL) fun W e answers ends n => ?_
  subst e
  exact (h W circ _ good (Laws.price_fn ▸ answers) n nil).trans (wp_mono good fun a _ => ends n a)

/-- What `Takes` says of it, for one unit a step. -/
theorem Takes.wp_execution [InterfaceCode.Inj S] [Enc.Injective α] (h : Takes ans L c x t T)
    (hL : ∀ q a, L.ans q a → ans q a) :
    (Machine.execution S α c x).wp (L.fn p) 1 f ≤ T + t.wp (L.fn fun q => 1 + p q) 0 fun a => 1 + f a := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨u, delays, counts, rounds⟩ := h ε (by simpa using hε.ne')
  grw [counts.wp_execution hL, delays.wp_le, rounds, one_mul, add_right_comm]

end

section
variable [InterfaceCode.Inj S] [Enc.Injective α] (h : Solves 𝒪 c x t P T)
include h

/-- Every output of the execution is correct. -/
theorem Solves.sure_execution : (Machine.execution S α c x).Sure 𝒪.ans P :=
  have ⟨_, delays, counts, _⟩ := h.takes 1 one_ne_zero
  ((delays.anti fun _ _ _ => trivial).sure h.sure).of_wp_le fun f => by
    simpa only [zero_add] using! counts.wp_execution (τ := 0) (p := 0) (f := f) fun _ _ => Laws.ans_on.1

/-- The calls and rounds of the execution. -/
theorem Solves.events_execution : (Machine.execution S α c x).events 𝒪.laws ≤ 3 * T + 1 := by
  have calls : t.wp (𝒪.laws.fn fun _ => 1 + 1) 0 0 ≤ 2 * T :=
    (wp_le_mul_events zero_le fun _ _ => one_add_one_eq_two.le).trans (mul_le_mul_right h.events 2)
  refine (h.takes.wp_execution 𝒪.le).trans ?_
  grw [wp_le_add (c := 1) (g := 0) (𝒪.laws.good _) fun _ _ => le_rfl]
  exact (add_le_add_right (add_le_add_right calls 1) _).trans_eq (by ring)

end

/-- A problem that is solved in finitely many steps on average has a solution. -/
theorem Solves.exists_good (h : Solves 𝒪 c x t P T) (ne : ∀ q, (𝒪.laws q).Nonempty) (hT : T ≠ ⊤) : ∃ a, P a :=
  (Counting.LasVegas.of_wp h.sure h.cost hT).exists_good (fun q μ hμ a ha => 𝒪.le q a ⟨μ, hμ, ha⟩) ne

/-! ## The queries to the sampling oracle and for random bits -/

instance : Enc.Injective SamplingInstance := ⟨fun ⟨D, b, S, c, e⟩ ⟨D', b', S', c', e'⟩ h => by
  have len {n} (c : Fin n → ℚ) : (enc c).un = n := by
    have (l : List (Σ _ : Fin n, ℚ)) : (enc l).un = l.length := by induction l <;> simp_all [enc, BinaryTree.un]
    exact (this _).trans ((List.length_map ..).trans (Enumeration.card_fin n))
  obtain rfl : D = D' := (len c).symm.trans ((congrArg (·.tl.tl.hd.un) h).trans (len c'))
  obtain ⟨⟩ : (b, S, c, e) = (b', S', c', e') := Enc.Injective.inj h
  rfl⟩

/-- A query is determined by its string. -/
theorem inj_base : InterfaceCode.Inj SamplingAndCoins := by
  have : InterfaceCode.Inj sampSig := ⟨fun _ _ h => Enc.Injective.inj h⟩
  have : InterfaceCode.Inj coinSig := ⟨fun _ _ h => congrArg UnaryNumber.n (Enc.Injective.inj h)⟩
  exact inferInstanceAs (InterfaceCode.Inj (sampSig ⊞ coinSig))

/-- Short queries have short answers. -/
theorem exists_answers (cs : ℕ) {Γ : Ctx} {K : Γ.ι → ℕ} (hK : PBd Γ K) :
    Γ.Bdd fun i m => ∀ (q : SamplingAndCoins.Query),
    (InterfaceCode.q q).size ≤ K i → ∀ a, baseAns cs q a → leafCount a ≤ m := by
  have small {α : Γ.ι → Type} [∀ i, Enc (α i)] : Small Γ α fun i a => leafCount a ≤ K i := .of_le hK fun _ _ => id
  obtain ⟨_, h₁, e₁⟩ :=
    (Feas.sample (cs := cs) (Γ := Γ.ext (fun _ => SamplingInstance) fun i I => leafCount I ≤ K i) .var).small
  obtain ⟨_, h₂, e₂⟩ :=
    (Feas.coins (cs := cs) (Γ := Γ.ext (fun _ => UnaryNumber) fun i n => leafCount n ≤ K i) (n := fun p => p.2.1.n)
      .var).small
  obtain ⟨_, h₁, l₁⟩ := h₁.of_ext small
  obtain ⟨_, h₂, l₂⟩ := h₂.of_ext small
  refine ⟨_, h₁.max h₂, fun i => ?_⟩
  rintro (I | n) h a ha
  · exact le_max_of_le_left ((e₁ ⟨i, I, (Nat.le_add_left ..).trans h⟩ a ha).trans (l₁ ..))
  · exact le_max_of_le_right ((e₂ ⟨i, ⟨n⟩, (Nat.le_add_left ..).trans h⟩ a ha).trans (l₂ ..))

end QL

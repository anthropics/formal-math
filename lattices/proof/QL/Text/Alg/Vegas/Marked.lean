/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Vegas.Seeds
public import QL.Text.Alg.Vegas.Basic

/-! # Composition of Las Vegas algorithms: the executions

The printed proof of P01 Lemma 23.3; (i), (ii), (iii) are the hypotheses of this lemma. 𝔄 is a text `t` that calls the
oracles of `S` (sampling oracle, random bits) and of `S'`; a query `q` to `S'` is an input of P_i, i = `kind q`, and 𝔅_i
is the text `h q`. Oracles depend on the history. Expectations are those of `Alg.run`, which stops when a loop has made
`n` rounds; the bounds hold for all `n`. -/

public section

open scoped ENNReal

open scoped unitInterval
open MeasureTheory Filter

namespace QL.Counting

open Alg

variable {S S' : Interface} {α ι : Type}

/-! ## The execution of 𝔄 with the calls answered by the 𝔅_i, as a function of random elements -/

/-- The entries of a marked history: a call to `S` outside the calls to the 𝔅_i, or within, or the start of such a
call. -/
inductive Tag (S S' : Interface) : Type
  | outer (q : S.Query) | inner (q : S.Query) | call (q : S'.Query)

@[expose, inherit_doc Tag, reducible] def Marked (S S' : Interface) : Interface :=
  ⟨Tag S S', fun | .outer q => S.Answer q | .inner q => S.Answer q | .call _ => Unit⟩

/-- The data of the proof: the algorithms, a correct answer `spare q` to each query, the sampling oracle `O`, the bound
`n` for the rounds of loops, and the history `H` at the start. -/
structure Setup (S S' : Interface) (ι : Type) : Type 1 where
  kind : S'.Query → ι
  h : ∀ q : S'.Query, Alg S (S'.Answer q)
  ok : S'.Query → Prop
  spare : ∀ q, S'.Answer q
  p : S.Query → ℕ
  O : S.Oracle
  n : ℕ
  H : History S

namespace Setup

variable [DecidableEq ι] (Γ : Setup S S' ι)

/-- The execution of a call to 𝔅_i as a function of its input `q`, history `k` and a random element `u`; the
answers of the sampling oracle are functions of their histories and of parts of `u`. -/
@[expose]
noncomputable def call (u : ℕ → I) (q : S'.Query) (k : History S) : Run S (S'.Answer q) :=
  exec (seeded Γ.O u) Γ.n (Γ.h q) k 0

/-- The number of steps of this call. -/
@[expose]
noncomputable def callSteps (u : ℕ → I) (q : S'.Query) (k : History S) : ℕ := steps Γ.p (Γ.call u q k) - cost Γ.p k

/-- What replaces the calls of 𝔄: as in `Alg.answer`, with marks. -/
@[expose] def mark : ∀ q : (S ⊞ S').Query, Alg (Marked S S') ((S ⊞ S').Answer q)
  | .inl q => ask (S := Marked S S') (.outer q)
  | .inr q => tick.bind fun _ => (ask (S := Marked S S') (.call q)).bind fun _ =>
      (Γ.h q).subst fun q => ask (S := Marked S S') (.inner q)

/-- The history without the marks. -/
@[expose] def plain : History (Marked S S') → History S
  | [] => Γ.H
  | ⟨.outer q, a⟩ :: k => ⟨q, a⟩ :: plain k
  | ⟨.inner q, a⟩ :: k => ⟨q, a⟩ :: plain k
  | ⟨.call _, _⟩ :: k => plain k

/-- The number of calls to 𝔅_i. -/
@[expose] def count (i : ι) : History (Marked S S') → ℕ
  | [] => 0
  | ⟨.outer _, _⟩ :: k => count i k
  | ⟨.inner _, _⟩ :: k => count i k
  | ⟨.call q, _⟩ :: k => count i k + if Γ.kind q = i then 1 else 0

/-- The pair `(i, j)` if the latest call is the `j`-th call to 𝔅_i (from 0). -/
@[expose] def current : History (Marked S S') → Option (ι × ℕ)
  | [] => none
  | ⟨.outer _, _⟩ :: k => current k
  | ⟨.inner _, _⟩ :: k => current k
  | ⟨.call q, _⟩ :: k => some (Γ.kind q, Γ.count (Γ.kind q) k)

/-- The input and the history of the `j`-th call to 𝔅_i, if it is made. -/
@[expose] def find (i : ι) (j : ℕ) : History (Marked S S') → Option (S'.Query × History (Marked S S'))
  | [] => none
  | ⟨.outer _, _⟩ :: k => find i j k
  | ⟨.inner _, _⟩ :: k => find i j k
  | ⟨.call q, _⟩ :: k => if Γ.kind q = i ∧ Γ.count i k = j then some (q, k) else find i j k

/-- The oracle `O`, for marked histories. -/
@[expose] noncomputable def oracle : (Marked S S').Oracle := fun k => fun
  | .outer q => Γ.O (Γ.plain k) q
  | .inner q => Γ.O (Γ.plain k) q
  | .call _ => .pure ()

/-- The random elements: `ω none` are the random choices of 𝔄, and `ω (some (i, j))` is u_ij; they are independent
(`seqs`). -/
abbrev Choices (ι : Type) : Type := Option (ι × ℕ) → ℕ → I

/-- The answer of the sampling oracle is a function of its history and of a random element, which is a part of u_ij
within the `j`-th call to 𝔅_i, and one of the random choices of 𝔄 otherwise. -/
@[expose] noncomputable def answers (ω : Choices ι) : Replies (Marked S S') := fun k => fun
  | .outer q => seeded Γ.O (ω none) (Γ.plain k) q
  | .inner q => seeded Γ.O (ω (Γ.current k)) (Γ.plain k) q
  | .call _ => ()

/-- The execution of 𝔄 with the calls answered by the 𝔅_i. -/
@[expose] noncomputable def whole (t : Alg (S ⊞ S') α) (r : ℕ) (ω : Choices ι) : Run (Marked S S') α :=
  exec (Γ.answers ω) Γ.n (t.subst Γ.mark) [] r

/-- The steps within the calls to the 𝔅_i. -/
@[expose] noncomputable def inside (ω : Choices ι) : History (Marked S S') → ℕ
  | [] => 0
  | ⟨.outer _, _⟩ :: k => inside ω k
  | ⟨.inner _, _⟩ :: k => inside ω k
  | ⟨.call q, _⟩ :: k => inside ω k + Γ.callSteps (ω (some (Γ.kind q, Γ.count (Γ.kind q) k))) q (Γ.plain k)

/-- What is known after a marked history. -/
abbrev known (k : History (Marked S S')) : MeasurableSpace (Choices ι) := past (fun c ω => ω c) (Γ.plain k).length

omit [DecidableEq ι] in
theorem known_le (k) : Γ.known k ≤ MeasurableSpace.pi := past_le (fun _ _ => by fun_prop) _

theorem realizes_answers : Realizes (seqs _) Γ.known Γ.answers Γ.oracle :=
  realizes_of_fresh (past_le fun _ _ => by fun_prop) (past_mono _) (fun k => (Γ.plain k).length)
    (by rintro k ⟨_ | _ | _, _⟩ <;> simp [plain]) fun k => fun
      | .outer _ => .inr ⟨_, fresh_seqs none, fun _ => rfl, by simp [plain]⟩
      | .inner _ => .inr ⟨_, fresh_seqs (Γ.current k), fun _ => rfl, by simp [plain]⟩
      | .call _ => .inl ⟨(), rfl, fun _ => rfl⟩

theorem law_whole (t : Alg (S ⊞ S') α) (r) :
    CondLaw (seqs _) Γ.known [] (Γ.whole t r) ((t.subst Γ.mark).run Γ.oracle Γ.n [] r) := Γ.realizes_answers.exec ..

omit [DecidableEq ι] in
theorem run_answer (t : Alg (S ⊞ S') α) (r) :
    (t.answer Γ.h).run Γ.O Γ.n Γ.H r = ((t.subst Γ.mark).run Γ.oracle Γ.n [] r).map (push Γ.plain) := by
  refine run_subst_map (φ := Γ.plain) ?_ t [] r
  rintro (q | q) k r
  · exact (PMF.map_comp (fun a => ⟨some a, ⟨.outer q, a⟩ :: k, r⟩) (Γ.O (Γ.plain k) q) (push Γ.plain)).symm
  · have e (k r) : (Γ.h q).run Γ.O Γ.n (Γ.plain k) r =
        (((Γ.h q).subst fun q => ask (S := Marked S S') (.inner q)).run Γ.oracle Γ.n k r).map (push Γ.plain) := by
      conv_lhs => rw [← subst_ask (Γ.h q)]
      exact run_subst_map (φ := Γ.plain) (O := Γ.O) (n := Γ.n) (f := ask)
        (f₁ := fun q => ask (S := Marked S S') (.inner q)) (O₁ := Γ.oracle) (fun q k r =>
        (PMF.map_comp (fun a => (⟨some a, ⟨.inner q, a⟩ :: k, r⟩ : Run (Marked S S') _))
          (Γ.O (Γ.plain k) q) (push Γ.plain)).symm) _ k r
    cases hn : Γ.n <;> simp only [mark, tick, run, runLoop, PMF.pure_bind, PMF.pure_map, oracle]
    · rfl
    · exact hn ▸ e (⟨.call q, ()⟩ :: k) _

/-- First paragraph of the proof: the execution is realized as a function of the random elements. -/
theorem expectation_answer (t : Alg (S ⊞ S') α) (r) (c : Run S α → ℝ≥0∞) :
    ∑' x, (t.answer Γ.h).run Γ.O Γ.n Γ.H r x * c x = ∫⁻ ω, c (push Γ.plain (Γ.whole t r ω)) ∂seqs _ := by
  rw [(Γ.law_whole t r).expectation Γ.known_le fun x => c (push Γ.plain x), run_answer, PMF.tsum_map_mul]

theorem exists_whole {t : Alg (S ⊞ S') α} {r x} (hx : (t.answer Γ.h).run Γ.O Γ.n Γ.H r x ≠ 0) :
    ∃ ω, push Γ.plain (Γ.whole t r ω) = x := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 (Γ.run_answer t r ▸ hx)
  exact ((Γ.law_whole t r).exists_eq hy).imp fun _ => congrArg _

/-! ## The elements u_ij are fixed -/

/-- The history of a call is determined by the random choices of 𝔄 and the answers to the preceding calls outside the
calls to the 𝔅_i. -/
@[expose] noncomputable def rebuild (u : ι × ℕ → ℕ → I) : History (S ⊞ S') → History S
  | [] => Γ.H
  | ⟨.inl q, a⟩ :: h => ⟨q, a⟩ :: rebuild u h
  | ⟨.inr q, _⟩ :: h => (Γ.call (u (Γ.kind q, calls Γ.kind (Γ.kind q) h)) q (rebuild u h)).history

open Classical in
/-- The answer to a call to 𝔅_i: its output, or any correct answer if it does not terminate. -/
@[expose] noncomputable def reply (u : ι × ℕ → ℕ → I) (h : History (S ⊞ S')) (q : S'.Query) : S'.Answer q :=
  if Γ.ok q then (Γ.call (u (Γ.kind q, calls Γ.kind (Γ.kind q) h)) q (Γ.rebuild u h)).out.getD (Γ.spare q)
    else Γ.spare q

/-- The oracles that answer the calls of 𝔄 if the u_ij are fixed. -/
@[expose] noncomputable def fixed (u : ι × ℕ → ℕ → I) : (S ⊞ S').Oracle := fun h => fun
  | .inl q => Γ.O (Γ.rebuild u h) q
  | .inr q => .pure (Γ.reply u h q)

/-- Their answers, as functions of the random choices `v` of 𝔄. -/
@[expose] noncomputable def fixedAnswers (u : ι × ℕ → ℕ → I) (v : ℕ → I) : Replies (S ⊞ S') := fun h => fun
  | .inl q => seeded Γ.O v (Γ.rebuild u h) q
  | .inr q => Γ.reply u h q

/-- The execution of 𝔄 with these answers. -/
@[expose] noncomputable def outer (t : Alg (S ⊞ S') α) (u : ι × ℕ → ℕ → I) (v : ℕ → I) : Run (S ⊞ S') α :=
  exec (Γ.fixedAnswers u v) Γ.n t [] 0

theorem law_outer (t : Alg (S ⊞ S') α) (u) :
    CondLaw seq (fun h => past (fun (_ : Unit) v => v) (Γ.rebuild u h).length) []
    (Γ.outer t u) (t.run (Γ.fixed u) Γ.n [] 0) := by
  refine (realizes_of_fresh (past_le fun _ _ => by fun_prop) (past_mono _) (fun h => (Γ.rebuild u h).length)
    ?_ fun h => fun
      | .inl _ => .inr ⟨_, fresh_seq, fun _ => rfl, by simp [rebuild]⟩
      | .inr _ => .inl ⟨_, rfl, fun _ => rfl⟩).exec ..
  rintro h ⟨q | q, _⟩
  exacts [Nat.le_succ _, (after_exec ..).suffix.length_le]

theorem expectation_outer (t : Alg (S ⊞ S') α) (u) (c : Run (S ⊞ S') α → ℝ≥0∞) :
    ∫⁻ v, c (Γ.outer t u v) ∂seq = ∑' x, t.run (Γ.fixed u) Γ.n [] 0 x * c x :=
  (Γ.law_outer t u).expectation (fun _ => past_le (fun _ _ => by fun_prop) _) c

variable {Γ} {cor : AllowedAnswers S'}

/-- Second paragraph of the proof: the calls outside the 𝔅_i are answered by a sampling oracle, which is Gaussian if
the given one is (`M` is either class); by (iii) those to the 𝔅_i are answered by an oracle whose answers are
correct. -/
theorem fixed_mem {M : Laws S} (hM : ∀ h q, Γ.O h q ∈ M q) (spare : ∀ q, cor q (Γ.spare q))
    (out : ∀ q, Γ.ok q → ∀ n h r x a, (Γ.h q).run Γ.O n h r x ≠ 0 → x.out = some a → cor q a) (u h) :
    ∀ q, Γ.fixed u h q ∈ M.add (.on cor) q
  | .inl q => hM _ q
  | .inr q => fun a ha => by
    obtain rfl : a = Γ.reply u h q := (PMF.mem_support_pure_iff ..).1 ha
    unfold reply
    split
    · cases e : (Γ.call _ q _).out
      exacts [spare q, out q ‹_› _ _ _ _ _ (run_exec_seeded_ne_zero _ _ _ _ _ _) e]
    · exact spare q

variable (Γ)

/-- A call to 𝔅_i on an input that is not allowed. -/
private def Bad (h : History (S ⊞ S')) : Prop := ∃ q a, ⟨.inr q, a⟩ ∈ h ∧ ¬Γ.ok q

/-- The execution with the marked history `k` has got no further than that of 𝔄 with the history `h`. -/
structure Behind (ω : Choices ι) (r₀ : ℕ) (k : History (Marked S S')) (r : ℕ) (h : History (S ⊞ S')) (r' : ℕ) :
    Prop where
  steps : cost Γ.p (Γ.plain k) + r ≤ cost Γ.p Γ.H + r₀ + (cost (Sum.elim Γ.p 1) h + r') + Γ.inside ω k
  count : ∀ i, Γ.count i k ≤ calls Γ.kind i h
  ok : ∀ q, ⟨.call q, ()⟩ ∈ k → Γ.ok q

private theorem inner_append (ω) (l : History S) (k : History (Marked S S')) :
    let k' : History (Marked S S') := l.map (fun e => ⟨.inner e.1, e.2⟩) ++ k
    Γ.plain k' = l ++ Γ.plain k ∧ Γ.current k' = Γ.current k ∧ Γ.inside ω k' = Γ.inside ω k ∧
      (∀ i, Γ.count i k' = Γ.count i k) ∧ ∀ q, ⟨.call q, ()⟩ ∈ k' → ⟨.call q, ()⟩ ∈ k := by
  induction l <;> simp_all [plain, current, inside, count]

/-- Within a call the execution is `Γ.call`. -/
private theorem exec_inner (ω : Choices ι) (q k r) :
    let x := exec (Γ.answers ω) Γ.n ((Γ.h q).subst fun q => ask (S := Marked S S') (.inner q)) k r
    let y := Γ.call (ω (Γ.current k)) q (Γ.plain k)
    x.out = y.out ∧ ∃ l : History S, x.history = l.map (fun e => ⟨.inner e.1, e.2⟩) ++ k ∧ y.history = l ++ Γ.plain k ∧
      x.rounds = y.rounds + r := by
  refine (endAlike_subst (Q := ⊥) (Bad := ⊥) (R := fun k₁ r₁ h r₂ => ∃ l : History S,
    k₁ = l.map (fun e => ⟨.inner e.1, e.2⟩) ++ k ∧ h = l ++ Γ.plain k ∧ r₁ = r₂ + r) ?_ nofun nofun ?_ (Γ.h q)
    ⟨[], rfl, rfl, (zero_add r).symm⟩).elim id (·.elim (·.2.elim) False.elim)
  · exact fun _ _ _ _ ⟨l, a, b, c⟩ => ⟨l, a, b, by omega⟩
  · rintro q _ _ _ r₂ ⟨l, rfl, rfl, rfl⟩
    obtain ⟨e₁, e₂, -⟩ := Γ.inner_append ω l k
    refine .inl ?_
    simp only [exec, answers, e₁, e₂]
    exact ⟨trivial, ⟨q, _⟩ :: l, rfl, rfl, trivial⟩

private theorem endAlike_whole (t : Alg (S ⊞ S') α) (r₀) (ω : Choices ι) :
    EndAlike (fun k r h r' => Γ.Behind ω r₀ k r h r' ∧ Γ.plain k = Γ.rebuild (ω ∘ some) h ∧
      ∀ i, Γ.count i k = calls Γ.kind i h)
      (Γ.Behind ω r₀) Γ.Bad (Γ.whole t r₀ ω) (Γ.outer t (ω ∘ some) (ω none)) := by
  refine endAlike_subst (fun k r h r' e => ⟨⟨by grind [e.1.1], e.1.2, e.1.3⟩, e.2⟩)
    (fun k r h r' h₁ r₁ e a b =>
      ⟨by grind [e.1, cost_mono (p := Sum.elim Γ.p 1) a], fun i => (e.2 i).trans (calls_mono a), e.3⟩)
    (fun _ _ ⟨q, a, e, o⟩ b => ⟨q, a, b.subset e, o⟩) ?_ t
    ⟨⟨by simp [plain, cost, inside], fun _ => le_rfl, nofun⟩, rfl, fun _ => rfl⟩
  rintro (q | q) k r h r' ⟨⟨b₁, b₂, b₃⟩, e₁, e₂⟩
  · refine .inl ?_
    simp only [mark, exec, answers, fixedAnswers, e₁]
    refine ⟨trivial, ⟨?_, b₂, by simpa using b₃⟩, congrArg _ e₁, e₂⟩
    simp only [plain, inside, cost, List.map_cons, List.sum_cons, Sum.elim_inl] at b₁ ⊢
    omega
  by_cases ok : Γ.ok q
  swap
  · exact .inr (.inr ⟨q, _, .head _, ok⟩)
  have c (a) : cost (Sum.elim Γ.p 1) (⟨.inr q, a⟩ :: h : History (S ⊞ S')) = 1 + cost (Sum.elim Γ.p 1) h := rfl
  obtain hn | ⟨n, hn⟩ := Γ.n.eq_zero_or_eq_succ_pred.imp_right fun e => (⟨_, e⟩ : ∃ n, Γ.n = n + 1)
  · refine .inr (.inl ?_)
    rw [hn]
    exact ⟨rfl, b₁.trans (by simp only [exec, c]; exact Nat.add_le_add (by omega) le_rfl),
      fun i => (b₂ i).trans (Nat.le_add_right ..), b₃⟩
  obtain ⟨e, l, e₃, e₄, e₅⟩ := Γ.exec_inner ω q (⟨.call q, ()⟩ :: k) (r + 1)
  obtain ⟨f₁, -, f₃, f₄, f₅⟩ := Γ.inner_append ω l (⟨.call q, ()⟩ :: k)
  have e₀ : exec (Γ.answers ω) Γ.n (Γ.mark (.inr q)) k r = exec (Γ.answers ω) Γ.n
    ((Γ.h q).subst fun q => ask (S := Marked S S') (.inner q)) (⟨.call q, ()⟩ :: k) (r + 1) := by rw [hn]; rfl
  rw [e₀]
  generalize exec _ _ (subst _ _) _ _ = x at *
  simp only [current, plain, inside, count] at *
  have cnt (i) : Γ.count i x.history = calls Γ.kind i (⟨.inr q, Γ.reply (ω ∘ some) h q⟩ :: h) := by
    rw [e₃, f₄, e₂, calls]
  have B : Γ.Behind ω r₀ x.history x.rounds (⟨.inr q, Γ.reply (ω ∘ some) h q⟩ :: h) r' := by
    refine ⟨?_, fun i => (cnt i).le, fun q' o => ?_⟩
    · rw [c, e₃, f₁, f₃, ← e₄, e₅, callSteps, steps]
      omega
    · obtain _ | ⟨_, o⟩ := f₅ q' (e₃ ▸ o)
      exacts [ok, b₃ _ o]
  cases ho : x.out with
  | none => exact .inr (.inl ⟨ho, B⟩)
  | some a =>
    refine .inl ⟨?_, B, ?_, cnt⟩
    · simp only [exec, fixedAnswers, reply, ok, ← e₁, ← e₂, Function.comp, ← e, ho, ite_true, Option.getD_some]
    · simp only [exec, rebuild, ← e₁, ← e₂, Function.comp, e₄, e₃, f₁]

variable {Γ} {t : Alg (S ⊞ S') α}

theorem behind (asks : ∀ u x, t.run (Γ.fixed u) Γ.n [] 0 x ≠ 0 → ∀ q a, ⟨.inr q, a⟩ ∈ x.history → Γ.ok q)
    (r ω) :
    let x := Γ.whole t r ω
    let y := Γ.outer t (ω ∘ some) (ω none)
    Γ.Behind ω r x.history x.rounds y.history y.rounds ∧ (x.out = none ∨ x.out = y.out) := by
  obtain ⟨e, b, -⟩ | ⟨e, b⟩ | ⟨q, a, e, o⟩ := Γ.endAlike_whole t r ω
  exacts [⟨b, .inr e⟩, ⟨b, .inl e⟩, (o (asks _ _ ((Γ.law_outer t _).supp _) q a e)).elim]

end Setup

end QL.Counting

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Ask.Basic
public import QL.Text.Alg.Law.Among
public import QL.Text.Alg.Ask.Coins

/-! # Composition: a text whose oracle is answered by texts

`t.via bd s` is `t` with every query `x` answered by `s x` (read up to `bd x`); its coins come from the interface of
`s`. `Plugs bd t s L' L`: with oracles of `L'`, the texts `s x` are among the oracles of `L`. -/

public section

open scoped ENNReal

namespace QL.Common

open Alg

variable {S : Interface} {γ I : Type} {O : I → Type}

/-- A text that solves an instance with probability `p` is among the oracles; nothing is asked of termination. -/
theorem _root_.QL.Alg.Among.of_prob_of_sol {L : Laws S} {A : Search I O} {x : I} {p : ℝ} {s : Alg S (Option (O x))}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (sol : ∃ y, A.IsSolution x y)
    (h : (s.prob L fun o => ¬∃ y ∈ o, A.IsSolution x y) ≤ .ofReal (1 - p)) : Among s L (A.spec p x) := by
  obtain ⟨y, sol⟩ := sol
  refine (Among.of_good (Ok := ⊤) (by linarith) (by linarith) ⟨some y, trivial, y, rfl, sol⟩ (fun _ _ => trivial)
    h).mono fun μ hμ _ => ?_
  have compl : μ.prob {o | ¬∃ y ∈ o, A.IsSolution x y} = 1 - A.wins x μ := μ.pr_compl _
  linarith [hμ.2]

variable [∀ x, Enc (O x)] {bd : I → ℕ} {L : OracleClass I O} {𝒪 : RandomFunction I O}

theorem fair_ask : Fair (askLaws bd L) := fun _ => .ask rfl

variable [HasCoins S]
  {t : Alg (Ask I O) γ} {s : ∀ x, Alg S (Option (O x))} {ans : AllowedAnswers S} {L' : Laws S} {P : γ → Prop}

theorem sure_serve : ∀ q, (serve bd s q).Sure ans (askAns bd q)
  | .inl _ => fun _ _ => trivial
  | .inr _ => fun _ ⟨_, _, o⟩ y hy => by
    obtain ⟨_, -, e⟩ := out_bind.1 o
    simpa using (Option.filter_eq_some_iff.1 (e.symm.trans hy)).2

theorem event_serve : ∀ q, (serve bd s q).Event
  | .inl n => HasCoins.event n
  | .inr _ => trivial

theorem _root_.QL.Alg.Asks.via {ok} (hc : ∀ n, (tosses n).Asks ans ok)
    (hs : ∀ x, t.Asked (askAns bd) (.inr x) → (s x).Asks ans ok) : (t.via bd s).Asks ans ok :=
  .subst_asked (fun q _ => sure_serve q) fun
    | .inl n, _ => hc n
    | .inr x, o => .bind .tick fun _ _ => (hs x o).bind fun _ _ => .pure

/-- The prices of the calls of `t` bound the costs of the texts that answer them; all oracles. -/
theorem wp_via_on {p' τ} {c : (Ask I O).Query → ℝ≥0∞} (hc : ∀ n, (tosses n).wp ((Laws.on ans).fn p') τ 0 ≤ c (.inl n))
    (hs : ∀ x, t.Asked (askAns bd) (.inr x) → τ + (s x).wp ((Laws.on ans).fn p') τ 0 ≤ c (.inr x)) (f) :
    (t.via bd s).wp ((Laws.on ans).fn p') τ f ≤ t.wp ((Laws.on (askAns bd)).fn c) τ f :=
  wp_subst_le_on (good_on _ p') (fun q _ => sure_serve q)
    (fun | .inl n, _ => hc n | .inr x, o => wp_tick_le.trans (hs x o)) f

theorem events_via {E E' : ℝ≥0∞} (ht : t.events (.on (askAns bd)) ≤ E)
    (hs : ∀ x, t.Asked (askAns bd) (.inr x) → (s x).events (.on ans) ≤ E') :
    (t.via bd s).events (.on ans) ≤ (1 + E') * E := by
  refine (wp_via_on (c := fun _ => 1 + E') (fun n => (HasCoins.events n _).trans le_self_add)
    (fun x o => add_le_add_right (hs x o) 1) 0).trans ?_
  exact (wp_le_mul_events le_self_add fun _ _ => le_rfl).trans (mul_le_mul_right ht _)

/-- With oracles of `L'`, the coins are fair and the texts `s x` for the queries of `t` are among the oracles of `L`. -/
structure Plugs (bd : I → ℕ) (t : Alg (Ask I O) γ) (s : ∀ x, Alg S (Option (O x))) (L' : Laws S) (L : OracleClass I O) :
    Prop where
  fair : Fair L'
  among : ∀ x, t.Asked (askLaws bd L).ans (.inr x) → Among (s x) L' (L x)

namespace Plugs

theorem of_asks {ok : I → Prop} (fair : Fair L') (ht : t.Asks (askLaws bd L).ans (Sum.elim ⊤ ok))
    (hs : ∀ x, ok x → Among (s x) L' (L x)) : Plugs bd t s L' L := ⟨fair, fun x o => hs x (ht _ o)⟩

variable (h : Plugs bd t s L' L)
include h

private theorem serve : ∀ q, t.Asked (askLaws bd L).ans q → Among (serve bd s q) L' (askLaws bd L q)
  | .inl n, _ => .of_dist (h.fair n) rfl
  | .inr x, o => fun f => wp_tick_le.trans ((zero_add _).le.trans ((h.among x o).map _ f))

theorem wp_le (f) : (t.via bd s).wp (L'.fn 0) 0 f ≤ t.wp ((askLaws bd L).fn 0) 0 f :=
  wp_subst_le_fn (fun q o => (h.serve q o).le_fn) f

theorem prob_le (P) : (t.via bd s).prob L' P ≤ t.prob (askLaws bd L) P := h.wp_le _

theorem below {μ} (e : Below (t.via bd s) L' μ) : Below t (askLaws bd L) μ := e.of_wp_le h.wp_le

end Plugs

/-- Stateless oracles: the laws compose. -/
theorem _root_.QL.Alg.Law.via {μ} (ht : t.Dist (askLaws bd 𝒪.spec) μ) (fair : Fair L')
    (hs : ∀ x, t.Asked (askLaws bd 𝒪.spec).ans (.inr x) → (s x).Dist L' (𝒪 x)) : (t.via bd s).Dist L' μ := by
  rw [askLaws_spec] at ht hs
  refine ht.subst fun | .inl n, _ => fair n | .inr x, o => fun f => ?_
  exact (wp_tick _).trans ((zero_add _).trans ((hs x o).map _ f))

end QL.Common

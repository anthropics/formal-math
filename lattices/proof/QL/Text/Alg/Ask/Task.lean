/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Law.Among
public import QL.Text.Alg.Law.StandsFor
import QL.Text.Alg.Law.Weights

/-! # Tasks: what a Monte Carlo algorithm promises, as an oracle

A task says, for the valid queries, what holds of every answer and what holds with probability at least `1 - ε`. A text
that calls the algorithm asks the oracle; a text that is the algorithm implements the task. -/

public section

namespace QL

open Alg

/-- The promise of an algorithm. -/
structure Task (S : Interface) : Type where
  /-- the hypotheses on the input -/
  Valid : S.Query → Prop
  /-- what holds of every output -/
  Ok : ∀ q, S.Answer q → Prop
  /-- what holds with probability at least `1 - ε` -/
  Good : ∀ q, S.Answer q → Prop
  /-- the number `ε` in the input -/
  eps : S.Query → ℚ

namespace Task

variable {S S' : Interface} (T : Task S)

/-- The answers. -/
@[expose] def ans : AllowedAnswers S := fun q a => T.Valid q → T.Ok q a

/-- The answers of fewer than `2^K (β + 1)^d` bits, where `c` is the number of the pair `(K, d)`. -/
@[expose] def small [InterfaceCode S] (c : ℕ) : AllowedAnswers S := fun q a =>
  T.Valid q → T.Ok q a ∧ leafCount a < 2 ^ c.unpair.1 * ((InterfaceCode.q q).size + 1) ^ c.unpair.2

/-- The laws of the answers. -/
@[expose] def laws : Laws S := fun q => {μ | T.Valid q → (∀ a, μ a ≠ 0 → T.Ok q a) ∧ μ.prob {a | ¬T.Good q a} ≤ T.eps q}

/-- The algorithms `t q`, whose oracles have answers in `ans` and laws in `L`, keep the promise. -/
structure Implements (ans : AllowedAnswers S') (L : Laws S') (t : ∀ q, Alg S' (S.Answer q)) : Prop where
  sure : ∀ q, T.Valid q → (t q).Sure ans (T.Ok q)
  prob : ∀ q, T.Valid q → (t q).prob L (fun a => ¬T.Good q a) ≤ .ofReal (T.eps q)

/-- Some answer is good. -/
@[expose] def Solvable : Prop := ∀ q, T.Valid q → 0 ≤ T.eps q ∧ T.eps q ≤ 1 ∧ ∃ a, T.Ok q a ∧ T.Good q a

variable {T} {ans : AllowedAnswers S'} {L : Laws S'} {t : ∀ q, Alg S' (S.Answer q)} {q : S.Query} {α : Type}
  {u : Alg S α}

theorem ans_of_laws {a} (h : T.laws.ans q a) : T.ans q a := fun v => have ⟨_, h, e⟩ := h; (h v).1 a e

theorem ans_of_small [InterfaceCode S] {c a} (h : T.small c q a) : T.ans q a := fun v => (h v).1

theorem sure_ask (v : T.Valid q) : (ask q).Sure T.ans (T.Ok q) := fun _ h => h v

theorem prob_ask (v : T.Valid q) : (ask q).prob T.laws (fun a => ¬T.Good q a) ≤ .ofReal (T.eps q) :=
  prob_ask_le fun _ h => (h v).2

theorem Implements.sure_ans (h : T.Implements ans L t) (q) : (t q).Sure ans (T.ans q) := fun a o v => h.sure q v a o

/-- The algorithm is one of the oracles that the laws allow. -/
theorem Implements.wp_le (h : T.Implements ans L t) (hL : ∀ q a, L.ans q a → ans q a) (hT : T.Solvable)
    (v : T.Valid q) (f) : (t q).wp (L.fn 0) 0 f ≤ T.laws.fn 0 q f := by
  obtain ⟨h₀, h₁, some⟩ := hT q v
  have among := Among.of_good (mod_cast h₀) (mod_cast h₁) some (fun a o => h.sure q v a (o.mono hL)) (h.prob q v)
  exact (among.mono fun _ hμ _ => hμ).le_fn f

theorem Implements.standsFor (h : T.Implements ans L t) (hL : ∀ q a, L.ans q a → ans q a) (hT : T.Solvable) :
    StandsFor ans L t T.ans T.laws T.Valid := ⟨fun _ _ => ans_of_laws, h.sure_ans, fun _ v => h.wp_le hL hT v⟩

/-- Probabilities that hold for all laws that the task allows hold when the algorithms answer. -/
theorem Implements.prob_subst (h : T.Implements ans L t) (hL : ∀ q a, L.ans q a → ans q a) (hT : T.Solvable)
    (hu : u.Asks T.ans T.Valid) (P) : (u.subst t).prob L P ≤ u.prob T.laws P := (h.standsFor hL hT).prob_subst hu P

/-- An algorithm that keeps the promise and terminates shows that some answer is good. -/
theorem Implements.solvable {p} (h : T.Implements ans L t) (hL : ∀ q a, L.ans q a → ans q a) (ne : ∀ q, (L q).Nonempty)
    (he : ∀ q, T.Valid q → 0 ≤ T.eps q ∧ T.eps q < 1) (fin : ∀ q, T.Valid q → (t q).wp (L.fn p) 1 0 ≠ ⊤) :
    T.Solvable := by
  refine fun q v => ⟨(he q v).1, (he q v).2.le, by_contra fun no => ?_⟩
  refine (ENNReal.ofReal_lt_one.2 (mod_cast (he q v).2 : (T.eps q : ℝ) < 1)).not_ge
    (one_le_of_halts (fun q _ => ne q) (fin q v) fun c => ?_)
  grw [wp_le_prob (P := fun a => ¬T.Good q a) (x := c) (y := 0) (by simp)
    fun a o good => (no ⟨a, h.sure q v a (o.mono hL), not_not.1 good⟩).elim,
    show pr _ (t q) _ ≤ _ from h.prob q v, add_zero]

/-- The oracles of the algorithms are answered by algorithms. -/
theorem Implements.subst {S'' : Interface} {ans' : AllowedAnswers S''} {L' : Laws S''} {s ok} (h : T.Implements ans L t)
    (hs : StandsFor ans' L' s ans L ok) (ht : ∀ q, T.Valid q → (t q).Asks ans ok) :
    T.Implements ans' L' fun q => (t q).subst s :=
  ⟨fun q v => hs.sure_subst (h.sure q v), fun q v => (hs.prob_subst (ht q v) _).trans (h.prob q v)⟩

end Task

end QL

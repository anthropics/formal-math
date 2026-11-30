/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Cost.Basic
public import QL.Prob.Tail.Rare
import QL.Prob.Measure.Pi

/-! # The union bound over the calls of a text -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S S' : Interface} {α : Type} {t : Alg S α} {h : ∀ q : S.Query, Alg S' (S.Answer q)} {ok : S.Query → Prop}
  {L : Laws S'} {ans good : AllowedAnswers S} {e N : ℝ≥0∞}

/-- A bad answer is paid for by its probability. -/
private theorem wp_subst_le_good {δ : S.Query → ℝ≥0∞} (hh : ∀ q, ok q → (h q).prob L (¬good q ·) ≤ δ q)
    (ht : t.Asks good ok) {f : α → ℝ≥0∞} (hf : ∀ a, f a ≤ 1) :
    (t.subst h).wp (L.fn 0) 0 f ≤ t.wp ((Laws.on good).fn δ) 0 f := by
  let capped : Fn S := fun q g => (h q).wp (L.fn 0) 0 fun a => min (g a) 1
  have fine : capped.Good ⊤ := ⟨fun q g g' c le => wp_le_add (L.good 0) fun a _ =>
    (min_le_min (le a trivial) le_add_self).trans_eq (add_min ..).symm⟩
  have values : t.wp (fun q => (h q).wp (L.fn 0) 0) 0 f ≤ min (t.wp capped 0 f) 1 :=
    wp_le_map (φ := (min · 1)) fine (fun _ _ => min_le_min_right 1) (by simp)
      (fun q _ g g' le => le_min (wp_mono (L.good 0) fun a _ => le a trivial)
        (wp_le_const fun a _ => (le a trivial).trans (min_le_right ..))) fun a _ => le_min le_rfl (hf a)
  refine (wp_subst ..).trans_le ((values.trans (min_le_left ..)).trans (wp_mono_fn (good_on ..) le_rfl fun q o g => ?_))
  refine (wp_le_prob (P := (¬good q ·)) (x := 1) (y := (Laws.on good).fn 0 q g)
    (fun a _ _ => (min_le_right ..).trans le_self_add) fun a _ right =>
      (min_le_left ..).trans ((zero_add _).ge.trans (Laws.le_fn_on (p := 0) (not_not.1 right)))).trans ?_
  exact (add_le_add_left ((mul_one _).trans_le (hh q (ht q o))) _).trans (Laws.fn_eq ..).ge

/-- The union bound: the call `q` is answered well except with probability `δ q`; good answers give a correct output. -/
theorem prob_subst_le_total {δ : S.Query → ℝ≥0∞} {Q : α → Prop} (hh : ∀ q, ok q → (h q).prob L (¬good q ·) ≤ δ q)
    (asks : t.Asks good ok) (right : t.Sure good Q) : (t.subst h).prob L (¬Q ·) ≤ t.wp ((Laws.on good).fn δ) 0 0 := by
  refine (wp_subst_le_good hh asks fun a => by split <;> simp).trans (wp_le_cost_add.trans_eq ?_)
  rw [show t.wp ((Laws.on good).fn 0) 0 _ = 0 from
    prob_eq_zero fun a o => not_not.2 (right a (o.mono fun _ _ => Laws.ans_on.1)), add_zero]

/-- The union bound for at most `N` calls, as long as the answers are good. -/
theorem prob_subst_le_of_good {Q : α → Prop} (hh : ∀ q, ok q → (h q).prob L (¬good q ·) ≤ e) (asks : t.Asks good ok)
    (calls : t.callCount good ≤ N) (right : t.Sure good Q) : (t.subst h).prob L (¬Q ·) ≤ N * e :=
  (prob_subst_le_total hh asks right).trans (wp_price_le calls)

/-- If the output is correct whenever all answers are good, and the text `h q` that answers `q` gives a bad answer with
probability at most `δ q`, the output is wrong with probability at most the total of these numbers. -/
theorem prob_subst_le_on {P : α → Prop} {δ : S.Query → ℝ≥0∞} (hg : ∀ q a, good q a → ans q a)
    (hp : ∀ q, (h q).prob L (¬good q ·) ≤ δ q) (ht : t.Sure good P) :
    (t.subst h).prob L (¬P ·) ≤ t.wp ((Laws.on ans).fn δ) 0 0 :=
  (prob_subst_le_total (ok := ⊤) (fun q _ => hp q) (fun _ _ => trivial) ht).trans
    (wp_mono_laws (fun q _ hμ a ha => hg q a (hμ a ha)) le_rfl le_rfl)

/-- If, on the queries that are asked, the texts `h q` answer in `ans` and are among the procedures that `h' q` allows,
then `t` with `h` is among the runs of `t` with `h'`. -/
theorem wp_subst_le_of_asked {S₁ S₂ : Interface} {L₁ : Laws S₁} {L₂ : Laws S₂} {h : ∀ q, Alg S₁ (S.Answer q)}
    {h' : ∀ q, Alg S₂ (S.Answer q)} (sure : ∀ q, t.Asked ans q → (h q).Sure L₁.ans (ans q))
    (le : ∀ q, t.Asked ans q → ∀ f, (h q).wp (L₁.fn 0) 0 f ≤ (h' q).wp (L₂.fn 0) 0 f) (f) :
    (t.subst h).wp (L₁.fn 0) 0 f ≤ (t.subst h').wp (L₂.fn 0) 0 f := by
  classical
  have good : Fn.Good (fun q f => (h' q).wp (L₂.fn 0) 0 fun a => if ans q a then f a else 0) ans :=
    ⟨fun q f g c e => wp_le_add (L₂.good 0) fun a _ => by split_ifs with h; exacts [e a h, zero_le]⟩
  rw [wp_subst, wp_subst]
  refine (wp_mono_fn good le_rfl fun q o f => ?_).trans (wp_mono_fn ((L₂.good 0).subst h') le_rfl fun q _ f => ?_)
  · exact (wp_mono (L₁.good 0) fun a out => (ite_eq_left (sure q o a out)).ge).trans (le q o _)
  · refine wp_mono (L₂.good 0) fun a _ => ?_
    split_ifs <;> simp

/-- The calls are replaced by texts that, on the queries that are asked, answer in `ans` and with laws in `L`. -/
theorem prob_subst_le_of_asked {P : α → Prop} {L : Laws S} {L' : Laws S'}
    (sure : ∀ q, t.Asked ans q → (h q).Sure L'.ans (ans q))
    (le : ∀ q, t.Asked ans q → ∀ f, (h q).wp (L'.fn 0) 0 f ≤ L.fn 0 q f) : (t.subst h).prob L' P ≤ t.prob L P :=
  (wp_subst_le_of_asked (h' := ask) sure le _).trans_eq (by rw [subst_ask]; rfl)

/-- The union bound for the answers of an oracle. -/
theorem prob_le_of_sure {L : Laws S} {P : α → Prop} {e : ℝ} (sure : t.Sure good P)
    (bad : ∀ q, t.Asked ⊤ q → ∀ μ ∈ L q, μ.prob {a | ¬good q a} ≤ e) (calls : t.wp ((Laws.on ⊤).fn 1) 0 0 ≤ N) :
    t.prob L (¬P ·) ≤ N * .ofReal e :=
  subst_ask t ▸ prob_subst_le_of_good (fun q o => prob_ask_le (bad q o)) (Asks.of_top fun _ => id)
    (wp_on_le_top.trans calls) sure

end QL.Alg

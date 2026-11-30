/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Lower
public import QLStatement.Base.Tie.Text.Queries
public import QL.Text.Alg.Records.Shown

/-! # The queries that an execution asks -/

public section

open scoped ENNReal

namespace QL

variable {S S' : Interface} {E α β : Type} {ans : AllowedAnswers S} {t : Alg S α}

theorem Display.answers_queries : (Display.queries ans).Answers ans := fun _ _ a call => call.2 a rfl

namespace Alg

/-- The events of an execution, complete or not, are paid for by its calls. -/
theorem Shown.le_wp {D : Display S E} {μ : List E → ℝ≥0∞} {p : S.Query → ℝ≥0∞} {τ} {f : α → ℝ≥0∞} (hD : D.Answers ans)
    (nil : μ [] = 0) (append : ∀ l l', μ (l ++ l') = μ l + μ l') (calls : ∀ q l o, D.call q l o → μ l ≤ p q)
    (notes : ∀ v l o, D.note v l o → μ l = 0) {l o} (run : t.Shown D l o) :
    μ l + o.elim 0 f ≤ t.wp ((Laws.on ans).fn p) τ f := by
  induction t generalizing l with
  | pure a =>
    obtain ⟨rfl, same⟩ := run
    obtain _ | b := o
    · simp [nil]
    · simp [nil, same b rfl]
  | note v => obtain _ | b := o <;> simp [notes v _ _ run]
  | ask q =>
    refine (add_le_add_left (calls q _ _ run) _).trans ?_
    obtain _ | a := o
    · simp [Laws.fn_eq _ p]
    · exact Laws.le_fn_on (hD q _ a run)
  | bind t k ih ih' =>
    obtain ⟨first, rfl⟩ | ⟨_, a, _, first, rest, rfl⟩ := run
    · exact ih first
    · rw [append, add_assoc]
      exact (add_le_add_right (ih' a rest) _).trans (ih (f := fun a => (k a).wp _ τ f) first)
  | loop b s ih =>
    refine le_iInf₂ fun X hX => ?_
    replace run : Behavior.Rounds (fun s => (b s).Shown D) s l o := run
    have round {s l o} (one : (b s).Shown D l o) : μ l + o.elim 0 (Sum.elim X f) ≤ X s :=
      (ih s one).trans (le_add_self.trans (hX s))
    induction run with
    | within one | last one => exact round one
    | ended one => exact (add_le_add_right zero_le _).trans (round one)
    | more one _ rest =>
      rw [append, add_assoc]
      exact (add_le_add_right rest _).trans (round one)

/-- The prices `p` of the calls add up to at most the bound for the cost. -/
theorem Shown.sum_le_wp {p : S.Query → ℝ≥0∞} {f : α → ℝ≥0∞} {l o} (run : t.Shown (.queries ans) l o) :
    (l.map p).sum + o.elim 0 f ≤ t.wp ((Laws.on ans).fn p) 0 f :=
  run.le_wp (μ := fun l => (l.map p).sum) Display.answers_queries rfl (by simp)
    (fun _ _ _ call => by simp [call.1]) fun _ _ _ noted => by simp [show _ = [] from noted]

/-- What a complete execution shows stands in the relation `R` to the list of its calls. -/
theorem Shown.queries {D : Display S E} (hD : D.Answers ans) {R : List E → List S.Query → Prop}
    (nil : R [] []) (append : ∀ {l l' qs qs'}, R l qs → R l' qs' → R (l ++ l') (qs ++ qs'))
    (calls : ∀ q l a, D.call q l (some a) → R l [q]) (notes : ∀ v l, D.note v l (some ()) → R l []) {l a}
    (run : t.Shown D l (some a)) : ∃ qs, t.Shown (.queries ans) qs (some a) ∧ R l qs := by
  refine run.whole.exists_rel Display.answers_queries nil append ?_ ?_
  · rintro q - l _ ⟨a, rfl, call⟩
    exact ⟨[q], ⟨rfl, fun _ e => Option.some.inj e ▸ hD q l a call⟩, calls q l a call⟩
  · rintro v l _ ⟨-, noted⟩
    exact ⟨[], rfl, notes v l noted⟩

/-- The number of the calls that satisfy `c`, if each of them has the price `1`. -/
theorem Shown.countP_le {p : S.Query → ℝ≥0∞} {c : S.Query → Bool} {l o} (run : t.Shown (.queries ans) l o)
    (price : ∀ q, c q → 1 ≤ p q) : l.countP c ≤ t.wp ((Laws.on ans).fn p) 0 0 := by
  refine le_trans ?_ (le_self_add.trans run.sum_le_wp)
  clear run
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_comm]
    gcongr
    split
    exacts [Nat.cast_one.trans_le (price q ‹_›), Nat.cast_zero.trans_le zero_le]

/-- The answers that the calls show. -/
abbrev _root_.QL.Display.answers (D : Display S E) : AllowedAnswers S := fun q a => ∃ l, D.call q l (some a)

theorem Out.exists_shown {D : Display S E} (notes : ∀ v, ∃ l, D.note v l (some ())) {a : α} (h : t.Out D.answers a) :
    ∃ l, t.Shown D l (some a) := by
  induction t with
  | pure => exact ⟨[], shown_pure.2 ⟨rfl, h⟩⟩
  | ask => exact h
  | note v => exact notes v
  | bind t k ih ih' =>
    obtain ⟨x, first, rest⟩ := h
    obtain ⟨_, first⟩ := ih first
    exact (ih' x rest).elim fun _ rest => ⟨_, first.bind rest⟩
  | loop b s ih =>
    exact h.loop_rec (fun _ last => (ih _ last).imp fun _ => Shown.last) fun _ _ one _ ⟨_, rest⟩ =>
      (ih _ one).elim fun _ one => ⟨_, one.more rest⟩

/-- An execution reaches each call that is asked. -/
theorem Asked.exists_shown {D : Display S E} (notes : ∀ v, ∃ l, D.note v l (some ())) {q} (h : t.Asked D.answers q) :
    ∃ before, ∀ l, D.call q l none → t.Shown D (before ++ l) none := by
  induction t with
  | pure | note => cases h
  | ask => exact ⟨[], fun _ call => h ▸ call⟩
  | bind t k ih ih' =>
    obtain early | ⟨x, first, late⟩ := h
    · exact (ih early).imp fun _ run l call => .inl ⟨run l call, rfl⟩
    · obtain ⟨_, first⟩ := first.exists_shown notes
      obtain ⟨_, rest⟩ := ih' x late
      exact ⟨_, fun l call => List.append_assoc .. ▸ first.bind (rest l call)⟩
  | loop b s ih =>
    obtain ⟨s', reach, last⟩ := h
    induction reach using Relation.ReflTransGen.head_induction_on with
    | refl => exact (ih _ last).imp fun _ run l call => .within (run l call)
    | head one _ rest =>
      obtain ⟨_, one⟩ := one.exists_shown notes
      obtain ⟨_, rest⟩ := rest
      exact ⟨_, fun l call => List.append_assoc .. ▸ one.more (rest l call)⟩

end Alg

end QL

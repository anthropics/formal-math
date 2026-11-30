/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Cost.Events

/-! # The largest total price of the calls in an execution -/

public section

namespace QL

open scoped ENNReal

/-- In every execution with answers in `ans` the prices `p` of the calls add up to at most this number. -/
@[expose] noncomputable def Alg.total {S : Interface} {α : Type} (ans : AllowedAnswers S) (p : S.Query → ℕ)
    (t : Alg S α) : ℝ≥0∞ :=
  t.wp ((Laws.on ans).fn fun q => p q) 0 0

variable {S S' : Interface} {α β : Type} {ans : AllowedAnswers S} {ans' : AllowedAnswers S'} {p : S.Query → ℕ}
  {p' : S'.Query → ℕ} {t : Alg S α} {x y : ℝ≥0∞}

@[simp] theorem Alg.total_pure (u : α) : (Alg.pure u : Alg S α).total ans p = 0 := rfl

theorem Alg.total_ask_le (q : S.Query) : (Alg.ask q).total ans p ≤ p q :=
  (Laws.fn_le_const (L := .on ans) (p := fun q => p q) (x := 0) fun _ _ => le_rfl).trans_eq (add_zero _)

theorem Alg.total_bind_le {k : α → Alg S β} (h : t.total ans p ≤ x) (h' : ∀ u, t.Out ans u → (k u).total ans p ≤ y) :
    (t.bind k).total ans p ≤ x + y := wp_bind_le (good_on ..) h h'

/-- No query costs more than `m`. -/
theorem Alg.total_le_events {m : ℕ} (h : t.Asks ans fun q => p q ≤ m) : t.total ans p ≤ m * t.events (.on ans) :=
  wp_le_mul_events zero_le fun q o => Nat.cast_le.2 (h q (o.mono fun _ _ => Laws.ans_on.1))

/-- The same, for a text with at most `n` events. -/
theorem Alg.total_le_of_events {m n : ℕ} (h : t.Asks ans fun q => p q ≤ m) (few : t.events (.on ans) ≤ n) :
    t.total ans p ≤ (m * n : ℕ) := (total_le_events h).trans (by grw [few, Nat.cast_mul])

/-- The queries that are counted are events. -/
theorem Alg.count_le_events (h : ∀ q, p q ≤ 1) : t.total ans p ≤ t.events (.on ans) := by
  simpa using total_le_events (t := t) fun q _ => h q

theorem Alg.total_subst_le {h : ∀ q, Alg S' (S.Answer q)} (sure : ∀ q, t.Asked ans q → (h q).Sure ans' (ans q))
    (le : ∀ q, t.Asked ans q → (h q).total ans' p' ≤ p q) : (t.subst h).total ans' p' ≤ t.total ans p :=
  wp_subst_le_on (T := fun q => p q) (good_on ..) sure le 0

/-- A query that is asked is paid for. -/
theorem Alg.Asked.le_total {q} (h : t.Asked ans q) : p q ≤ t.total ans p :=
  h.le_wp_on (p := fun q => p q)

theorem Alg.total_mul_le (k : ℕ) : t.total ans (fun q => p q * k) ≤ t.total ans p * k :=
  (wp_price_le_mul zero_le fun q _ => by simp [mul_comm]).trans_eq (mul_comm ..)

/-- An event costs one, and a call its price `p` besides. -/
theorem Alg.wp_le_events_add {r : S.Query → ℝ≥0∞} (le : ∀ q, r q ≤ 1 + p q) :
    t.wp ((Laws.on ans).fn r) 1 0 ≤ t.events (.on ans) + t.total ans p := by
  have both := wp_add (t := t) (f := 0) (g := 0) (τ := 1) (τ' := 1) (τ'' := 0) (good_on ans r) (by simp)
    (E' := (Laws.on ans).fn 1) (E'' := (Laws.on ans).fn fun q => p q) fun q f g =>
      (Laws.fn_mono (p' := 1 + fun q => (p q : ℝ≥0∞)) subset_rfl (le q)).trans Laws.fn_add
  rwa [add_zero] at both

theorem Alg.total_zero : t.total ans 0 ≤ (0 : ℕ) := by
  simpa using total_le_events (t := t) (ans := ans) (p := 0) (m := 0) fun _ _ => le_rfl

theorem Alg.total_scale {t : Alg (S ⊞ S') α} {ans} {d : S'.Query → ℕ} {K m : ℕ}
    (h : t.total ans (Sum.elim (fun _ => 0) d) ≤ m) :
    t.total ans (Sum.elim (fun _ => 0) fun q => K * d q) ≤ (K * m : ℕ) := by
  have e : (Sum.elim (fun _ => 0) fun q => K * d q : (S ⊞ S').Query → ℕ) = fun q => Sum.elim (fun _ => 0) d q * K := by
    funext q; cases q <;> simp [mul_comm]
  rw [e, mul_comm, Nat.cast_mul]
  exact (total_mul_le K).trans (mul_le_mul_left h _)

theorem Alg.events_answer {t : Alg (S ⊞ S') α} {g : ∀ q, Alg S (S'.Answer q)} {d : S'.Query → ℕ} {n m : ℕ}
    (h : t.events (.on (ans.add ans')) ≤ n) (sure : ∀ q, t.Asked (ans.add ans') (.inr q) → (g q).Sure ans (ans' q))
    (calls : ∀ q, t.Asked (ans.add ans') (.inr q) → (g q).events (.on ans) ≤ d q)
    (total : t.total (ans.add ans') (Sum.elim (fun _ => 0) d) ≤ m) : (t.answer g).events (.on ans) ≤ (n + m : ℕ) := by
  let p : (S ⊞ S').Query → ℝ≥0∞ := fun q => (Sum.elim (fun _ => 0) d q : ℕ)
  refine (wp_subst_le_on (T := 1 + p) (good_on ans 1) (sure_answer sure) ?_ 0).trans
    ((wp_le_events_add fun _ => le_rfl).trans ((add_le_add h total).trans_eq (Nat.cast_add ..).symm))
  rintro (q | q) o
  · exact (events_ask ..).trans (le_self_add (a := (1 : ℝ≥0∞)) (b := p (.inl q)))
  · exact wp_tick_le.trans (add_le_add_right (calls q o) 1)

/-- If every query is answered with one event, the number of events does not grow. -/
theorem Alg.events_subst_le_one {S S' : Interface} {α : Type} {ans : AllowedAnswers S} {ans' : AllowedAnswers S'}
    {t : Alg S α} {h : ∀ q, Alg S' (S.Answer q)} (sure : ∀ q, (h q).Sure ans' (ans q))
    (le : ∀ q, (h q).events (.on ans') ≤ 1) :
    (t.subst h).events (.on ans') ≤ t.events (.on ans) :=
  (wp_subst ..).trans_le <| wp_mono_fn (Laws.good_of (fun _ _ h => h) 1) le_rfl fun q _ =>
    wp_le_on (Laws.good_of (fun _ _ h => h) 1) (sure q) (le q)

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Hosted.Basic
public import QL.Text.Alg.Cost.Spaced

/-! # A budget of calls -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α : Type} {ans : AllowedAnswers S} {t : Alg S α} {T R : ℕ}

theorem serves_callsLeft : Serves ans t ans callsLeft ⊤ := by
  rintro q n - - _ ⟨_, -, o⟩ r rfl
  split_ifs at o
  · cases o
  · obtain ⟨a, o, ⟨⟩⟩ := o
    exact ⟨o, trivial⟩

theorem sure_budget : (t.budget T).Sure ans fun o => ∀ a ∈ o, t.Out ans a := by
  rintro _ ⟨_ | r, o, rfl⟩ _ ⟨⟩
  exact (sure_hosted serves_callsLeft trivial _ o r rfl).1

theorem asks_budget {ok} (h : t.Asks ans ok) : (t.budget T).Asks ans ok := by
  refine .bind (asks_hosted serves_callsLeft trivial fun q n o _ =>
    .bind (fun _ h => (not_asked_tick h).elim) fun _ _ => ?_) fun _ _ => .pure
  split_ifs
  exacts [.pure, .bind (.ask (h q o)) fun _ _ => .pure]

/-- A host that passes on the calls that it can pay for does not give up if it can pay for all. -/
theorem wp_hosted_paid {E : Fn S} {h : Host S S ℕ} {p : S.Query → ℕ} (hE : E.Good ans)
    (pays : ∀ q n g, p q ≤ n → (h q n).wp E 0 g ≤ E q fun a => g (some (a, n - p q))) {n : ℕ} {C f : α → ℝ≥0∞} {g}
    (count : t.wp ((Laws.on ans).fn fun q => p q) 0 C ≤ n) (hg : ∀ a (m : ℕ), C a ≤ m → g (some (a, m)) ≤ f a) :
    (t.hosted h n).wp E 0 g ≤ t.wp E 0 f := by
  -- if `n` covers the prices `c` of the calls that remain, the value is at most `v`
  let φ (c v : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := ⨅ _ : c ≤ n, v
  refine (wp_hosted rfl).trans_le ((wp_le_map₂ (ans := ans) (φ := φ) (good_on ..).top hE.top
    (mono := fun le le' _ => le_iInf fun h => iInf_le_of_le (le.trans h) le') (hτ := fun _ _ _ => by simp [φ])
    (marks := fun _ _ _ _ => id) (hq := fun q _ u c v le n => le_iInf fun count => ?_)
    (h := fun a _ m => le_iInf (hg a m)) n).trans (iInf_le _ count))
  refine (pays q n _ (Nat.cast_le.1 (le_self_add.trans count))).trans
    (hE.le_of_le q fun a ha => (le a ha _).trans (iInf_le _ ?_))
  rw [ENNReal.natCast_sub]
  exact ENNReal.le_sub_of_add_le_left (by simp) ((Laws.le_fn_on ha).trans count)

/-- A budget that covers all calls is not used up. -/
theorem wp_budget_le {E : Fn S} {g : Option α → ℝ≥0∞} (hE : E.Good ans) (count : t.callCount ans ≤ T) :
    (t.budget T).wp E 0 g ≤ t.wp E 0 fun a => g (some a) := by
  refine wp_hosted_paid (p := 1) hE (fun q n g paid => wp_tick_le.trans ?_)
    (by simpa [callCount, Pi.one_def] using count)
    fun _ _ _ => le_rfl
  rw [zero_add, ite_eq_right (Nat.ne_zero_of_lt paid)]
  rfl

/-- At most `T` calls are made. -/
theorem callCount_budget_le : (t.budget T).callCount ans ≤ T := by
  refine (wp_hosted rfl).trans_le ((wp_le_map (φ := fun (x : ℝ≥0∞) (n : ℕ) => x + n) (g := 0) (τ := 0)
    (good_on ans 0) (fun _ _ le _ => add_le_add_left le _) (fun _ _ => by simp) (fun q _ f g le n => ?_)
    (fun _ _ _ => zero_le) T).trans_eq (by rw [wp_zero]; exact zero_add _))
  refine wp_tick_le.trans ((zero_add _).trans_le ?_)
  obtain _ | n := n
  · exact zero_le
  refine (Laws.fn_le_const (x := (Laws.on ans).fn 0 q g + n) fun a answer => (le a (Laws.ans_on.1 answer) n).trans
    (add_le_add_left (le_add_self.trans (Laws.le_fn_on (Laws.ans_on.1 answer))) _)).trans_eq ?_
  push_cast
  rw [Pi.one_apply]
  ring

/-- The events are the calls, which are counted, and the rounds. -/
theorem events_budget_le_add : (t.budget T).events (.on ans) ≤ T + (t.budget T).wp ((Laws.on ans).fn 0) 1 0 := by
  refine le_trans ?_ (add_le_add_left (callCount_budget_le (t := t) (ans := ans)) _)
  simpa using wp_add (t := t.budget T) (τ := 1) (τ' := 0) (τ'' := 1) (f := 0) (g := 0) (good_on ans 1) (by simp)
    fun q f g => by simpa using Laws.fn_add (L := .on ans) (p := 1) (p' := 0) (q := q) (f := f) (g := g)

/-! ## Texts with few rounds between two calls -/

namespace Spaced

/-- Under a budget of `T` calls, each at the price `c` and with one round for the count. -/
private theorem wp_budget (h : Spaced ans ⊤ R t) (c : ℝ≥0∞) (T : ℕ) :
    (t.budget T).wp ((Laws.on ans).fn fun _ => c) 1 0 ≤ (1 + c) * R * (T + 1) := by
  let E : FnT S ℕ := fun q g n => 1 + n.casesOn 0 fun n => (Laws.on ans).fn (fun _ => c) q fun a => g a n
  have good : E.Good ans := .of_apply fun q f g c e n => by
    cases n
    exacts [le_add_self, (add_le_add_right ((good_on ans _).le q _ _ c fun a ha => e a ha _) 1).trans_eq
      (add_left_comm ..)]
  have gain q n : E q (fun _ m => R * (1 + c) + (1 + c) * R * m) n ≤ 1 + c + (1 + c) * R * n := by
    obtain _ | n := n
    · simp [E]
    · refine (add_le_add_right (Laws.fn_le_const (x := R * (1 + c) + (1 + c) * R * n) fun _ _ => le_rfl) 1).trans_eq ?_
      push_cast
      ring
  have cost q n : E q (fun _ m => (1 + c) * R * m) n ≤ 1 + c + (1 + c) * R * n :=
    (good.mono_apply q (fun _ _ _ => le_add_self) n).trans (gain q n)
  have hosted : (t.hosted callsLeft T).wp ((Laws.on ans).fn fun _ => c) 1 0 ≤ t.wp E 1 (fun _ n => (1 + c) * R * n) T :=
    (wp_hosted rfl).trans_le ((wp_le_apply (c := 0) good le_rfl
      (fun _ _ _ n => wp_tick_le.trans (by cases n <;> simp [E])) (fun _ _ _ => zero_le) T).trans_eq (zero_add _))
  unfold Spaced at h
  refine hosted.trans ((h _ E (fun n => (1 + c) * R * n) 1 (1 + c) le_self_add ⟨good, cost, fun q _ => gain q⟩
    T).trans_eq ?_)
  simp only [Payoff.add_apply]
  ring

/-- Under a budget of `T` calls the number of events is bounded. -/
theorem events_budget (h : Spaced ans ⊤ R t) (T : ℕ) : (t.budget T).events (.on ans) ≤ (2 * R * (T + 1) : ℕ) :=
  (h.wp_budget 1 T).trans_eq (by push_cast; ring)

/-- So is the number of rounds. -/
theorem rounds_budget (h : Spaced ans ⊤ R t) (T : ℕ) : (t.budget T).wp ((Laws.on ans).fn 0) 1 0 ≤ (R * (T + 1) : ℕ) :=
  (h.wp_budget 0 T).trans_eq (by push_cast; ring)

end Spaced

end QL.Alg

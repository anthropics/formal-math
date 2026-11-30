/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Course.Yields
import QL.Text.Alg.Semantics.Notes

/-! # Recursive texts

`recurse R body k q` is `body q` with its calls to itself carried out to the depth `k`. If the calls go down in rank,
what holds of the body holds of the recursion; weights bound the number of events. -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S R : Interface} {body : ∀ q, Alg (S ⊞ R) (R.Answer q)} {ans : AllowedAnswers S} {cor : AllowedAnswers R}
  {okS : S.Query → Prop} {ok : R.Query → Prop} {rank : R.Query → ℕ}

/-- On the queries in `ok` the text `body` is correct if its calls to itself are, and these are made on queries in `ok`
of smaller rank; its other calls lie in `okS`. -/
abbrev Descends (body : ∀ q, Alg (S ⊞ R) (R.Answer q)) (ans : AllowedAnswers S) (cor : AllowedAnswers R)
    (okS : S.Query → Prop) (ok : R.Query → Prop) (rank : R.Query → ℕ) : Prop :=
  ∀ q, ok q → Abides (ans.add cor) (Sum.elim okS fun q' => ok q' ∧ rank q' < rank q) (body q) (cor q)

namespace Descends

theorem of_calls (calls : ∀ q, ok q → ∀ q', (body q).Asked (ans.add cor) (.inr q') → ok q' ∧ rank q' < rank q)
    (sure : ∀ q, ok q → (body q).Sure (ans.add cor) (cor q)) : Descends body ans cor ⊤ ok rank :=
  fun q hq => ⟨sure q hq, fun | .inl _, _ => trivial | .inr q', asked => calls q hq q' asked⟩

variable (h : Descends body ans cor okS ok rank) {k : ℕ} {q : R.Query}
include h

theorem recurse (hq : ok q) (deep : rank q < k) : Abides ans okS (recurse R body k q) (cor q) :=
  depth_induction (P := fun k q => Abides ans okS (.recurse R body k q) (cor q))
    (fun _ q hq ih => (h q hq).answer fun q' hq' => ih q' hq'.1 hq'.2) hq deep

/-- More is known of the other calls. -/
theorem and_asks {P : S.Query → Prop} (asks : ∀ q, ok q → ∀ q', (body q).Asked (ans.add cor) (.inl q') → P q') :
    Descends body ans cor P ok rank :=
  fun q hq => ⟨(h q hq).sure, fun | .inl q', asked => asks q hq q' asked | .inr _, asked => (h q hq).asks _ asked⟩

theorem notes_recurse {P : BinaryTree → Prop} (notes : ∀ q, ok q → (body q).Notes (ans.add cor) P) (hq : ok q)
    (deep : rank q < k) : (Alg.recurse R body k q).Notes ans P :=
  (depth_induction
    (P := fun k q => Abides ans okS (Alg.recurse R body k q) (cor q) ∧ (Alg.recurse R body k q).Notes ans P)
    (fun _ q hq ih =>
      have ih q' (lower : ok q' ∧ rank q' < rank q) := ih q' lower.1 lower.2
      ⟨(h q hq).answer fun q' lower => (ih q' lower).1, (notes q hq).answer_asked
        (fun q' asked => (ih q' ((h q hq).asks _ asked)).1.sure) fun q' asked => (ih q' ((h q hq).asks _ asked)).2⟩)
    hq deep).2

/-- The number of events, if the body has at most `n` events and its calls to itself weigh less than `w q`. -/
theorem events_recurse_le {n : ℕ} {w : R.Query → ℕ} (events : ∀ q, ok q → (body q).events (.on (ans.add cor)) ≤ n)
    (light : ∀ q, ok q → (body q).total (ans.add cor) (Sum.elim 0 w) + 1 ≤ w q) (hq : ok q) (deep : rank q < k) :
    (Alg.recurse R body k q).events (.on ans) ≤ (w q * n : ℕ) := by
  refine (Spends.recurse (L := .on ans) (p := 1) (τ := 1) (T := fun q => ((w q * n : ℕ) : ℝ≥0∞))
    (fun q hq => .of_wp (h q hq) @fun _ => ?_) hq deep).cost
  let weight : (S ⊞ R).Query → ℕ := Sum.elim 0 w
  calc _ ≤ (body q).events (.on (ans.add cor)) + (body q).total (ans.add cor) fun q' => weight q' * n :=
        wp_le_events_add (by rintro (q' | q') <;> simp [weight, add_comm])
    _ ≤ n + (body q).total (ans.add cor) weight * n := add_le_add (events q hq) (total_mul_le n)
    _ = ((body q).total (ans.add cor) weight + 1) * n := by ring
    _ ≤ (w q * n : ℕ) := by grw [light q hq, Nat.cast_mul]

end Descends

/-- If the body yields `f q` when its calls to itself are answered by `f`, so does the recursion; `T` solves the
recurrence for the weight of the calls to the oracles. -/
theorem Yields.recurse {f : ∀ q, R.Answer q} {okS : S.Query → Prop} {w : S.Query → ℕ} {T : R.Query → ℕ}
    (h : ∀ q, ok q →
      Yields (ans.add (graph f)) (Sum.elim okS fun q' => ok q' ∧ rank q' < rank q) (Sum.elim w T) (body q) (f q) (T q))
    (one : ∀ q, okS q → ∃ x, ∀ y, ans q y ↔ y = x) {k q} (hq : ok q) (deep : rank q < k) :
    Yields ans okS w (Alg.recurse R body k q) (f q) (T q) :=
  depth_induction (P := fun k q => Yields ans okS w (.recurse R body k q) (f q) (T q))
    (fun _ q hq ih => (h q hq).answer one fun q' hq' => ⟨f q', fun _ => .rfl, ih q' hq'.1 hq'.2⟩) hq deep

end QL.Alg

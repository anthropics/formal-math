/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Text.Alg.Records.Queries
public import QL.Text.Alg.Cost.Total
public import QLStatement.Base.Tie.Text.Queries

/-! # Algorithms whose list of calls does not depend on the answers -/

public section

namespace QL

variable {S S' : Interface} {α β σ : Type} {t : Alg S α} {qs qs' : List S.Query}

namespace Alg

/-- The prices of the calls of an execution are at most the worst case. -/
theorem Shown.sum_le_total {ans : AllowedAnswers S} {p : S.Query → ℕ} {n : ℕ}
    {a} (run : t.Shown (.queries ans) qs (some a)) (total : t.total ans p ≤ n) : (qs.map p).sum ≤ n := by
  have paid := (le_self_add.trans (run.sum_le_wp (p := fun q => p q) (f := 0))).trans total
  exact_mod_cast (Nat.cast_list_sum _).trans_le ((congrArg _ List.map_map).trans_le paid)

/-- Only the members up to the one that returns something are paid for. -/
theorem Shown.sum_le_firstSome {ans : AllowedAnswers S} {p : S.Query → ℕ} {l : List β} {f : β → Alg S (Option α)}
    {T : β → ℕ} {y} (each : ∀ x ∈ l, (f x).total ans p ≤ T x)
    (run : (firstSome l f).Shown (.queries ans) qs (some (some y))) :
    ∃ i, ∃ inside : i < l.length, (f l[i]).Out ans (some y) ∧ (qs.map p).sum ≤ ((l.take (i + 1)).map T).sum := by
  obtain ⟨_ | _, loop, ⟨⟩⟩ := shown_map.1 run
  clear run
  induction l generalizing qs with
  | nil =>
    cases loop with
    | last one | more one => cases (shown_pure.1 one).2
  | cons x l ih =>
    rw [List.forall_mem_cons] at each
    cases loop with
    | last one =>
      obtain ⟨_, one, result⟩ := shown_map.1 one
      obtain ⟨_ | _, first, rfl⟩ := shown_map.1 one <;> cases result
      exact ⟨0, by simp, first.out Display.answers_queries, by simpa using first.sum_le_total each.1⟩
    | more one rest =>
      obtain ⟨_, one, result⟩ := shown_map.1 one
      obtain ⟨_ | _, first, rfl⟩ := shown_map.1 one <;> cases result
      obtain ⟨i, inside, out, paid⟩ := ih each.2 rest
      exact ⟨i + 1, by simpa, out, by simpa using Nat.add_le_add (first.sum_le_total each.1) paid⟩

/-- Whatever the answers are, every complete execution of `t` makes the calls `qs`, in this order. -/
@[expose] def Lists (t : Alg S α) (qs : List S.Query) : Prop := ∀ l a, t.Shown (.queries ⊤) l (some a) → l = qs

namespace Lists

theorem pure {a : α} : (pure a : Alg S α).Lists [] := fun _ _ run => (shown_pure.1 run).1

theorem ask {q : S.Query} : (ask q).Lists [q] := fun _ _ run => run.1

theorem bind {k : α → Alg S β} (h : t.Lists qs) (h' : ∀ a, (k a).Lists qs') : (t.bind k).Lists (qs ++ qs') :=
  fun _ _ run => by
    obtain ⟨_, a, _, first, rest, rfl⟩ := shown_bind.1 run
    rw [h _ _ first, h' a _ _ rest]

/-- The rest makes no call. -/
theorem first {k : α → Alg S β} (h : t.Lists qs) (h' : ∀ a, (k a).Lists []) : (t.bind k).Lists qs :=
  List.append_nil qs ▸ h.bind h'

theorem step [Enc α] {line} {a : α} : (Alg.step line a : Alg S α).Lists [] :=
  first (fun _ _ run => run) fun _ => pure

theorem step_bind [Enc α] {line} {a : α} {k : α → Alg S β} (h : (k a).Lists qs) :
    ((Alg.step line a).bind k).Lists qs := by
  intro seen o run
  obtain ⟨_, _, _, first, rest, rfl⟩ := shown_bind.1 run
  obtain ⟨_, noted, rfl⟩ := shown_map.1 first
  simpa [show _ = [] from noted] using h _ _ rest

theorem forEach {l : List β} {s : σ} {f : β → σ → Alg S σ} {g : β → List S.Query} (h : ∀ x s, (f x s).Lists (g x)) :
    (forEach l s f).Lists (l.flatMap g) := by
  induction l generalizing s with
  | nil =>
    intro _ _ run
    cases run with
    | last one => exact (shown_pure.1 one).1
    | more one => cases (shown_pure.1 one).2
  | cons x l ih =>
    intro _ a run
    cases run with
    | last one => obtain ⟨_, -, ⟨⟩⟩ := shown_map.1 one
    | more one rest =>
      obtain ⟨s', first, ⟨⟩⟩ := shown_map.1 one
      exact congrArg₂ _ (h _ _ _ _ first) (ih (s := s') _ a rest)

theorem tab {ι : Type} [Enumeration ι] [DecidableEq ι] {f : ι → Alg S β} {g : ι → List S.Query}
    (h : ∀ i, (f i).Lists (g i)) :
    (tab f).Lists (Enumeration.list.flatMap g) := by
  refine first (forEach fun i _ => (h i).first fun _ => pure) fun l => ?_
  split
  · exact pure
  · intro _ _ run
    obtain ⟨_, -, ⟨⟩⟩ := run.out (ans := ⊤) fun _ _ _ _ => trivial

theorem subst {h : ∀ q : S.Query, Alg S' (S.Answer q)} {g : S.Query → List S'.Query} (calls : t.Lists qs)
    (each : ∀ q, (h q).Lists (g q)) : (t.subst h).Lists (qs.flatMap g) := fun l a run => by
  have seen : t.Shown ((Display.queries ⊤).withCalls fun q => (h q).Shown (.queries ⊤)) l (some a) :=
    Shown.of_subst (D := .queries ⊤) (ans' := ⊤) rfl (fun _ _ _ _ => trivial) (fun _ _ _ _ => id) run
  obtain ⟨_, asked, rfl⟩ := seen.queries (fun _ _ _ _ => trivial) (R := fun l qs => l = qs.flatMap g) rfl
    (by rintro _ _ _ _ rfl rfl; exact List.flatMap_append.symm)
    (fun q l a call => (each q l a call).trans (List.flatMap_singleton ..).symm) fun _ _ => id
  rw [calls _ _ asked]

end Lists

end Alg

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Order.Lattice.Nat
public import QL.Tactic.Small

/-! # Repeated rounds: measures that grow or fall; rounds that may return a result -/

public section

open Relation

variable {σ α β : Type*}

/-! ## Measures -/

/-- Each round has increased the measure `μ`, or the rounds have come to a fixed point. -/
theorem le_measure_iterate_or_fixed {f : α → α} {μ : α → ℕ} (grows : ∀ x, f x ≠ x → μ x < μ (f x)) (x : α)
    (n : ℕ) : μ x + n ≤ μ (f^[n] x) ∨ f (f^[n] x) = f^[n] x := by
  induction n with
  | zero => exact .inl le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases fixed : f (f^[n] x) = f^[n] x
    · exact .inr (congrArg f fixed)
    · exact .inl ((ih.resolve_right fixed).trans_lt (grows _ fixed))

/-- Induction on a depth that exceeds the rank. -/
@[elab_as_elim] theorem depth_induction {ok : σ → Prop} {rank : σ → ℕ} {P : ℕ → σ → Prop}
    (step : ∀ k q, ok q → (∀ q', ok q' → rank q' < rank q → P k q') → P (k + 1) q) {k q} (hq : ok q)
    (deep : rank q < k) : P k q := by
  induction k generalizing q with
  | zero => omega
  | succ k ih => exact step k q hq fun q' hq' lt => ih hq' (by omega)

/-- If the chains from `s` have bounded length, the greatest length `m` of a chain falls with each step. -/
theorem exists_measure_of_chains {r : σ → σ → Prop} {s : σ} {N : ℕ}
    (short : ∀ n (c : ℕ → σ), c 0 = s → (∀ i < n, r (c i) (c (i + 1))) → n ≤ N) :
    ∃ (I : σ → Prop) (m : σ → ℕ), I s ∧ (∃ c : ℕ → σ, c 0 = s ∧ ∀ i < m s, r (c i) (c (i + 1))) ∧
      ∀ x y, I x → r x y → I y ∧ m y < m x := by
  let lengths x := {n | ∃ c : ℕ → σ, c 0 = x ∧ ∀ i < n, r (c i) (c (i + 1))}
  have prepend {x y n} (o : r x y) (h : n ∈ lengths y) : n + 1 ∈ lengths x := by
    obtain ⟨c, rfl, chain⟩ := h
    refine ⟨Nat.rec x fun i _ => c i, rfl, ?_⟩
    rintro (_ | i) hi
    exacts [o, chain i (by omega)]
  have inhabited x : (lengths x).Nonempty := ⟨0, fun _ => x, rfl, nofun⟩
  have start : N ∈ upperBounds (lengths s) := fun n ⟨c, e, chain⟩ => short n c e chain
  refine ⟨fun x => N ∈ upperBounds (lengths x), (sSup <| lengths ·), start, Nat.sSup_mem (inhabited s) ⟨N, start⟩,
    fun x y hx o => ?_⟩
  have hy : N ∈ upperBounds (lengths y) := fun n hn => (Nat.le_succ n).trans (hx (prepend o hn))
  exact ⟨hy, le_csSup ⟨N, hx⟩ (prepend o (Nat.sSup_mem (inhabited y) ⟨N, hy⟩))⟩

/-! ## Rounds that return a new state or a result -/

namespace QL

/-- A fold that may end early: the round on `x` from the state `s` returns a new state or a result, `v x s`. -/
@[expose] def untilValue (v : β → σ → σ ⊕ α) : List β → σ → σ ⊕ α
  | [], s => .inl s
  | x :: l, s => (v x s).elim (untilValue v l) .inr

/-- The invariant `I` holds at the end, or a round has returned a result in `Q`. -/
theorem untilValue_spec {v : β → σ → σ ⊕ α} {l : List β} {s : σ} {I : List β → σ → Prop} {Q : α → Prop} (start : I [] s)
    (round : ∀ u x r s, l = u ++ x :: r → I u s → (v x s).elim (I (u ++ [x])) Q) :
    (untilValue v l s).elim (I l) Q := by
  induction l generalizing s I with
  | nil => exact start
  | cons x l ih =>
    have first := round [] x l s rfl start
    rw [untilValue]
    cases e : v x s <;> rw [e] at first
    exacts [ih (I := fun u => I (x :: u)) first fun u y r s e => round (x :: u) y r s (congrArg _ e), first]

theorem untilValue_inl (f : σ → β → σ) (l : List β) (s : σ) :
    untilValue (α := α) (fun x s => .inl (f s x)) l s = .inl (l.foldl f s) := by
  induction l generalizing s <;> simp [untilValue, *]

end QL

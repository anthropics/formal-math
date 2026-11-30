/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Cost.Spends
import QL.Comb.List.Basic
import QL.Comb.List.Split

/-! # Loops over intervals with invariants indexed by the counter

The rules for `Abides` and `Sure` forget the cost. -/

public section

namespace QL.Alg

variable {S : Interface} {σ α : Type} {ans : AllowedAnswers S} {L : Laws S}
  {B : Type} [CommSemiring B] [PartialOrder B] [CanonicallyOrderedAdd B] [IsOrderedRing B]
  {p : S.Query → B} {τ r N : B} {a n : ℕ} {s : σ} {ok : S.Query → Prop} {P : α → Prop} (I : ℕ → σ → Prop)

section Up

variable {f : ℕ → σ → Alg S σ} {g : ℕ → σ → Alg S (σ ⊕ α)}

/-- A loop over `a, …, a + n - 1`. -/
theorem Spends.forRange' (h₀ : I a s)
    (h : ∀ i, a ≤ i → i < a + n → ∀ s, I i s → Spends ans ok L p τ (f i s) r (I (i + 1)))
    (hN : n ≤ N := by count_rounds) :
    Spends ans ok L p τ (Alg.forEach (List.range' a n) s f) (N * (r + τ) + τ) (I (a + n)) := by
  simpa using Spends.forEach (l := List.range' a n) (hN := by simpa) (fun u => I (a + u.length)) h₀
      fun u i v s e hs => by
    obtain ⟨rfl, lt⟩ := List.range'_eq_append_cons e
    simpa [Nat.add_assoc] using h _ (by omega) (by omega) s hs

theorem Spends.forRange (h₀ : I 0 s) (h : ∀ i < n, ∀ s, I i s → Spends ans ok L p τ (f i s) r (I (i + 1)))
    (hN : n ≤ N := by count_rounds) : Spends ans ok L p τ (Alg.forEach (List.range n) s f) (N * (r + τ) + τ) (I n) := by
  simpa [List.range_eq_range'] using Spends.forRange' I h₀ (fun i _ lt => h i (by omega)) hN

/-- A loop over `a, …, a + n - 1` that a round may leave. -/
theorem Spends.untilRange' (h₀ : I a s)
    (h : ∀ i, a ≤ i → i < a + n → ∀ s, I i s → Spends ans ok L p τ (g i s) r (Sum.elim (I (i + 1)) P))
    (hN : n ≤ N := by count_rounds) :
    Spends ans ok L p τ (Alg.forEachUntil (List.range' a n) s g) (N * (r + τ) + τ) (Sum.elim (I (a + n)) P) := by
  simpa using Spends.forEachUntil (l := List.range' a n) (P := P) (hN := by simpa) (fun u => I (a + u.length)) h₀
      fun u i v s e hs => by
    obtain ⟨rfl, lt⟩ := List.range'_eq_append_cons e
    simpa [Nat.add_assoc] using h _ (by omega) (by omega) s hs

theorem Abides.forRange' (h₀ : I a s) (h : ∀ i, a ≤ i → i < a + n → ∀ s, I i s → Abides ans ok (f i s) (I (i + 1))) :
    Abides ans ok (Alg.forEach (List.range' a n) s f) (I (a + n)) :=
  (Spends.forRange' I h₀ fun i le lt s hs => (h i le lt s hs).spends).toAbides

theorem Abides.forRange (h₀ : I 0 s) (h : ∀ i < n, ∀ s, I i s → Abides ans ok (f i s) (I (i + 1))) :
    Abides ans ok (Alg.forEach (List.range n) s f) (I n) :=
  (Spends.forRange I h₀ fun i lt s hs => (h i lt s hs).spends).toAbides

theorem Abides.untilRange' (h₀ : I a s)
    (h : ∀ i, a ≤ i → i < a + n → ∀ s, I i s → Abides ans ok (g i s) (Sum.elim (I (i + 1)) P)) :
    Abides ans ok (Alg.forEachUntil (List.range' a n) s g) (Sum.elim (I (a + n)) P) :=
  (Spends.untilRange' I h₀ fun i le lt s hs => (h i le lt s hs).spends).toAbides

theorem Sure.forRange' (h₀ : I a s) (h : ∀ i, a ≤ i → i < a + n → ∀ s, I i s → Sure ans (f i s) (I (i + 1))) :
    Sure ans (Alg.forEach (List.range' a n) s f) (I (a + n)) :=
  (Abides.forRange' I h₀ fun i le lt s hs => .of_sure (h i le lt s hs)).sure

theorem Sure.forRange (h₀ : I 0 s) (h : ∀ i < n, ∀ s, I i s → Sure ans (f i s) (I (i + 1))) :
    Sure ans (Alg.forEach (List.range n) s f) (I n) :=
  (Abides.forRange I h₀ fun i lt s hs => .of_sure (h i lt s hs)).sure

theorem Sure.untilRange' (h₀ : I a s)
    (h : ∀ i, a ≤ i → i < a + n → ∀ s, I i s → Sure ans (g i s) (Sum.elim (I (i + 1)) P)) :
    Sure ans (Alg.forEachUntil (List.range' a n) s g) (Sum.elim (I (a + n)) P) :=
  (Abides.untilRange' I h₀ fun i le lt s hs => .of_sure (h i le lt s hs)).sure

end Up

section Down

variable {f : ℕ → σ → Alg S σ} (h₀ : I n s)
include h₀

/-- A loop over `n, n - 1, …, 1`. -/
theorem Spends.forDown (h : ∀ i < n, ∀ s, I (i + 1) s → Spends ans ok L p τ (f (i + 1) s) r (I i))
    (hN : n ≤ N := by count_rounds) :
    Spends ans ok L p τ (Alg.forEach (List.range' 1 n).reverse s f) (N * (r + τ) + τ) (I 0) := by
  simpa using Spends.forEach (l := (List.range' 1 n).reverse) (hN := by simpa) (fun u => I (n - u.length)) h₀
      fun u x v s e hs => by
    have := List.reverse_range'_eq_append_cons e
    obtain ⟨i, rfl⟩ : ∃ i, x = i + 1 := ⟨x - 1, by omega⟩
    rw [show n - (u ++ [i + 1]).length = i by simp; omega]
    exact h i (by omega) s (show n - u.length = i + 1 by omega ▸ hs)

theorem Abides.forDown (h : ∀ i < n, ∀ s, I (i + 1) s → Abides ans ok (f (i + 1) s) (I i)) :
    Abides ans ok (Alg.forEach (List.range' 1 n).reverse s f) (I 0) :=
  (Spends.forDown I h₀ fun i lt s hs => (h i lt s hs).spends).toAbides

theorem Sure.forDown (h : ∀ i < n, ∀ s, I (i + 1) s → Sure ans (f (i + 1) s) (I i)) :
    Sure ans (Alg.forEach (List.range' 1 n).reverse s f) (I 0) :=
  (Abides.forDown I h₀ fun i lt s hs => .of_sure (h i lt s hs)).sure

end Down

end QL.Alg

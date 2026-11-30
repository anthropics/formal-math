/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Nat.Notation
import Mathlib.Order.Fin.Basic

/-! # Rules for `Fin.foldl` -/

namespace Crypto

variable {α β σ : Type*} {n : ℕ}

/-- The invariant rule. -/
public theorem foldl_inv {f : σ → Fin n → σ} (I : ℕ → σ → Prop) {s : σ} (start : I 0 s)
    (round : ∀ (i : Fin n) s, I i s → I (i + 1) (f s i)) : I n (Fin.foldl n f s) := by
  induction n with
  | zero => simpa using start
  | succ n ih => rw [Fin.foldl_succ_last]; exact round (.last n) _ (ih fun i => round i.castSucc)

/-- The state before round `i` is `g i`. -/
public theorem foldl_eq {f : σ → Fin n → σ} {s : σ} (g : ℕ → σ) (start : s = g 0)
    (round : ∀ i : Fin n, f (g i) i = g (i + 1)) : Fin.foldl n f s = g n :=
  foldl_inv (fun i s => s = g i) start fun i _ h => h ▸ round i

/-- A loop whose round `i` changes only entry `i` of one vector in the state. -/
public theorem foldl_entry {f : σ → Fin n → σ} (e : (Fin n → α) → σ) (g : Fin n → α → α)
    (round : ∀ y i, f (e y) i = e (Function.update y i (g i (y i)))) (y : Fin n → α) :
    Fin.foldl n f (e y) = e fun i => g i (y i) :=
  (foldl_eq (fun k => e fun j => if j < k then g j (y j) else y j) (by simp) fun i => by
    rw [round]; congr 1; funext j; grind).trans (by simp)

/-- Updating each entry in turn is a map. -/
public theorem foldl_update (g : Fin n → α → α) (x : Fin n → α) :
    Fin.foldl n (fun x i => Function.update x i (g i (x i))) x = fun i => g i (x i) :=
  foldl_entry id g (fun _ _ => rfl) x

/-- A pass over a vector: round `i` replaces `x i` by `y i` and `c i` by `c (i + 1)`. -/
public theorem foldl_pass {f : (Fin n → α) × β → Fin n → (Fin n → α) × β} {x y : Fin n → α} (c : ℕ → β)
    (round : ∀ i z, z i = x i → f (z, c i) i = (Function.update z i (y i), c (i + 1))) {c₀ c₁ : β}
    (start : c₀ = c 0 := by rfl) (stop : c₁ = c n := by rfl) : Fin.foldl n f (x, c₀) = (y, c₁) :=
  (foldl_eq (fun k => (fun j : Fin n => if j < k then y j else x j, c k)) (by simp [start]) fun i => by
    rw [round _ _ (by simp)]; congr 1; funext j; grind).trans (by simp [stop])

/-- A loop that keeps the second component of its state. -/
public theorem foldl_keep_snd (f : α × β → Fin n → α) (s : α × β) :
    Fin.foldl n (fun s i => (f s i, s.2)) s = (Fin.foldl n (fun x i => f (x, s.2) i) s.1, s.2) := by
  induction n <;> simp [Fin.foldl_succ_last, *]

/-- A loop that keeps the first component of its state. -/
public theorem foldl_keep_fst (f : α × β → Fin n → β) (s : α × β) :
    Fin.foldl n (fun s i => (s.1, f s i)) s = (s.1, Fin.foldl n (fun x i => f (s.1, x) i) s.2) := by
  induction n <;> simp [Fin.foldl_succ_last, *]

/-- A ladder: round `i` takes `C i` in `c` to `C (i + 1)` in the next entry, which is clear. -/
public theorem foldl_ladder {f : σ → Fin n → σ} (e : (Fin (n + 1) → Bool) → σ) (C : ℕ → Bool)
    (round : ∀ c (i : Fin n), c ⟨i, by omega⟩ = C i → c ⟨1 + i, by omega⟩ = false →
      f (e c) i = e (Function.update c ⟨1 + i, by omega⟩ (C (i + 1))))
    {c : Fin (n + 1) → Bool} (start : ∀ j, c j = if j.1 = 0 then C 0 else false) :
    Fin.foldl n f (e c) = e fun j => C j := by
  refine (foldl_eq (fun k => e fun j => if j.1 ≤ k then C j else false) ?_ fun k => ?_).trans (by simp [Fin.is_le])
  · congr 1; funext j; grind
  · rw [round _ _ (by simp) (by simp)]; congr 1; funext j; grind

end Crypto

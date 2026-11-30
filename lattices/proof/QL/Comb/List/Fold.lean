/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.MinMax
public import Crypto.Util.List
public import QL.Tactic.Small
import Batteries.Data.Fin.Fold
import Crypto.Util.Foldl
import QL.Comb.Iterate
import QL.Comb.List.Basic

/-! # Folds: invariants, closed forms, intermediate states, maxima, costs -/

public section

namespace List

variable {α β : Type*} {l u v : List α} {d : α} {n : ℕ}

/-! ## Invariants -/

/-- An invariant of the part `u` of `l` that has been read and the state. -/
theorem foldl_prefix_induction {f : β → α → β} {b : β} (P : List α → β → Prop) (h₀ : P [] b)
    (h : ∀ u a v x, l = u ++ a :: v → P u x → P (u ++ [a]) (f x a)) (e : l = u ++ v) : P u (u.foldl f b) := by
  simpa [QL.untilValue_inl] using QL.untilValue_spec (α := Empty) (v := fun a x => .inl (f x a)) (l := u)
    (Q := nofun) h₀ fun u' a r x e' => h u' a (r ++ v) x (by simp [e, e'])

theorem foldl_finRange_induction {f : β → Fin n → β} {b : β} (P : ℕ → β → Prop) (h₀ : P 0 b)
    (h : ∀ (j : Fin n) b, P j b → P (j + 1) (f b j)) : P n ((finRange n).foldl f b) := by
  rw [← Fin.foldl_eq_foldl_finRange]
  exact Crypto.foldl_inv P h₀ h

/-! ## Closed forms -/

theorem foldl_add_eq_add_sum {M : Type*} [AddMonoid M] (f : α → M) (s : M) (l : List α) :
    l.foldl (fun t a => t + f a) s = s + (l.map f).sum := by
  induction l generalizing s <;> simp [*, add_assoc]

theorem foldl_concat_map (g : β → α) (l : List β) (u : List α) : l.foldl (fun u x => u ++ [g x]) u = u ++ l.map g := by
  simp [foldl_append_eq_append, ← flatMap_def, ← map_eq_flatMap]

/-! ## The intermediate states -/

theorem dropLast_scanl_concat_foldl {σ : Type*} (f : σ → α → σ) (s : σ) (l : List α) :
    (l.scanl f s).dropLast ++ [l.foldl f s] = l.scanl f s := by
  rw [← getLast_scanl scanl_ne_nil, dropLast_concat_getLast]

theorem dropLast_scanl_concat {σ : Type*} (f : σ → α → σ) (s : σ) (l : List α) (x : α) :
    ((l ++ [x]).scanl f s).dropLast = (l.scanl f s).dropLast ++ [l.foldl f s] := by
  rw [dropLast_scanl_concat_foldl, scanl_append]
  simp [dropLast_append_of_ne_nil]

theorem of_mem_scanl {σ : Type*} {f : σ → α → σ} {s x : σ} {I : σ → Prop}
    (inv : ∀ u, u <+: l → I (u.foldl f s)) (hx : x ∈ l.scanl f s) : I x := by
  obtain ⟨j, hj, rfl⟩ := getElem_of_mem hx
  rw [getElem_scanl]
  exact inv _ (take_prefix ..)

/-! ## Maxima and minima -/

theorem foldr_max_zero_le_iff {l : List ℕ} : l.foldr max 0 ≤ n ↔ ∀ a ∈ l, a ≤ n := by simp [Crypto.foldr_max_le_iff]

/-- An operation that returns one of its arguments returns one of the members. -/
theorem foldr_choice {op : α → α → α} (h : ∀ x y, op x y = x ∨ op x y = y) (l : List α) (d : α) :
    l.foldr op d = d ∨ l.foldr op d ∈ l := by
  induction l with
  | nil => exact .inl rfl
  | cons a l ih =>
    rw [foldr_cons]
    obtain e | e := h a (l.foldr op d) <;> rw [e]
    exacts [.inr mem_cons_self, ih.imp_right (mem_cons_of_mem a)]

theorem foldr_max_eq_or_mem [LinearOrder α] (l : List α) (d : α) : l.foldr max d = d ∨ l.foldr max d ∈ l :=
  foldr_choice max_choice l d

theorem exists_argmin [LinearOrder β] (f : α → β) (h : l ≠ []) : ∃ a ∈ l, l.argmin f = some a ∧ ∀ b ∈ l, f a ≤ f b :=
  have ⟨a, e⟩ := Option.ne_none_iff_exists'.1 ((argmin_eq_none (f := f)).not.2 h)
  ⟨a, argmin_mem e, e, fun _ hb => le_of_mem_argmin hb e⟩

theorem exists_argmax [LinearOrder β] (f : α → β) (h : l ≠ []) : ∃ a ∈ l, l.argmax f = some a ∧ ∀ b ∈ l, f b ≤ f a :=
  exists_argmin (β := βᵒᵈ) f h

end List

/-! ## Costs -/

namespace QL

variable {σ β : Type*}

/-- The sum of `c s y` over the members `y` of a list, `s` being the state of the fold when `y` is met. -/
@[expose] def foldCost (g : σ → β → σ) (c : σ → β → ℕ) : σ → List β → ℕ
  | _, [] => 0
  | s, y :: v => c s y + foldCost g c (g s y) v

variable {g : σ → β → σ} {c : σ → β → ℕ} {s : σ} {l : List β}

@[simp] theorem foldCost_nil : foldCost g c s [] = 0 := rfl
@[simp] theorem foldCost_cons {y : β} : foldCost g c s (y :: l) = c s y + foldCost g c (g s y) l := rfl
@[simp] theorem foldCost_const {c : β → ℕ} : foldCost g (fun _ y => c y) s l = (l.map c).sum := by
  induction l generalizing s <;> simp [*]

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Memory.Array.Basic
public import QL.Comb.List.Sorted
import Mathlib.Data.Nat.Size
import QL.Num.Nat.Size

/-! # Cells of an array that hold a list; passes over an array -/

public section

namespace QL

open Alg

variable {S D : Interface} {σ α : Type}

/-! ## Cells that hold a list -/

namespace Arr

variable (m : Arr α) (base : ℕ) (l : List α)

/-- The members of `l` stand in the cells `base, base + 1, …` -/
@[expose] def Has : Prop := ∀ i (h : i < l.length), m (base + i) = some l[i]

/-- The array after `l` has been written from the cell `base` on. -/
@[expose] def put : Arr α := fun j => if base ≤ j ∧ j < base + l.length then l[j - base]? else m j

variable {m base l}

theorem has_put : (m.put base l).Has base l := fun i h => by simp [put, h]

theorem put_outside {j : ℕ} (h : j < base ∨ base + l.length ≤ j) : m.put base l j = m j := ite_eq_right (by omega)

theorem Has.put {base' l'} (h : m.Has base l) (apart : base + l.length ≤ base' ∨ base' + l'.length ≤ base) :
    (m.put base' l').Has base l := fun i hi => (put_outside (by omega)).trans (h i hi)

theorem Has.put_eq (h : m.Has base l) : m.put base l = m := funext fun j => by
  unfold Arr.put
  split
  · rw [List.getElem?_eq_getElem (by omega), ← h, Nat.add_sub_cancel' (by omega)]
  · rfl

@[simp] theorem put_nil : m.put base [] = m := Has.put_eq nofun

theorem put_concat (a : α) : m.put base (l ++ [a]) = Function.update (m.put base l) (base + l.length) (some a) := by
  funext j
  simp only [put, Function.update_apply, List.length_append, List.length_singleton]
  grind

/-- One member of a list that has been written is replaced. -/
theorem update_put {i : ℕ} (h : i < l.length) (a : α) :
    Function.update (m.put base l) (base + i) (some a) = m.put base (l.set i a) := by
  funext j
  simp only [put, Function.update_apply, List.length_set]
  grind

end Arr

/-! ## A pass -/

namespace Keeper.Runs

variable {n k : ℕ}

theorem each {δ : Keeper D σ} {pre} {f : ℕ → Alg (S ⊞ D) Unit} (st : ℕ → σ)
    (round : ∀ j < n, δ.Runs pre (f j) (st j) () (st (j + 1)) k) :
    δ.Runs pre (each n f) (st 0) () (st n) (n * (k + 1) + 1) := by
  obtain ⟨_, _, run, rfl⟩ := forRange (f := fun j _ => f j) (fun j _ s => s = st j)
    (fun j lt _ _ e => ⟨(), _, e ▸ round j lt, rfl⟩) (y := ()) rfl
  exact run

end Keeper.Runs

end QL

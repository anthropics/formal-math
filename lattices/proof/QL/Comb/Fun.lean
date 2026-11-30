/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import QL.Tactic.Small

/-! # Index maps: extension along an injection, places in a sum -/

public section

namespace Function

variable {ι κ α : Type*} {e : ι → κ} {u : ι → α} {y z : κ → α}

theorem extend_comp_self (e : ι → κ) (y : κ → α) : extend e (y ∘ e) y = y := by
  classical
  funext j
  rw [extend_def]
  split
  · exact congrArg y (Exists.choose_spec ‹_›)
  · rfl

theorem Injective.extend_eq_iff (he : e.Injective) :
    extend e u y = z ↔ u = z ∘ e ∧ ∀ k, (∀ i, e i ≠ k) → y k = z k := by
  constructor
  · rintro rfl
    exact ⟨(Function.extend_comp he u y).symm, fun k hk => (extend_apply' _ _ _ (not_exists.2 hk)).symm⟩
  · rintro ⟨rfl, h⟩
    funext k
    by_cases hk : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := hk
      exact he.extend_apply ..
    · rw [extend_apply' _ _ _ hk, h k (not_exists.1 hk)]

theorem Injective.extend_eq (he : e.Injective) (h : ∀ i, z (e i) = u i) (h' : ∀ k, (∀ i, e i ≠ k) → z k = y k) :
    extend e u y = z := he.extend_eq_iff.2 ⟨funext fun i => (h i).symm, fun k hk => (h' k hk).symm⟩

theorem Injective.update_extend [DecidableEq ι] [DecidableEq κ] (he : e.Injective) (u : ι → α) (y : κ → α) (i : ι)
    (a : α) : update (extend e u y) (e i) a = extend e (update u i a) y :=
  (he.extend_eq (fun j => by simp [update_apply, he.extend_apply, he.eq_iff]) fun k hk => by
    rw [update_of_ne (hk i).symm, extend_apply' _ _ _ (not_exists.2 hk)]).symm

end Function

theorem Fin.castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) : i.castAdd n ≠ .natAdd m j :=
  ne_of_val_ne (by simp; omega)

theorem Fin.image_comp_cast {α : Type*} {k l : ℕ} (b : Fin k → α) (e : l = k) (i : ℕ) :
    (b ∘ Fin.cast e) '' {j | j.1 < i} = b '' {j | j.1 < i} := by subst e; rfl

namespace QL

open Classical in
/-- The indices outside the range of `e` come first. -/
@[expose] noncomputable def othersFirst {ι κ : Type*} {e : κ → ι} (he : e.Injective) : {i // i ∉ Set.range e} ⊕ κ ≃ ι :=
  (Equiv.sumComm ..).trans (((Equiv.ofInjective e he).sumCongr (.refl _)).trans (Equiv.Set.sumCompl _))

end QL

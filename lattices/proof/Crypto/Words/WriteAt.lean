/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Util.Omega
public import CryptoDefs.Foundations

/-! # Writing a list into a function -/

namespace Crypto

@[simp] public theorem writeAt_nil {α : Type} (f : ℕ → α) (d : ℕ) : writeAt f d [] = f := by
  funext i; simp [writeAt]

public theorem writeAt_apply {α : Type} (f : ℕ → α) (d : ℕ) (ws : List α) (i : ℕ) :
    writeAt f d ws i = if h : d ≤ i ∧ i - d < ws.length then ws[i - d] else f i := by
  unfold writeAt; split <;> split <;> simp_all

/-- Writing two lists in a row is writing their concatenation. -/
public theorem writeAt_append {α : Type} (f : ℕ → α) (d : ℕ) (l₁ l₂ : List α) :
    writeAt (writeAt f d l₁) (d + l₁.length) l₂ = writeAt f d (l₁ ++ l₂) := by
  funext i; simp only [writeAt_apply, List.length_append]; grind

/-- Writing below or above a region leaves it alone. -/
public theorem writeAt_outside {α : Type} (f : ℕ → α) (d : ℕ) (ws : List α) {i : ℕ} (hi : i < d ∨ d + ws.length ≤ i) :
    writeAt f d ws i = f i := by
  rw [writeAt_apply, dite_eq_right (by grind)]

public theorem writeAt_comm {α : Type} (f : ℕ → α) {d d' : ℕ} {l : List α} (l' : List α) (h : d + l.length ≤ d') :
    writeAt (writeAt f d l) d' l' = writeAt (writeAt f d' l') d l := by
  funext i
  simp only [writeAt_apply]
  split_ifs <;> first | rfl | omega

@[simp] public theorem writeAt_single_self {α : Type} (f : ℕ → α) (d : ℕ) (w : α) : writeAt f d [w] d = w := by
  simp [writeAt]

@[simp] public theorem writeAt_single_ne {α : Type} (f : ℕ → α) {d i : ℕ} (h : i ≠ d) (w : α) :
    writeAt f d [w] i = f i := by
  rw [writeAt_apply, dite_eq_right (by rw [List.length_singleton]; omega)]

/-- Two writes to one register: the second wins. -/
@[simp] public theorem writeAt_single_single {α : Type} (f : ℕ → α) (d : ℕ) (u v : α) :
    writeAt (writeAt f d [u]) d [v] = writeAt f d [v] := by
  funext r; by_cases hr : r = d <;> simp [hr]

public theorem writeAt_single_eq_update {α : Type} (f : ℕ → α) (d : ℕ) (w : α) :
    writeAt f d [w] = Function.update f d w := by
  funext i
  by_cases h : i = d
  · subst h; simp
  · rw [writeAt_single_ne f h, Function.update_of_ne h]

/-- One-word writes as a conditional, for register bookkeeping by `simp +decide`. -/
public theorem writeAt_single_ite {α : Type} (g : ℕ → α) (d : ℕ) (v : α) (r : ℕ) :
    writeAt g d [v] r = if r = d then v else g r := by
  rw [writeAt_single_eq_update, Function.update_apply]

/-- Writing back what is there changes nothing. -/
@[simp] public theorem writeAt_single_eq_self {α : Type} (f : ℕ → α) (d : ℕ) : writeAt f d [f d] = f := by
  funext i; rw [writeAt_single_ite]; split <;> simp [*]

/-- Writing a list is writing its head, then the rest one further. -/
public theorem writeAt_cons {α : Type} (f : ℕ → α) (d : ℕ) (w : α) (ws : List α) :
    writeAt f d (w :: ws) = writeAt (writeAt f d [w]) (d + 1) ws :=
  (writeAt_append f d [w] ws).symm

/-! Reads after writes close by `grind` with the equations below registered: index facts from literals, hypotheses
(`rx ≠ ry`) or linear arithmetic (`i < B`). -/

attribute [grind =] writeAt_nil writeAt_single_self writeAt_single_ne writeAt_single_single writeAt_outside

/-- An entry after the values `g 0, …, g (n - 1)` have been written from `p` on. -/
public theorem writeAt_range {α : Type} (f g : ℕ → α) (p n i : ℕ) :
    writeAt f p ((List.range n).map g) i = if p ≤ i ∧ i < p + n then g (i - p) else f i := by
  rw [writeAt_apply]; grind

end Crypto

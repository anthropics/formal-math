/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Order.Lattice.Nat

/-! # Costs: steps and peak space -/

namespace Crypto

/-- Steps (oracle prices not included) and peak space. -/
@[ext] public structure Cost : Type where
  steps : ℕ
  space : ℕ

namespace Cost

/-- One after the other: steps add, the peak is the higher. -/
public instance : Add Cost := ⟨fun a b => ⟨a.steps + b.steps, max a.space b.space⟩⟩

public instance : Zero Cost := ⟨0, 0⟩

@[simp] public theorem add_steps (a b : Cost) : (a + b).steps = a.steps + b.steps := rfl
@[simp] public theorem add_space (a b : Cost) : (a + b).space = max a.space b.space := rfl
@[simp] public theorem zero_steps : (0 : Cost).steps = 0 := rfl
@[simp] public theorem zero_space : (0 : Cost).space = 0 := rfl

public instance : AddCommMonoid Cost where
  add_assoc a b c := by ext <;> simp [Nat.add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [Nat.add_comm, max_comm]
  nsmul := nsmulRec

public instance : PartialOrder Cost where
  le a b := a.steps ≤ b.steps ∧ a.space ≤ b.space
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
  le_antisymm _ _ h h' := Cost.ext (h.1.antisymm h'.1) (h.2.antisymm h'.2)

public theorem le_def {a b : Cost} : a ≤ b ↔ a.steps ≤ b.steps ∧ a.space ≤ b.space := .rfl

public theorem add_le_add {a b c d : Cost} (h : a ≤ c) (h' : b ≤ d) : a + b ≤ c + d :=
  ⟨Nat.add_le_add h.1 h'.1, max_le_max h.2 h'.2⟩

end Cost

end Crypto

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Nat.Notation

/-! # Boolean formulas, built by NAND from leaves of any type -/

namespace Crypto.Complexity.Formulas

/-- A Boolean formula over leaves `L`. -/
public inductive Formula (L : Type) : Type where
  | leaf (l : L)
  | nand (a b : Formula L)

namespace Formula

variable {L : Type}

/-- The number of leaves and connectives. -/
@[expose] public def size : Formula L → ℕ
  | leaf _ => 1
  | nand a b => a.size + b.size + 1

/-- A formula has a leaf. -/
public theorem one_le_size (e : Formula L) : 1 ≤ e.size := by cases e <;> simp only [size] <;> omega

/-- Its value, given those of the leaves. -/
@[expose] public def evalBy (f : L → Bool) : Formula L → Bool
  | leaf l => f l
  | nand a b => !(a.evalBy f && b.evalBy f)

/-- A formula that is true, whatever the value of its leaf. -/
public abbrev always (l : L) : Formula L := nand (leaf l) (nand (leaf l) (leaf l))

/-- NAND is complete. Let each point `s` of `D` give values `val s` to the leaves. A bit `g s` that depends only on the
values of the leaves in `ls` is the value of one formula. -/
public theorem exists_evalBy [Inhabited L] {S : Type} (val : S → L → Bool) (g : S → Bool) (ls : List L) (D : S → Prop)
    (depends : ∀ s s', D s → D s' → (∀ l ∈ ls, val s l = val s' l) → g s = g s') :
    ∃ e : Formula L, ∀ s, D s → e.evalBy (val s) = g s := by
  induction ls generalizing D with
  | nil =>
    by_cases h : ∃ s, D s ∧ g s = true
    · exact ⟨always default, by grind [evalBy]⟩
    · exact ⟨nand (always default) (always default), by grind [evalBy]⟩
  | cons l ls ih =>
    obtain ⟨yes, hy⟩ := ih (fun s => D s ∧ val s l = true) (by grind)
    obtain ⟨no, hn⟩ := ih (fun s => D s ∧ val s l = false) (by grind)
    exact ⟨nand (nand (leaf l) yes) (nand (nand (leaf l) (leaf l)) no), by grind [evalBy]⟩

end Formula

end Crypto.Complexity.Formulas

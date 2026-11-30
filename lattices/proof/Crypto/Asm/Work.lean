/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Syntax

/-! # Elementary operations, their price and their number

No step of the arithmetic on addresses takes more than 30 instructions besides its loops and copies. -/

namespace Crypto.Asm

variable {T T' : ℕ}

/-- The steps of one elementary operation on addresses at most `T`. -/
@[expose] public def opCost (T : ℕ) : ℕ := 30 * (1 + Prog.awt T)

/-- The part of `opCost` that only a copy of an address takes. -/
@[expose] public def copyCost (T : ℕ) : ℕ := 30 * Prog.awt T

public theorem opCost_eq (T : ℕ) : opCost T = copyCost T + 30 := by simp only [opCost, copyCost]; omega

/-- The elementary operations that arithmetic on addresses with operands at most `N` counts for. -/
public def addendOps (N : ℕ) : ℕ := 1 + N / 2 ^ 64

public theorem addendOps_def (N : ℕ) : addendOps N = 1 + N / 2 ^ 64 := by rfl

public theorem awt_le_copyCost (h : T' ≤ T) : Prog.awt T' ≤ copyCost T := by
  have := Prog.awt_mono h; unfold copyCost; omega

public theorem awt_le_opCost (h : T' ≤ T) : 2 + 2 * Prog.awt T' ≤ opCost T := by
  have := Prog.awt_mono h; unfold opCost; omega

public theorem opCost_pow (e : ℕ) : opCost (2 ^ e) = 30 * (e / 64 + 1) := by
  rw [opCost, Prog.awt, Prog.wt, words, bitLen, Nat.log2_two_pow, wordBits]; omega

public theorem opCost_pos (T : ℕ) : 0 < opCost T := by have := awt_le_opCost (le_refl T); omega

public theorem opCost_mono (h : T' ≤ T) : opCost T' ≤ opCost T := by
  have := awt_le_of_cheap (.inl h); unfold opCost; gcongr

public theorem addendOps_pos (N : ℕ) : 0 < addendOps N := by rw [addendOps_def]; omega

public theorem addendOps_le (N : ℕ) : addendOps N ≤ N + 1 := by rw [addendOps_def]; omega

@[gcongr] public theorem addendOps_mono {N N' : ℕ} (h : N ≤ N') : addendOps N ≤ addendOps N' := by
  simp only [addendOps_def]; gcongr

public theorem addendOps_of_lt {N : ℕ} (h : N < 2 ^ 64) : addendOps N = 1 := by rw [addendOps_def]; omega

public theorem addendOps_zero : addendOps 0 = 1 := addendOps_of_lt (by decide)

public theorem addendOps_one : addendOps 1 = 1 := addendOps_of_lt (by decide)

public theorem addendOps_max (a b : ℕ) : addendOps (max a b) = max (addendOps a) (addendOps b) :=
  Monotone.map_max fun _ _ => addendOps_mono

public theorem max_one_addendOps (N : ℕ) : max 1 (addendOps N) = addendOps N := max_eq_right (addendOps_pos N)

public theorem max_addendOps_one (N : ℕ) : max (addendOps N) 1 = addendOps N := max_eq_left (addendOps_pos N)

/-! ## Counts of operations -/

/-- The copies that a step of code, free of copies or not, counts for. -/
@[expose] public def copyRate (copyFree : Bool) : ℕ := bif copyFree then 0 else 1

/-- A number of elementary operations, and how many of them may copy an address. -/
public structure Work (α : Type) [Preorder α] : Type where
  ops : α
  copies : α
  le : copies ≤ ops

namespace Work

@[simps] public instance {α : Type} [Preorder α] [Add α] [AddLeftMono α] [AddRightMono α] : Add (Work α) :=
  ⟨fun x y => ⟨x.ops + y.ops, x.copies + y.copies, add_le_add x.le y.le⟩⟩

@[simps] public instance {α : Type} [Preorder α] [Zero α] : Zero (Work α) := ⟨0, 0, le_rfl⟩

@[simps] public instance : Max (Work ℕ∞) := ⟨fun x y => ⟨max x.ops y.ops, max x.copies y.copies, max_le_max x.le y.le⟩⟩

@[simps] public instance : SMul ℕ (Work ℕ∞) := ⟨fun n x => ⟨n * x.ops, n * x.copies, mul_le_mul_right x.le _⟩⟩

/-- No count is claimed. -/
@[simps] public instance : Top (Work ℕ∞) := ⟨⊤, ⊤, le_rfl⟩

/-- A finite count. -/
@[expose, simps, coe] public def cast (x : Work ℕ) : Work ℕ∞ := ⟨x.ops, x.copies, Nat.cast_le.2 x.le⟩

public instance : Coe (Work ℕ) (Work ℕ∞) := ⟨cast⟩

/-- `n` steps of straight-line code, free of copies or not, whose addends are at most `N`. -/
@[expose, simps] public def block (n : ℕ) (copyFree : Bool) (N : ℕ) : Work ℕ :=
  ⟨n * addendOps N, n * copyRate copyFree, Nat.mul_le_mul_left n (by cases copyFree <;> simp [copyRate, addendOps_def])⟩

/-- `n` operations that copy nothing. -/
@[expose, simps] public def copyFree (n : ℕ) : Work ℕ := ⟨n, 0, n.zero_le⟩

/-- At most `o` operations, and at most `k` copies among them. -/
@[expose] public def Within {α : Type} [Preorder α] (x : Work α) (o k : α) : Prop := x.ops ≤ o ∧ x.copies ≤ k

public theorem within_same {α : Type} [Preorder α] {x : Work α} {o : α} : x.Within o o ↔ x.ops ≤ o :=
  ⟨And.left, fun h => ⟨h, x.le.trans h⟩⟩

section
variable {α : Type} [Semiring α] [PartialOrder α]

/-- The steps when addresses are at most `T`: only the operations that may copy an address pay for its words. -/
@[expose] public def steps (x : Work α) (T : ℕ) : α := x.copies * copyCost T + x.ops * 30

variable [IsOrderedRing α]

public theorem steps_add (x y : Work α) : (x + y).steps T = x.steps T + y.steps T := by
  simp only [steps, add_ops, add_copies, add_mul, add_add_add_comm]

/-- Every operation is paid at the price of a copy. -/
public theorem steps_le (x : Work α) : x.steps T ≤ x.ops * opCost T := by
  rw [opCost_eq, Nat.cast_add, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right x.le (Nat.cast_nonneg _)) le_rfl

end

public theorem steps_nat (x : Work ℕ) : x.steps T = x.copies * copyCost T + x.ops * 30 := rfl

public theorem steps_copyFree (n : ℕ) : (copyFree n).steps T = n * 30 := by simp [steps]

variable {a b c c' : ℕ} {u : Work ℕ} {x y : Work ℕ∞}

/-! Bounds on the steps of a statement, `c` being the price of its calls. -/

public theorem le_cast (h : a ≤ u.steps T + c) : (a : ℕ∞) ≤ (u : Work ℕ∞).steps T + c := by
  simp only [steps, cast_ops, cast_copies] at *; exact_mod_cast h

public theorem add_le (h : (a : ℕ∞) ≤ x.steps T + c) (h' : (b : ℕ∞) ≤ y.steps T + c') :
    ((a + b : ℕ) : ℕ∞) ≤ (x + y).steps T + (c + c' : ℕ) := by
  rw [steps_add, Nat.cast_add, Nat.cast_add, add_add_add_comm]; exact add_le_add h h'

/-- Straight-line code, then a statement. -/
public theorem cast_add_le (h : a ≤ u.steps T) (h' : (b : ℕ∞) ≤ y.steps T + c) :
    ((a + b : ℕ) : ℕ∞) ≤ (u + y).steps T + c := by
  simpa using add_le (le_cast (c := 0) h) h'

public theorem max_le (h : (a : ℕ∞) ≤ x.steps T + c) (h' : (b : ℕ∞) ≤ y.steps T + c') :
    ((max a b : ℕ) : ℕ∞) ≤ (max x y).steps T + (max c c' : ℕ) := by
  unfold steps at *
  rcases le_total a b with e | e
  · rw [Nat.max_eq_right e]; exact h'.trans (by gcongr <;> simp)
  · rw [Nat.max_eq_left e]; exact h.trans (by gcongr <;> simp)

public theorem mul_le (h : (a : ℕ∞) ≤ x.steps T + c) (n : ℕ) : ((n * a : ℕ) : ℕ∞) ≤ (n • x).steps T + (n * c : ℕ) := by
  simp only [steps, smul_ops, smul_copies, Nat.cast_mul, mul_assoc, ← mul_add] at *; gcongr

end Work

end Crypto.Asm

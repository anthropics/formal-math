/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Machine.Interpreter
public import QL.Data.Read.Decode
import QL.Data.Sizes.Unary
public import QL.Data.Basic.Prefix
public import QL.Poly.Given.Arguments

/-! # Trees that are cut down to a given size -/

public section

namespace QL

open QL.BinaryTree

@[poly] theorem Poly.un_bitSize {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {a : ∀ i, α i} (h : Poly Γ a) :
    PolyU Γ fun i => bitSize (a i) := by poly

theorem leafCount_add_two_le {α : Type} [Enc α] (x : α) : leafCount x + 2 ≤ bitSize x + 2 :=
  Nat.add_le_add_right (leafCount_le_length_bitsOf x) 2

/-- The tree `v` if it has at most `m` nodes. -/
@[expose] def clipTo (m : ℕ) (v : BinaryTree) : BinaryTree := if v.size ≤ m then v else nil

theorem clipTo_eq {m : ℕ} {v : BinaryTree} (h : v.size ≤ m) : clipTo m v = v := ite_eq_left h

theorem size_clipTo (m : ℕ) (v : BinaryTree) : (clipTo m v).size ≤ m + 1 := by
  unfold clipTo
  split
  exacts [Nat.le_succ_of_le ‹_›, Nat.le_add_left 1 m]

/-- One step of the test whether the trees of a list are used up before a number in unary. -/
private def measure (y : BinaryTree) : BinaryTree :=
  if y.hd = nil then (nil ⫶ nil) ⫶ nil ⫶ nil
  else if y.tl = nil then (nil ⫶ nil) ⫶ nil
  else nil ⫶ (if y.hd.hd = nil then y.hd.tl else y.hd.hd.hd ⫶ y.hd.hd.tl ⫶ y.hd.tl) ⫶ y.tl.tl

private theorem loops_measure (m : ℕ) (l : List BinaryTree) :
    Loops measure m (enc l ⫶ ofUnary m) (enc (decide (2 * (l.map size).sum ≤ m + l.length))) := by
  induction m generalizing l with
  | zero =>
    cases l with
    | nil => exact .stop (by simp [measure])
    | cons a l =>
      have length_le : l.length ≤ (l.map size).sum := by
        simpa using List.length_le_sum_of_one_le (l.map size) (by simp [Nat.succ_le_iff, size_pos])
      have pos := a.size_pos
      exact .stop (by rw [decide_eq_false (by simp; omega)]; simp [measure, ofUnary_zero])
  | succ m ih =>
    rcases l with _ | ⟨_ | ⟨a, b⟩, l⟩
    · exact .stop (by simp [measure])
    · exact .go (x' := enc l ⫶ ofUnary m) (by simp [measure, ofUnary_succ, enc_val])
        (by convert ih l using 3; simp; omega)
    · exact .go (x' := enc (a :: b :: l) ⫶ ofUnary m) (by simp [measure, ofUnary_succ, enc_val])
        (by convert ih (a :: b :: l) using 3; simp; omega)

private theorem computes_measure : Computes .flat measure :=
  have trees := (Computes.inp (Γ := .flat)).hd
  have left := (Computes.inp (Γ := .flat)).tl
  have rest := trees.hd.ifNil trees.tl (trees.hd.hd.cons (trees.hd.tl.cons trees.tl))
  trees.ifNil (.const _) (left.ifNil (.const _) ((Computes.const nil).cons (rest.cons left.tl)))

/-- A tree of any size is tested against a bound in unary. -/
theorem Computes.clipTo {Γ : Ctx} {m : Γ.ι → ℕ} {v : Γ.ι → BinaryTree} (hm : PolyU Γ m) (hv : Computes Γ v) :
    Poly Γ fun i => clipTo (m i) (v i) := by
  have twice := hm.un_add hm
  have key : Computes Γ fun i => enc (decide ((v i).size ≤ m i)) := by
    refine loop computes_measure twice.bd ((hv.cons (const nil)).cons twice.1) fun i => ?_
    have same : (2 * ([v i].map size).sum ≤ m i + m i + [v i].length) = ((v i).size ≤ m i) := by simp; omega
    simpa only [same] using! loops_measure (m i + m i) [v i]
  refine ⟨(key.ifNil (const nil) hv).congr fun i => ?_, (hm.bd.add (.const 1)).of_le fun i => ?_⟩ <;>
    by_cases h : (v i).size ≤ m i <;> simp [QL.clipTo, h, enc_val]
  omega

end QL

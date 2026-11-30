/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Heap.Basic
public import QL.Tree.Prefix
import QL.Comb.List.Basic

/-! # A tree on a heap is written out -/

public section

namespace QL.Packed

open QL.BinaryTree Heap

variable {h : Heap} {p n N : ℕ} {z : Packed} {v : BinaryTree}

/-- The next bit of the code of the trees at the pointers `w.1` is appended to `w.2`. -/
@[expose] def spellBit (h : Heap) (w : List ℕ × List Bool) : List ℕ × List Bool :=
  if w.1 = [] then w else if w.1.getD 0 0 = 0 then (w.1.drop 1, w.2 ++ [false])
  else ((cell h (w.1.getD 0 0)).1 :: (cell h (w.1.getD 0 0)).2 :: w.1.drop 1, w.2 ++ [true])

/-- The tree at the pointer is written out, if its code has at most `n` bits. -/
@[expose] def unpack (n : ℕ) (z : Packed) : BinaryTree := BinaryTree.parse ((spellBit z.1)^[n] ([z.2], [])).2

private theorem iterate_spellBit (ordered : Ordered h) (hp : p ≤ h.length) (value : tree h p = v) (st u) :
    (spellBit h)^[v.prefixCode.length] (p :: st, u) = (st, u ++ v.prefixCode) := by
  induction v generalizing p st u with
  | nil => simp [BinaryTree.prefixCode, spellBit, (tree_eq_nil hp).1 value]
  | cons a b iha ihb =>
    have ne : p ≠ 0 := fun zero => by simp [(tree_eq_nil hp).2 zero] at value
    obtain ⟨left, right, hd, tl⟩ := cell_spec ordered hp
    rw [value] at hd tl
    simp [BinaryTree.prefixCode, spellBit, ne, add_comm a.prefixCode.length, Function.iterate_add_apply, iha left hd,
      ihb right tl]

theorem Fits.spelt (fits : z.Fits N) (short : z.val.prefixCode.length ≤ n) :
    (spellBit z.1)^[n] ([z.2], []) = ([], z.val.prefixCode) := by
  rw [← Nat.sub_add_cancel short, Function.iterate_add_apply, val, iterate_spellBit fits.1 fits.2.1 rfl]
  exact Function.iterate_fixed (by simp [spellBit]) _

theorem Fits.unpack_eq (fits : z.Fits N) (short : z.val.prefixCode.length ≤ n) : unpack n z = z.val := by
  rw [unpack, fits.spelt short, parse_prefixCode]

theorem Fits.spelling (fits : z.Fits N) (j : ℕ) {w} (e : w = (spellBit z.1)^[j] ([z.2], [])) :
    (w.1.length ≤ j + 1 ∧ ∀ p ∈ w.1, p ≤ z.1.length) ∧ w.2.length ≤ j := by
  induction j generalizing w with
  | zero => simpa [e] using fits.2.1
  | succ j ih =>
    obtain ⟨⟨height, valid⟩, written⟩ := ih rfl
    rw [e, Function.iterate_succ_apply']
    generalize (spellBit z.1)^[j] ([z.2], []) = w at *
    have rest : ∀ p ∈ w.1.drop 1, p ≤ z.1.length := fun p hp => valid p (List.mem_of_mem_drop hp)
    have children := cell_spec fits.1 (List.getD_of_forall valid (Nat.zero_le _) 0)
    unfold spellBit
    split_ifs
    · exact ⟨⟨by omega, valid⟩, by omega⟩
    · exact ⟨⟨by simp; omega, rest⟩, by simpa⟩
    · exact ⟨⟨by have := List.length_pos_iff.2 ‹_›; simp; omega,
        List.forall_mem_cons.2 ⟨children.1, List.forall_mem_cons.2 ⟨children.2.1, rest⟩⟩⟩, by simpa⟩

end QL.Packed

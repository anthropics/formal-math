/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Basic
import PaperDefs.Common.Encodings

/-! # Trees as words

A tree is written as a bit string (`prefixCode`) and read back from any longer string (`parse`). -/

public section

namespace QL.BinaryTree

theorem length_prefixCode (a : BinaryTree) : a.prefixCode.length + 1 = 2 * a.size := by
  induction a <;> simp [prefixCode]
  omega

theorem count_prefixCode (a : BinaryTree) : a.prefixCode.countP (!·) = a.size := by induction a <;> simp [prefixCode, *]

/-- A string begins with the code of at most one tree. -/
theorem eq_of_prefixCode_prefix {v w : BinaryTree} {l : List Bool} (h : v.prefixCode <+: l) (h' : w.prefixCode <+: l) :
    v = w :=
  have ⟨_, e⟩ := h; have ⟨_, e'⟩ := h'; (eq_of_prefixCode_append (e.trans e'.symm)).1

/-- Two trees are equal if their codes agree as far as both go. -/
theorem all_zip_prefixCode {a b : BinaryTree} :
    (a.prefixCode.zip b.prefixCode).all (fun p => !xor p.1 p.2) ↔ a = b := by
  have comparable (l l' : List Bool) (h : (l.zip l').all fun p => !xor p.1 p.2) : l <+: l' ∨ l' <+: l := by
    induction l generalizing l' <;> cases l' <;> simp_all
  refine ⟨fun h => (comparable _ _ h).elim (eq_of_prefixCode_prefix · List.prefix_rfl)
    (eq_of_prefixCode_prefix List.prefix_rfl), ?_⟩
  rintro rfl
  simp [List.zip_eq_zipWith]

/-- The strings of all pairs with a given first member tell this member. -/
theorem eq_of_range_prefixCode {X X' : Type} {v v' : BinaryTree} {f : X → BinaryTree} {f' : X' → BinaryTree} (x : X)
    (h : (Set.range fun x => (v ⫶ f x).prefixCode) = .range fun x => (v' ⫶ f' x).prefixCode) : v = v' :=
  have ⟨_, same⟩ := h.subset ⟨x, rfl⟩
  (cons.inj (injective_prefixCode same)).1.symm

/-- One step of the walk through a tree: the stack of subtrees and the reversed word. -/
@[expose] def prefixCodeStep (x : List BinaryTree × List Bool) : List BinaryTree × List Bool :=
  if x.1 = [] then x else if x.1.headD nil = nil then (x.1.tail, false :: x.2)
  else ((x.1.headD nil).hd :: (x.1.headD nil).tl :: x.1.tail, true :: x.2)

theorem prefixCodeStep_iterate (a : BinaryTree) (r w) :
    prefixCodeStep^[a.prefixCode.length] (a :: r, w) = (r, a.prefixCode.reverse ++ w) := by
  induction a generalizing r w with
  | nil => rfl
  | cons a b ih ih' => simp [prefixCode, prefixCodeStep, add_comm a.prefixCode.length, Function.iterate_add_apply, *]

/-- One symbol of the prefix code, read from the right, on a stack of trees. -/
@[expose] def push (b : Bool) (st : BinaryTree) : BinaryTree := bif b then (st.hd ⫶ st.tl.hd) ⫶ st.tl.tl else nil ⫶ st

/-- The tree whose code begins the string. -/
@[expose] def parse (l : List Bool) : BinaryTree := (l.foldr push nil).hd

theorem foldr_push_prefixCode (v st : BinaryTree) : v.prefixCode.foldr push st = v ⫶ st := by
  induction v generalizing st <;> simp [prefixCode, push, *]

theorem parse_prefixCode_append (v : BinaryTree) (l : List Bool) : parse (v.prefixCode ++ l) = v := by
  rw [parse, List.foldr_append, foldr_push_prefixCode, hd_cons]

@[simp] theorem parse_prefixCode (v : BinaryTree) : parse v.prefixCode = v := by
  simpa using parse_prefixCode_append v []

theorem parse_eq_of_prefix {v : BinaryTree} {l : List Bool} (h : v.prefixCode <+: l) : parse l = v := by
  obtain ⟨r, rfl⟩ := h
  exact parse_prefixCode_append v r

theorem size_push (b : Bool) (st : BinaryTree) : (push b st).size ≤ st.size + 2 := by
  rcases st with _ | ⟨_, _ | _⟩ <;> cases b <;> simp [push] <;> omega

/-- The first `n` bits of the code followed by zeros. -/
@[expose] def pad (n : ℕ) (v : BinaryTree) : List Bool := (List.range n).map (v.prefixCode.getD · false)

theorem parse_pad {n : ℕ} {v : BinaryTree} (h : 2 * v.size ≤ n + 1) : parse (pad n v) = v := by
  have := v.length_prefixCode
  have e : pad n v = v.prefixCode ++ .replicate (n - v.prefixCode.length) false :=
    List.ext_getElem (by simp [pad]; omega) fun i _ _ => by grind [pad]
  rw [e, parse_prefixCode_append]

end QL.BinaryTree

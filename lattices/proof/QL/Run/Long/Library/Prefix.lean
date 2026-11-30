/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Long.Rules.Shared
import QL.Run.Long.Library.Lists.Tables
public import QL.Run.Long.Rules.Basic
import QL.Run.Long.Library.Rulers
import QL.Run.Long.Rules.Trees
public import QL.Data.Read.Decode
import QL.Data.Basic.Prefix
import QL.Text.Alg.Loops.Tab

/-! # Long strings of bits: the tree at the beginning -/

public section

namespace QL

open QL.BinaryTree Tape

/-- The codes of the first `d` trees on a stack. -/
private def tops : ℕ → BinaryTree → List Bool
  | 0, _ => []
  | d + 1, st => st.hd.prefixCode ++ tops d st.tl

private theorem tops_nil (d : ℕ) : tops d nil = .replicate d false := by
  induction d <;> simp [tops, prefixCode, List.replicate_succ, *]

/-- Enough zeros close all trees that the string leaves open. -/
private theorem tops_prefix (l : List Bool) (d : ℕ) :
    tops d (l.foldr push nil) <+: l ++ .replicate (d + l.length) false := by
  induction l generalizing d with
  | nil => simp [tops_nil]
  | cons b l ih =>
    rcases d with _ | d
    · exact List.nil_prefix
    · cases b
      · have more : List.replicate (d + l.length) false <+: .replicate (d + 1 + (l.length + 1)) false := by
          simp [List.prefix_replicate_iff]
          omega
        simpa [tops, push, prefixCode] using (ih d).trans ((List.prefix_append_right_inj l).2 more)
      · simpa [tops, push, prefixCode, add_assoc, add_comm 2, add_comm 1] using ih (d + 2)

theorem BinaryTree.prefixCode_parse_prefix (l : List Bool) :
    (parse l).prefixCode <+: l ++ .replicate (1 + l.length) false := by
  simpa [tops, parse] using tops_prefix l 1

theorem BinaryTree.size_parse_le (l : List Bool) : (parse l).size ≤ 2 * l.length + 1 := by
  refine (size_hd _).trans ?_
  induction l with
  | nil => rfl
  | cons b l ih => exact (size_push b _).trans (by simp only [List.length_cons]; omega)

namespace Lng

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T : Γ.ι → ℕ} {α : Γ.ι → Type} [∀ i, Enc (α i)]
  {a : ∀ i, α i} {w : Γ.ι → List Bool} {v : Γ.ι → BinaryTree}

/-- The tree whose word begins the string; a stack counts the trees that are open. -/
private theorem val_of_prefix (h : Lng Γ V T M w) (e : ∀ i, (v i).prefixCode <+: w i) : Lng Γ V T M v := by
  choose r e using e
  have long i : (v i).size + (r i).length ≤ leafCount (w i) := by
    have := (v i).length_prefixCode
    have := length_lt_leafCount (w i)
    have := congrArg List.length (e i)
    rw [List.length_append] at this
    omega
  have fits {n : Γ.ι → ℕ} (le : ∀ i, n i ≤ leafCount (w i)) : Fit Γ (fun i => (enc (w i)).size) n := .of_le .refl le
  refine h.toVal.rewrite (c := 1) (fun i => le_self_add.trans ((long i).trans (one_mul _).ge)) ?_
  refine .seq (.mark 3) (.seq (.unpackBits 2 3 w (fun _ => by simp [Tape.tab]) .refl) ?_)
  refine .seq (.turn 3 4 (fun i => (w i).reverse) (r := fun _ => []) (fun _ => by simp [Tape.tab, laid])
    (fits fun _ => List.length_reverse.trans_le (length_lt_leafCount _).le)) ?_
  refine .seq (.tree 4 0 v (fun i => (r i).map .some ++ [.none]) (fun i => by simp [Tape.tab, laid, ← e])
    (fits fun i => le_self_add.trans (long i))) ?_
  exact .ends (.drop 4 r (r := fun _ => []) (fun _ => by simp) (fits fun i => le_add_self.trans (long i)))
    fun _ => by stacks [enc_val]

/-- The object whose code begins the string. -/
theorem of_prefix (h : Lng Γ V T M w) (e : ∀ i, QL.bitsOf (a i) <+: w i) : Lng Γ V T M a :=
  (h.val_of_prefix (v := fun i => enc (a i)) e).of_enc fun _ => rfl

end Lng

end QL

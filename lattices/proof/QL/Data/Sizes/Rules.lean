/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Tactic.Size.Search
public import QL.Data.Ring.ZMod
public import QL.Data.Algebra.Group
public import QL.Data.Matrix.Basic

/-! # The rules of the tactic `size` -/

public section

namespace QL

namespace Size

section Arithmetic

attribute [size] Nat.add_le_add Nat.mul_le_mul
attribute [size] Fin.is_le' Nat.sub_le Nat.div_le_self Nat.mod_le Nat.min_le_left Nat.min_le_right
  Nat.log2_le_self Nat.sqrt_le_self

end Arithmetic

@[size] theorem natAbs_abs {z a : ℤ} (h : |z| ≤ a) : z.natAbs ≤ a.natAbs := by
  rw [Int.abs_eq_natAbs] at h; omega

section Parts
variable {α : Type} {l u v : List α}

@[size] theorem parts_append (h : l = u ++ v) : u <+: l ∧ v <:+ l := h ▸ ⟨List.prefix_append .., List.suffix_append ..⟩

end Parts

end Size

/-! ## Numbers -/

attribute [size high] leafCount_nat_le_of_lt leafCount_nat_le_of_le leafCount_int_le_of_le leafCount_rat_le_of_le
  leafCount_two_pow_le
attribute [size] leafCount_nat_mono leafCount_int_le leafCount_zmod_le
  leafCount_intCast leafCount_fin_le Int.natAbs_natCast Int.natAbs_neg Int.natAbs_mul
  Int.natAbs_add_le Int.natAbs_sub_le Int.natAbs_pow Rat.den_intCast Rat.den_natCast
attribute [size 500] leafCount_nat_le
attribute [size low] Nat.size_le_self leafCount_rat

/-! ## Trees, tuples, lists and sets -/

attribute [size] BinaryTree.size_nil BinaryTree.size_cons BinaryTree.size_ofUnary BinaryTree.size_hd BinaryTree.size_tl
  leafCount_unit leafCount_bool_le leafCount_un leafCount_prod leafCount_sigma
  leafCount_option_le leafCount_le_mul leafCount_le_card_mul leafCount_multiset_le leafCount_perm_le
  leafCount_flatten_le
attribute [size high] leafCount_un_mk leafCount_pair
attribute [size 2000] leafCount_le_of_mem leafCount_le_of_sublist leafCount_le_of_mem_finset leafCount_le_of_subset
 leafCount_le_of_suffix
attribute [size low] leafCount_subtype List.IsPrefix.length_le List.IsSuffix.length_le length_lt_leafCount
  card_lt_leafCount_finset leafCount_apply_le leafCount_entry_le Finset.card_le_card List.Sublist.length_le
attribute [size] List.length_map List.length_append List.length_cons List.length_nil List.length_replicate
  List.length_range List.length_ofFn List.length_reverse List.length_take List.length_drop List.length_filter_le
  List.length_finRange List.length_zip List.length_tail List.length_set Finset.card_image_le Finset.card_filter_le
  Finset.card_union_le Finset.card_map Finset.card_range Finset.card_insert_le

/-! ## Index types, functions and matrices -/

attribute [size] Enumeration.card_fin leafCount_finRange_le leafCount_fun_le leafCount_matrix_le_of_rows
attribute [size 500] leafCount_le_enum
attribute [size low] Enumeration.finset_card_le
attribute [size high] leafCount_enum_fin_le
  Enumeration.card_prod
attribute [size 2000] Small.ht Small.ratHt Small.tame

macro_rules | `(tactic| poly_small) => `(tactic| size)

end QL

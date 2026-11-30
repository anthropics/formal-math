/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import QL.Tactic.Small

/-! # The product of a sequence whose factors are applied one after the other -/

public section

namespace QL

variable {X Y M N : Type*}

/-- The product `U_k ⋯ U_1` of a sequence `U_1, …, U_k`, listed in the order in which the factors are applied. -/
abbrev wordProd [Monoid M] (U : X → M) (l : List X) : M := (l.map U).reverse.prod

variable [Monoid M] [Monoid N] (U : X → M)

theorem wordProd_cons (x : X) (l : List X) : wordProd U (x :: l) = wordProd U l * U x := by simp [wordProd]

theorem wordProd_append (l l' : List X) : wordProd U (l ++ l') = wordProd U l' * wordProd U l := by simp [wordProd]

theorem wordProd_eq_foldl (l : List X) : wordProd U l = l.foldl (fun A x => U x * A) 1 := by
  rw [wordProd, List.prod_eq_foldr, List.foldr_reverse, List.foldl_map]

theorem wordProd_flatMap (f : Y → List X) (l : List Y) :
    wordProd U (l.flatMap f) = wordProd (fun y => wordProd U (f y)) l := by
  induction l <;> simp_all [wordProd]

/-- A map that respects products is applied factor by factor. -/
theorem map_wordProd {F : M → N} (one : F 1 = 1) (mul : ∀ A B, F (A * B) = F A * F B) (l : List X) :
    F (wordProd U l) = wordProd (fun x => F (U x)) l := by
  induction l <;> simp_all [wordProd]

/-- A map that reverses products, such as the inverse or the adjoint, reverses the sequence. -/
theorem map_wordProd_reverse {F : M → N} (one : F 1 = 1) (mul : ∀ A B, F (A * B) = F B * F A) (l : List X) :
    F (wordProd U l) = wordProd (fun x => F (U x)) l.reverse := by
  induction l <;> simp_all [wordProd]

end QL

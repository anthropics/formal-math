/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import QL.Tactic.Small
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Data.SetLike.Fintype
import Mathlib.Tactic.LinearCombination
import QL.Num.Field.PowProducts

/-! # The number of subspaces of a given dimension over a finite field -/

public section

namespace Submodule

open Finset Module

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]

/-- An independent family is a basis of the subspace that it spans. -/
theorem card_subspaces_mul (k : ℕ) :
    Nat.card {S : Submodule F V // finrank F S = k} * ∏ i : Fin k, (Nat.card F ^ k - Nat.card F ^ i.1) =
      Nat.card {v : Fin k → V // LinearIndependent F v} := by
  have := Fintype.ofFinite F
  have := Fintype.ofFinite {S : Submodule F V // finrank F S = k}
  let bases (S : {S : Submodule F V // finrank F S = k}) := {v : Fin k → S.1 // LinearIndependent F v}
  have card_bases (S) : Nat.card (bases S) = ∏ i : Fin k, (Nat.card F ^ k - Nat.card F ^ i.1) := by
    rw [card_linearIndependent S.2.ge, S.2, Nat.card_eq_fintype_card]
  let forget (x : Σ S, bases S) : {v : Fin k → V // LinearIndependent F v} :=
    ⟨fun i => x.2.1 i, x.2.2.map' x.1.1.subtype x.1.1.ker_subtype⟩
  have span_forget (x) : span F (Set.range (forget x).1) = x.1.1 := by
    refine eq_of_le_of_finrank_eq (span_le.2 (Set.range_subset_iff.2 fun i => (x.2.1 i).2)) ?_
    rw [finrank_span_eq_card (forget x).2, Fintype.card_fin, x.1.2]
  have bij : forget.Bijective := by
    refine ⟨fun ⟨S, v⟩ ⟨S', v'⟩ e => ?_, fun v => ?_⟩
    · obtain rfl : S = S' := Subtype.ext (by rw [← span_forget ⟨S, v⟩, e, span_forget])
      exact congrArg _ (Subtype.ext (funext fun i => Subtype.ext (congrFun (congrArg Subtype.val e) i)))
    · have dim : finrank F (span F (Set.range v.1)) = k := (finrank_span_eq_card v.2).trans (by simp)
      exact ⟨⟨⟨_, dim⟩, _, linearIndependent_span v.2⟩, rfl⟩
  simp [← Nat.card_eq_of_bijective forget bij, Nat.card_sigma, card_bases]

theorem card_subspaces_mul_prod (k : ℕ) :
    (Nat.card {S : Submodule F V // finrank F S = k} : ℤ) * ∏ i ∈ range k, ((Nat.card F : ℤ) ^ k - Nat.card F ^ i) =
      ∏ i ∈ range k, ((Nat.card F : ℤ) ^ finrank F V - Nat.card F ^ i) := by
  have := Fintype.ofFinite F
  rcases le_or_gt k (finrank F V) with h | h
  · rw [← Nat.cast_prod_pow_sub Nat.card_pos le_rfl, ← Nat.cast_prod_pow_sub Nat.card_pos h, ← Nat.cast_mul,
      card_subspaces_mul, card_linearIndependent h, Nat.card_eq_fintype_card]
  · have : IsEmpty {S : Submodule F V // finrank F S = k} := ⟨fun S => h.not_ge (S.2.ge.trans S.1.finrank_le)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul, prod_eq_zero (mem_range.2 h) (sub_self _)]

private theorem prod_pow_sub_ne_zero (k : ℕ) : ∏ i ∈ range k, ((Nat.card F : ℤ) ^ k - Nat.card F ^ i) ≠ 0 :=
  prod_ne_zero_iff.2 fun _ hi => (sub_pos.2 (pow_lt_pow_right₀ (mod_cast Finite.one_lt_card) (mem_range.1 hi))).ne'

/-- The Gaussian binomial coefficients for `(n, k)` and for `(n + 1, k + 1)`. -/
theorem card_subspaces_mul_sub {W : Type*} [AddCommGroup W] [Module F W] [Finite W]
    (hW : finrank F V + 1 = finrank F W) (k : ℕ) :
    (Nat.card {S : Submodule F V // finrank F S = k} : ℤ) * (Nat.card F ^ finrank F W - 1) =
      (Nat.card F ^ (k + 1) - 1) * Nat.card {S : Submodule F W // finrank F S = k + 1} := by
  have high := card_subspaces_mul_prod (F := F) (V := W) (k + 1)
  rw [← hW, prod_pow_succ_sub, prod_pow_succ_sub, ← card_subspaces_mul_prod] at high
  have card_pos : (0 : ℤ) < Nat.card F := mod_cast Nat.card_pos
  refine mul_left_cancel₀ (mul_ne_zero (pow_pos card_pos k).ne' (prod_pow_sub_ne_zero (F := F) k)) ?_
  rw [← hW]
  linear_combination -high

end Submodule

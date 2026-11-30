/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.GroupTheory.IndexNSmul
public import QL.Tactic.Small

/-! # The index of an ideal -/

public section

namespace QL

open Module Submodule

variable {A : Type} [CommRing A] {𝔞 𝔟 : Ideal A}

theorem absNorm_map_equiv {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Infinite R] [Infinite S] (e : R ≃+* S) (I : Ideal R) : Ideal.absNorm (I.map e) = Ideal.absNorm I :=
  (Nat.card_congr (Ideal.quotientEquiv I _ e rfl).toEquiv).symm

/-- The index of a smaller ideal is at least twice as large. -/
theorem two_mul_cardQuot_le (lt : 𝔞 < 𝔟) (finite : cardQuot 𝔞 ≠ 0) : 2 * cardQuot 𝔟 ≤ cardQuot 𝔞 := by
  have tower : 𝔞.toAddSubgroup.relIndex 𝔟.toAddSubgroup * cardQuot 𝔟 = cardQuot 𝔞 :=
    AddSubgroup.relIndex_mul_index lt.le
  have ne_one : 𝔞.toAddSubgroup.relIndex 𝔟.toAddSubgroup ≠ 1 := fun e => lt.not_ge (AddSubgroup.relIndex_eq_one.1 e)
  have ne_zero := left_ne_zero_of_mul (tower ▸ finite)
  exact tower ▸ Nat.mul_le_mul_right _ (by omega)

theorem cardQuot_span_natCast [Module.Finite ℤ A] [Module.Free ℤ A] (m : ℕ) :
    cardQuot (Ideal.span {(m : A)}) = m ^ finrank ℤ A := by
  rw [← AddSubgroup.index_range_nsmul, cardQuot]
  congr
  ext x
  simp [Ideal.mem_span_singleton', mul_comm]

end QL

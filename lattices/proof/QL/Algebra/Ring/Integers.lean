/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.GroupTheory.FiniteAbelian.Basic
public import QL.Tactic.Small

/-! # Ideals that contain an integer -/

public section

namespace QL

open Submodule

variable {A : Type*} [CommRing A] {𝔞 : Ideal A} {m : ℕ}

theorem charP_quotient [Nontrivial (A ⧸ 𝔞)] (hm : m.Prime) (mem : (m : A) ∈ 𝔞) : CharP (A ⧸ 𝔞) m :=
  (CharP.charP_iff_prime_eq_zero hm).2 (by rwa [← map_natCast (Ideal.Quotient.mk 𝔞), Ideal.Quotient.eq_zero_iff_mem])

theorem natCast_prod_mem {α : Type} {l : List α} {g : α → ℕ} {I : α → Ideal A} (h : ∀ a ∈ l, (g a : A) ∈ I a) :
    (((l.map g).prod : ℕ) : A) ∈ (l.map I).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simpa using Ideal.mul_mem_mul (h a (.head _)) (ih fun b hb => h b (.tail _ hb))

theorem span_natCast_eq_prod {q : ℕ} (hq : q ≠ 0) :
    Ideal.span {(q : A)} = ∏ p ∈ q.primeFactors, Ideal.span {(p : A)} ^ q.factorization p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hq]
  simp [Finsupp.prod, Nat.cast_prod, Ideal.span_singleton_pow, Ideal.prod_span_singleton]

variable [Module.Finite ℤ A]

/-- An ideal that contains a positive integer has finite index. -/
theorem finite_quotient_of_natCast_mem (pos : 0 < m) (mem : (m : A) ∈ 𝔞) : Finite (A ⧸ 𝔞) := by
  refine Module.finite_of_fg_torsion _ fun x => ⟨⟨m, mem_nonZeroDivisors_of_ne_zero (mod_cast pos.ne')⟩, ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Submonoid.mk_smul, ← map_zsmul, Ideal.Quotient.eq_zero_iff_mem, zsmul_eq_mul, Int.cast_natCast]
  exact 𝔞.mul_mem_right _ mem

theorem cardQuot_ne_zero (pos : 0 < m) (mem : (m : A) ∈ 𝔞) : cardQuot 𝔞 ≠ 0 :=
  have := finite_quotient_of_natCast_mem pos mem
  (cardQuot_apply _).trans_ne Nat.card_pos.ne'

theorem isMaximal_of_natCast_mem [𝔞.IsPrime] (pos : 0 < m) (mem : (m : A) ∈ 𝔞) : 𝔞.IsMaximal :=
  have := finite_quotient_of_natCast_mem pos mem
  Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

end QL

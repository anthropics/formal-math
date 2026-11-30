/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import QL.Tactic.Small

/-! # A criterion for totally real fields and CM fields -/

public section

namespace QL.NumberFields

open NumberField

/-- If one automorphism induces complex conjugation at every embedding, `K` is totally real or a CM field. -/
theorem totallyReal_or_cm_of_conj {K : Type} [Field K] [NumberField K] (c : K ≃ₐ[ℚ] K)
    (hc : ∀ (σ : K →+* ℂ) x, σ (c x) = starRingEnd ℂ (σ x)) : IsTotallyReal K ∨ IsCMField K := by
  have isReal_iff (σ : K →+* ℂ) : ComplexEmbedding.IsReal σ ↔ c = 1 :=
    ⟨fun real => AlgEquiv.ext fun x => σ.injective ((hc σ x).trans (RingHom.congr_fun real x)),
      fun trivial => RingHom.ext fun x => (hc σ x).symm.trans (by rw [trivial]; rfl)⟩
  by_cases trivial : c = 1
  · exact .inl ⟨fun v => InfinitePlace.isReal_iff.2 ((isReal_iff _).2 trivial)⟩
  let F := IntermediateField.fixedField (Subgroup.zpowers c)
  have : IsTotallyComplex K := ⟨fun v => InfinitePlace.isComplex_iff.2 (mt (isReal_iff _).1 trivial)⟩
  have : IsTotallyReal F := ⟨fun v => by
    obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := K) v
    beta_reduce
    rw [← w.mk_embedding, InfinitePlace.comap_mk, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
    ext x
    have fixed : c x = x := x.2 ⟨c, Subgroup.mem_zpowers c⟩
    simpa [fixed] using (hc w.embedding x).symm⟩
  have involution : c ^ 2 = 1 :=
    AlgEquiv.ext fun x => (Classical.arbitrary (K →+* ℂ)).injective (by simp [sq, hc])
  have : Algebra.IsQuadraticExtension F K := ⟨by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, orderOf_eq_prime involution trivial]⟩
  exact .inr (IsCMField.ofCMExtension F K)

end QL.NumberFields

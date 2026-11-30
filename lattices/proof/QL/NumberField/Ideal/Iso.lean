/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Ideals
import QL.NumberField.Dedekind.Primes

/-! # Isomorphic number fields: images of ideals and of integral bases -/

public section

namespace QL.NumberFields

open NumberField Module FractionalIdeal
open scoped nonZeroDivisors

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {I : FractionalIdealOf K} {n : ℕ}

private theorem frac_eq (τ : K ≃ₐ[ℚ] K') (x : K) :
    IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K') (RingOfIntegers.mapRingEquiv τ.toRingEquiv) x = τ x := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  simp only [map_div₀, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

theorem mem_mapIdeal {τ : K ≃ₐ[ℚ] K'} {x : K'} : x ∈ mapIdeal τ I ↔ τ.symm x ∈ I := by
  refine ⟨fun ⟨y, hy, e⟩ => ?_, fun h => ⟨_, h, (frac_eq τ _).trans (τ.apply_symm_apply x)⟩⟩
  obtain rfl : τ y = x := (frac_eq τ y).symm.trans e
  simpa using hy

theorem absNorm_mapIdeal (τ : K ≃ₐ[ℚ] K') (I : FractionalIdealOf K) :
    absNorm (mapIdeal τ I) = absNorm I := by
  obtain ⟨a, J, -, rfl⟩ := I.exists_eq_spanSingleton_mul
  set f := RingOfIntegers.mapRingEquiv τ.toRingEquiv
  have hJ : mapIdeal τ (J : FractionalIdealOf K) = (J.map f : Ideal (𝓞 K')) := by
    ext x
    simp only [mem_mapIdeal, mem_coeIdeal, Ideal.mem_map_of_equiv, AlgEquiv.eq_symm_apply]
    exact ⟨fun ⟨y, hy, e⟩ => ⟨_, ⟨y, hy, rfl⟩, e⟩, fun ⟨_, ⟨y, hy, rfl⟩, e⟩ => ⟨y, hy, e⟩⟩
  rw [mapIdeal] at hJ
  rw [mapIdeal, map_mul, hJ, ringEquivOfRingEquiv_spanSingleton, frac_eq]
  simp only [map_mul, absNorm_span_singleton, coeIdeal_absNorm, absNorm_map_equiv, Algebra.norm_eq_of_algEquiv]

theorem mapIdeal_ne_zero (τ : K ≃ₐ[ℚ] K') (hI : I ≠ 0) : mapIdeal τ I ≠ 0 :=
  (map_ne_zero_iff _ (RingEquiv.injective _)).2 hI

variable (φ : K ≃ₐ[ℚ] K') (o : Basis (Fin n) ℤ (𝓞 K))

/-- The basis in an isomorphic field. -/
@[expose] noncomputable def mapBasis : Basis (Fin n) ℤ (𝓞 K') :=
  o.map (RingOfIntegers.mapRingEquiv φ.toRingEquiv).toAddEquiv.toIntLinearEquiv

theorem coe_mapBasis (i) : (mapBasis φ o i : K') = φ (o i) := rfl

theorem element_mapBasis (x : Fin n → ℚ) : element (mapBasis φ o) x = φ (element o x) := by
  simp only [element, map_sum, map_rat_smul, coe_mapBasis]

include o in
/-- A number field of degree `n` is isomorphic to a subfield of `ℂ`. -/
theorem exists_subfield : ∃ (K' : Subfield ℂ) (_ : NumberField K') (_ : K ≃ₐ[ℚ] K'), n = finrank ℚ K' := by
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have := NumberField.of_ringEquiv _ _ σ.rangeRestrictFieldEquiv
  let φ : K ≃ₐ[ℚ] σ.fieldRange := .ofRingEquiv (f := σ.rangeRestrictFieldEquiv) (map_ratCast _)
  exact ⟨_, this, φ, by rw [← RingOfIntegers.rank, finrank_eq_card_basis (mapBasis φ o), Fintype.card_fin]⟩

end QL.NumberFields

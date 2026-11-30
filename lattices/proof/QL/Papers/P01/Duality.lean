/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.Weyl

/-! # Paper 1, Theorem 25.1 and Corollary 25.17 in their minimal forms -/

public section

namespace QL.P01

open Real

theorem theorem_25_1a_detailed : Theorem_25_1a_detailed := by
  intro E 𝕜 _ _ _ _ δ U ν W full shape ne chain
  obtain ⟨L, weyl, bounds⟩ := HermitianLattice.maximalSlopes E 𝕜 δ U ⟨ν, shape⟩ W full
    (fun zero => ne (congrArg Shape.part zero)) (isChainFor_iff.1 chain)
  exact ⟨L, isWeylModule_iff.2 weyl, maxSlope_eq L ▸ canonicalPolygon_eq (M := U) ▸ bounds⟩

theorem theorem_25_1a : Theorem_25_1a := fun E _ _ δ U ν W rank =>
  theorem_25_1a_detailed E ℂ δ U ν W (full_iff.2 rank)

theorem theorem_25_1b : Theorem_25_1b := forCosineFields_of fun k δ U ν W full shape ne chain => by
  obtain ⟨L, t, weyl, least, bounds⟩ := HermitianLattice.integralForms.duality k δ U ⟨ν, shape⟩ W (full_iff.2 full)
    (fun zero => ne (congrArg Shape.part zero)) (isChainFor_iff.1 chain)
  exact ⟨L, t, isWeylModule_iff.2 weyl, least, maxSlope_eq L ▸ canonicalPolygon_eq (M := U) ▸ bounds⟩

theorem corollary_25_17 : Corollary_25_17 := forCosineFields_of fun k δ m U η full rank pos le exponent => by
  have finite : {W | IsTerm U W}.Finite := ((Set.finite_Iic U.degree.len).image U.degree.term).subset fun W term =>
    have ⟨i, le, eq⟩ := U.degree.isTerm_iff.1 (isTerm_iff_library.1 term)
    ⟨i, le, eq.symm⟩
  obtain ⟨𝒲, terms⟩ := finite.exists_finset_coe
  obtain ⟨φ, certificate⟩ := HermitianLattice.integralForms.certificates k δ m U 𝒲 η (full_iff.2 full) rank
    (fun W => (Set.ext_iff.1 terms W).trans (isTerm_iff_library.trans (exists_congr fun _ => U.eq_ge_iff W)))
    pos le exponent
  exact ⟨φ, terms ▸ isCertificate_iff.2 certificate⟩

/-- The hypotheses of Theorem 25.1 can be met: `𝓞²` with the shape `ω_2` and the chain `U`. -/
example (E : Type) [Field E] [NumberField E] : ∃ (U : HermitianLattice E (Fin 2)) (ν : Fin 2 → ℕ) (W : ℕ → U.Saturated),
    U.Full ∧ Antitone ν ∧ ν ≠ 0 ∧ IsChainFor ν W := by
  have full : (HermitianLattice.free (.std : Metric E (Fin 2))).Full :=
    HermitianLattice.full_ofIdeals (fun _ => one_ne_zero) _
  refine ⟨.free .std, fun _ => 1, fun _ => ⊤, full, antitone_const, by decide, fun g count_ne => ?_,
    fun _ _ _ _ => .inl le_rfl⟩
  obtain rfl : g = 2 := by
    by_contra ne
    rcases g with _ | _ | _ | g <;> simp_all [columnCount, extendByZero]
  exact HermitianLattice.rk_fin _

end QL.P01

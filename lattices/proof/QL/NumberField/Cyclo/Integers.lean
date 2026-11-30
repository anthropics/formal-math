/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algebra.Negacyclic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import QL.Num.Prime.Totient
import QL.NumberField.Ideal.Iso
public import QL.Algebra.RootsOfUnity

/-! # For `n = 2^a` the ring `ℤ[X]/(Xⁿ + 1)` is the ring of integers of the cyclotomic field of conductor `2n` -/

public section

namespace QL

open NumberField Module

namespace NumberFields

variable {K : Type} [Field K] [NumberField K] {n a : ℕ} {ζ : K}

theorem isCyclotomic_of_pow (hζ : ζ ^ 2 ^ a = -1) (hn : finrank ℚ K = 2 ^ a) :
    IsCyclotomicExtension {2 ^ (a + 1)} ℚ K := by
  have := (isPrimitiveRoot_of_pow hζ).intermediateField_adjoin_isCyclotomicExtension ℚ
  rw [show IntermediateField.adjoin ℚ {ζ} = ⊤ from IntermediateField.eq_of_le_of_finrank_eq le_top (by
    rw [IsCyclotomicExtension.Rat.finrank (2 ^ (a + 1)), IntermediateField.finrank_top', hn,
      Nat.totient_two_pow])] at this
  exact .equiv _ _ _ IntermediateField.topEquiv

variable (a K) in
/-- The root discriminant of the cyclotomic field of conductor `2n`, `n = 2^a`, is `n`. -/
theorem rootDiscr_two_pow [IsCyclotomicExtension {2 ^ (a + 1)} ℚ K] : rootDiscr K = 2 ^ a := by
  rw [rootDiscr_def, IsCyclotomicExtension.Rat.discr_prime_pow_succ 2 a K,
    IsCyclotomicExtension.Rat.finrank (2 ^ (a + 1)), Nat.totient_two_pow]
  simpa [abs_mul, abs_pow, ← pow_mul, mul_comm] using
    Real.pow_rpow_inv_natCast (x := 2 ^ a) (n := 2 ^ a) (by positivity) (by positivity)

/-- The powers `1, ζ, …, ζⁿ⁻¹` are a basis of the ring of integers. -/
theorem exists_basis_pow [IsCyclotomicExtension {2 ^ (a + 1)} ℚ K] (hζ : IsPrimitiveRoot ζ (2 ^ (a + 1))) :
    ∃ o : Basis (Fin (2 ^ a)) ℤ (𝓞 K), ∀ k, o k = hζ.toInteger ^ (k : ℕ) :=
  ⟨hζ.integralPowerBasis.basis.reindex (finCongr (hζ.integralPowerBasis_dim.trans (Nat.totient_two_pow a))),
    fun k => by simp [-mul_eq_zero]⟩

theorem exists_cyclotomic (hn : n = 2 ^ a) :
    ∃ (K : Subfield ℂ) (_ : NumberField K) (_ : IsCyclotomicExtension {2 ^ (a + 1)} ℚ K), n = finrank ℚ K := by
  have : IsCyclotomicExtension {2 ^ (a + 1)} ℚ (CyclotomicField _ ℚ) := CyclotomicField.isCyclotomicExtension ..
  obtain ⟨o, -⟩ := exists_basis_pow (IsCyclotomicExtension.zeta_spec (2 ^ (a + 1)) ℚ (CyclotomicField (2 ^ (a + 1)) ℚ))
  obtain ⟨K, _, φ, rank⟩ := exists_subfield o
  exact ⟨K, ‹_›, .equiv _ ℚ _ φ, hn.trans rank⟩

end NumberFields

open NumberFields

/-- `R` is the ring of integers of the cyclotomic field of conductor `2n`. -/
theorem exists_equiv_ringOfIntegers (a : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (_ : IsCyclotomicExtension {2 ^ (a + 1)} ℚ K), Nonempty (Negacyclic ℤ (2 ^ a) ≃+* 𝓞 K) := by
  obtain ⟨K, _, _, -⟩ := exists_cyclotomic (a := a) rfl
  have hζ := IsCyclotomicExtension.zeta_spec (2 ^ (a + 1)) ℚ K
  obtain ⟨o, ho⟩ := exists_basis_pow hζ
  have root : hζ.toInteger ^ 2 ^ a = -1 :=
    (hζ.toInteger_isPrimitiveRoot.pow (by positivity) (pow_succ ..)).eq_neg_one_of_two_right
  exact ⟨K, _, ‹_›, ‹_›, ⟨.ofBijective _ (Negacyclic.bijective_eval_of_basis root ho)⟩⟩

instance (a : ℕ) : IsDedekindDomain (Negacyclic ℤ (2 ^ a)) := by
  obtain ⟨K, _, _, _, ⟨e⟩⟩ := exists_equiv_ringOfIntegers a
  have := e.toMulEquiv.isDomain
  have := isNoetherianRing_of_ringEquiv _ e.symm
  have := Ring.DimensionLEOne.of_ringEquiv e
  have := IsIntegrallyClosed.of_equiv e.symm
  exact { }

instance (a : ℕ) : CharZero (Negacyclic ℤ (2 ^ a)) := Algebra.charZero_of_charZero ℤ _

end QL

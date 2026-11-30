/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.NumberField.RealSubfield.Field

/-! # The prime of `𝓞_N` above `2` (P01 Lemma 15.3) -/

public section

namespace QL

open NumberField Module Polynomial

variable (k : ℕ)

/-- Proof of Lemma 15.3: `C_N(2) = 2`, the value of `y^N + y^(-N)` at `y = 1`. -/
theorem eval_two_cN (R : Type) [CommRing R] : (cN R k).eval 2 = 2 := by
  have value := aeval_chebyshevC (R := R) (mul_one (1 : R)) (mul_one 1) (2 ^ k)
  rwa [one_pow, one_add_one_eq_two] at value

/-- Lemma 15.3: `Nm(2 - θ_1) = C_N(2) = 2`. -/
theorem norm_two_sub_theta : Algebra.norm ℚ (2 - theta k 1) = 2 := by
  obtain ⟨B, hB⟩ := exists_powerBasis k
  have charpoly := Matrix.eval_charpoly (Algebra.leftMulMatrix B.basis B.gen) 2
  rw [charpoly_leftMulMatrix, hB, minpoly_theta_one, eval_two_cN, map_ofNat] at charpoly
  rw [Algebra.norm_eq_matrix_det B.basis, map_sub, map_ofNat, ← charpoly]

theorem absNorm_prime2 : Ideal.absNorm (prime2 k) = 2 := by
  have norm_eq : Algebra.norm ℤ (2 - thetaO k 1) = 2 := by
    rw [← Int.cast_inj (α := ℚ), Algebra.coe_norm_int]
    exact norm_two_sub_theta k
  rw [prime2, Ideal.absNorm_span_singleton, norm_eq]
  rfl

theorem prime2_ne_bot : prime2 k ≠ ⊥ := fun h => by simpa [h] using absNorm_prime2 k

instance : (prime2 k).IsMaximal :=
  (Ideal.isPrime_of_irreducible_absNorm (absNorm_prime2 k ▸ Nat.prime_two)).isMaximal (prime2_ne_bot k)

/-- Lemma 15.3: `𝓞_N / 𝔭 = 𝔽_2`; as this is a field, `𝔭` is a prime ideal. -/
theorem nonempty_quotient_prime2 : Nonempty (ON k ⧸ prime2 k ≃+* ZMod 2) := by
  have card_eq : Nat.card (ON k ⧸ prime2 k) = 2 := absNorm_prime2 k
  have : Finite (ON k ⧸ prime2 k) := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite (ON k ⧸ prime2 k)
  exact ⟨(ZMod.ringEquivOfPrime _ Nat.prime_two (Nat.card_eq_fintype_card.symm.trans card_eq)).symm⟩

end QL

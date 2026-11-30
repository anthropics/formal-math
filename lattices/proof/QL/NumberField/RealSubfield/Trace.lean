/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.NumberField.RealSubfield.Field
public import QL.NumberField.Ideal.Codifferent
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import QL.Algebra.RootsOfUnity

/-! # The `θ_j` are orthogonal for the normalized trace (P01 Lemma 15.2 (a)) -/

public section

namespace QL

open NumberField Module Polynomial

variable (k : ℕ)

@[sign] theorem thetaSq_pos (j : ℕ) : 0 < thetaSq j := by unfold thetaSq; split_ifs <;> simp

theorem thetaSq_le (j : ℕ) : thetaSq j ≤ 2 := by unfold thetaSq; split_ifs <;> simp

theorem exists_mul_thetaSq (j : ℕ) : ∃ c : ℤ, (c : ℚ) * thetaSq j = 2 := by
  unfold thetaSq
  split_ifs
  exacts [⟨2, by simp⟩, ⟨1, by simp⟩]

theorem sum_thetaSq : ∑ j : Fin (2 ^ k), thetaSq j = 2 * 2 ^ k - 1 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 ^ k ≠ 0 by positivity)
  rw [Fin.sum_univ_eq_sum_range, hn, Finset.sum_range_succ']
  simp [thetaSq]
  omega

theorem prod_thetaSq : ∏ j : Fin (2 ^ k), thetaSq j = 2 ^ (2 ^ k - 1) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 ^ k ≠ 0 by positivity)
  rw [Fin.prod_univ_eq_prod_range, hn, Finset.prod_range_succ']
  simp [thetaSq]

/-! ## Orthogonality -/

/-- Lemma 15.2 (a): `tr 1 = 1`. -/
theorem tr_one : tr (1 : EN k) = 1 := by
  have : (tr (1 : EN k) : ℝ) = 1 := by simp [tr_eq_mean]
  exact_mod_cast this

/-- Proof of Lemma 15.2, second paragraph: the conjugates of a root of unity of order `2^a ≥ 4`, the roots of
`x^(2^(a-1)) + 1`, add up to `0`. -/
private theorem trace_eq_zero {L : Type} [Field L] [CharZero L] [FiniteDimensional ℚ L] {y : L} {a : ℕ}
    (hy : IsPrimitiveRoot y (2 ^ (a + 2))) : Algebra.trace ℚ L y = 0 := by
  have minpoly_eq : minpoly ℚ y = X ^ 2 ^ (a + 1) + C 1 :=
    (cyclotomic_eq_minpoly_rat hy (by positivity)).symm.trans (cyclotomic_two_pow ℚ (a + 1))
  have two_le : 2 ≤ 2 ^ (a + 1) := Nat.le_self_pow a.succ_ne_zero 2
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, minpoly_eq,
    nextCoeff_of_natDegree_pos (by rw [natDegree_X_pow_add_C]; omega), natDegree_X_pow_add_C, coeff_add, coeff_X_pow,
    coeff_C, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

/-- Proof of Lemma 15.2, second paragraph: `z^i` has an order `2^a ≥ 4` if `2N ∤ i`, so `tr θ_i = 0`. The traces are
compared in `L = ℚ(z)`. -/
private theorem tr_theta {i : ℕ} (h : ¬2 * 2 ^ k ∣ i) : tr (theta k i) = 0 := by
  have hz₀ := Complex.isPrimitiveRoot_exp (4 * 2 ^ k) (by positivity)
  generalize Complex.exp _ = z₀ at hz₀
  let L := IntermediateField.adjoin ℚ {z₀}
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional (hz₀.isIntegral (by positivity)).tower_top
  obtain ⟨z, hz⟩ : ∃ z : L, IsPrimitiveRoot z (4 * 2 ^ k) :=
    ⟨IntermediateField.AdjoinSimple.gen ℚ z₀, .of_map_of_injective (f := algebraMap L ℂ) hz₀ (algebraMap L ℂ).injective⟩
  obtain ⟨a, ha⟩ : ∃ a, IsPrimitiveRoot (z ^ i) (2 ^ (a + 2)) := by
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one (x := z ^ i) (n := 2 ^ (k + 2))
      (by rw [← pow_mul, hz.pow_eq_one_iff_dvd]; exact ⟨i, by ring⟩))
    obtain ⟨a, rfl⟩ : ∃ a, b = a + 2 := Nat.exists_eq_add_of_le' <| not_lt.1 fun l => h <| by
      have dvd_two := orderOf_dvd_iff_pow_eq_one.1
        (hb ▸ pow_dvd_pow 2 (Nat.le_of_lt_succ l) : orderOf (z ^ i) ∣ 2 ^ 1)
      rw [← pow_mul, hz.pow_eq_one_iff_dvd, pow_one, show 4 * 2 ^ k = 2 * 2 ^ k * 2 by ring] at dvd_two
      exact Nat.dvd_of_mul_dvd_mul_right two_pos dvd_two
    exact ⟨a, hb ▸ IsPrimitiveRoot.orderOf _⟩
  obtain ⟨f, hf, -⟩ := existsUnique_hom k hz
  let := f.toAlgebra
  have : Module.Finite (EN k) L := .of_restrictScalars_finite ℚ _ _
  have tower := Algebra.trace_trace (R := ℚ) (S := EN k) (algebraMap (EN k) L (theta k i))
  rw [Algebra.trace_algebraMap, map_nsmul, RingHom.algebraMap_toAlgebra, hf i fun e => h (e ▸ dvd_zero _), map_add,
    inv_pow, trace_eq_zero ha, trace_eq_zero ha.inv, add_zero, smul_eq_zero,
    or_iff_right finrank_pos.ne'] at tower
  rw [tr_apply, tower, zero_div]

theorem tr_cheb {j : ℤ} (h : ¬(2 * 2 ^ k : ℤ) ∣ j) : tr (cheb k j) = 0 := by
  have h' : ¬2 * 2 ^ k ∣ j.natAbs := fun d => h (Int.natCast_dvd.2 d)
  have := tr_theta k h'
  rw [theta_of_ne k fun e => h' (by simp [e])] at this
  rcases Int.natAbs_eq j with e | e
  · rwa [e]
  · rwa [e, cheb_neg]

theorem tr_two : tr (2 : EN k) = 2 := by rw [← one_add_one_eq_two, map_add, tr_one, one_add_one_eq_two]

/-- Proof of Lemma 15.2: `θ_j θ_l = θ_{j+l} + θ_{j-l}` for `1 ≤ l < j`. -/
theorem theta_mul_theta {j l : ℕ} (hl : l ≠ 0) (h : l < j) :
    theta k j * theta k l = theta k (j + l) + theta k (j - l) := by
  rw [theta_of_ne k hl, theta_of_ne k (by omega), theta_of_ne k (by omega), theta_of_ne k (by omega), cheb_mul,
    Nat.cast_sub h.le, Nat.cast_add]

/-- Proof of Lemma 15.2: `θ_j² = θ_{2j} + 2` for `j ≥ 1`. -/
theorem theta_mul_self {j : ℕ} (hj : j ≠ 0) : theta k j * theta k j = theta k (j + j) + 2 := by
  rw [theta_of_ne k hj, theta_of_ne k (by omega), cheb_mul, sub_self, cheb_zero, Nat.cast_add]

/-- Lemma 15.2 (a): orthogonality. -/
theorem tr_theta_mul (i j : Fin (2 ^ k)) : tr (theta k i * theta k j) = if i = j then (thetaSq i : ℚ) else 0 := by
  have vanish {m : ℕ} (ne : m ≠ 0) (lt : m < 2 * 2 ^ k) : tr (theta k m) = 0 :=
    tr_theta k fun dvd => ne (Nat.eq_zero_of_dvd_of_lt dvd lt)
  have orthogonal {j l : ℕ} (lt : l < j) (hj : j < 2 ^ k) : tr (theta k j * theta k l) = 0 := by
    obtain rfl | hl := eq_or_ne l 0
    · rw [theta_zero, mul_one, vanish lt.ne' (by omega)]
    · rw [theta_mul_theta k hl lt, map_add, vanish (by omega) (by omega), vanish (by omega) (by omega), add_zero]
  rcases lt_trichotomy i j with lt | rfl | lt
  · rw [ite_eq_right lt.ne, mul_comm, orthogonal lt j.2]
  · obtain zero | ne := eq_or_ne i.1 0
    · simp [zero, thetaSq, tr_one]
    · rw [theta_mul_self k ne, map_add, vanish (by omega) (by omega), tr_two]
      simp [thetaSq, ne]
  · rw [ite_eq_right lt.ne', orthogonal lt i.2]

theorem tr_sum_mul (c : Fin (2 ^ k) → ℚ) (j : Fin (2 ^ k)) :
    tr ((∑ i, c i • theta k i) * theta k j) = thetaSq j * c j := by
  rw [mul_comm _ (c j)]
  simp [Finset.sum_mul, tr_theta_mul]

end QL

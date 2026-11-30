/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Places
public import QLStatement.Base.Tasks.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-! TRUSTED. No machine here. The fields `E_N` and the rings `𝓞_N`, `N = 2^k`, and how their elements are written
(paper 1, Definitions 15.1, C.2). -/

public section

namespace QL

/-! ## The fields E_N (Definition 15.1) -/

section

open NumberField Module Polynomial

/-- The polynomial `C_N`, `N = 2^k`, with `C_N(y + y⁻¹) = y^N + y^(-N)` (Lemma 15.3). -/
@[expose] noncomputable def cN (R : Type) [CommRing R] (k : ℕ) : R[X] := Chebyshev.C R (2 ^ k : ℕ)

theorem chebyshevC_int (n : ℕ) : (Chebyshev.C ℤ n).natDegree = n ∧
    (Chebyshev.C ℤ (n + 1 : ℕ)).natDegree = n + 1 ∧ (Chebyshev.C ℤ (n + 1 : ℕ)).Monic := by
  induction n with
  | zero => simp [monic_X]
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have e : Chebyshev.C ℤ (n + 1 + 1 : ℕ) = X * Chebyshev.C ℤ (n + 1 : ℕ) - Chebyshev.C ℤ n := by
      simp [add_assoc, Chebyshev.C_add_two ℤ n]
    have d : (X * Chebyshev.C ℤ (n + 1 : ℕ)).natDegree = n + 1 + 1 := by rw [natDegree_X_mul h2.ne_zero, h1]
    have l : (Chebyshev.C ℤ n).natDegree < (X * Chebyshev.C ℤ (n + 1 : ℕ)).natDegree := by omega
    exact ⟨h1, by rw [e, natDegree_sub_eq_left_of_natDegree_lt l, d],
      e ▸ (monic_X.mul h2).sub_of_left (degree_lt_degree l)⟩

theorem monic_chebyshevC {R : Type} [CommRing R] {j : ℕ} (hj : j ≠ 0) : (Chebyshev.C R j).Monic := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  exact Chebyshev.map_C (Int.castRingHom R) _ ▸ (chebyshevC_int n).2.2.map _

theorem natDegree_chebyshevC {R : Type} [CommRing R] [Nontrivial R] (j : ℕ) : (Chebyshev.C R j).natDegree = j := by
  obtain rfl | hj := eq_or_ne j 0
  · simp
  rw [← Chebyshev.map_C (Int.castRingHom R), (monic_chebyshevC hj).natDegree_map, (chebyshevC_int j).1]

theorem monic_cN (R : Type) [CommRing R] (k : ℕ) : (cN R k).Monic := monic_chebyshevC (by positivity)

theorem natDegree_cN (R : Type) [CommRing R] [Nontrivial R] (k : ℕ) : (cN R k).natDegree = 2 ^ k :=
  natDegree_chebyshevC _

theorem map_cN {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) : (cN R k).map f = cN S k :=
  Chebyshev.map_C f _

theorem cN_succ (R : Type) [CommRing R] (k : ℕ) : cN R (k + 1) = cN R k ^ 2 - 2 := by
  simp [cN, pow_succ', Chebyshev.C_mul, Chebyshev.C_two]

/-- Not printed; for the degree `N` of `E` in the sentence after Definition 15.1, cited from [Was97, Proposition 2.16]:
`C_N` is an Eisenstein polynomial at `2` for `N ≥ 2`. -/
theorem isEisensteinAt_cN (k : ℕ) : (cN ℤ (k + 1)).IsEisensteinAt (Ideal.span {2}) := by
  have h1 (k : ℕ) : ∃ q, cN ℤ k = X ^ 2 ^ k + 2 * q := by
    induction k with
    | zero => exact ⟨0, by simp [cN]⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨2 * X ^ 2 ^ k * q + 2 * q ^ 2 - 1, by rw [cN_succ, hq]; ring⟩
  have h2 (k : ℕ) : (cN ℤ (k + 1)).eval 0 = 2 ∨ (cN ℤ (k + 1)).eval 0 = -2 := by
    induction k with
    | zero => simp [cN, Chebyshev.C_two]
    | succ k ih => rw [cN_succ]; rcases ih with h | h <;> simp [h]
  refine (monic_cN ℤ _).isEisensteinAt_of_mem_of_notMem (by simp [Int.isUnit_iff]) (fun {n} hn => ?_) ?_
  · obtain ⟨q, hq⟩ := h1 (k + 1)
    rw [natDegree_cN] at hn
    simp [hq, Ideal.mem_span_singleton, coeff_X_pow, hn.ne]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_zero_eq_eval_zero]
    rcases h2 k with h | h <;> rw [h] <;> decide

theorem irreducible_cN (k : ℕ) : Irreducible (cN ℚ k) := by
  cases k with
  | zero => simpa [cN] using irreducible_X
  | succ k =>
    rw [← map_cN (algebraMap ℤ ℚ), ← (monic_cN ℤ _).irreducible_iff_irreducible_map_fraction_map]
    exact (isEisensteinAt_cN k).irreducible ((Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two)
      (monic_cN ℤ _).isPrimitive (by rw [natDegree_cN]; positivity)

instance (k : ℕ) : Fact (Irreducible (cN ℚ k)) := ⟨irreducible_cN k⟩

/-- The field `E_N`, `N = 2^k` (P01 Definition 15.1). -/
@[expose] def EN (k : ℕ) : Type := AdjoinRoot (cN ℚ k)

variable (k : ℕ)

noncomputable instance : Field (EN k) := inferInstanceAs (Field (AdjoinRoot (cN ℚ k)))

instance : CharZero (EN k) := algebraRat.charZero (AdjoinRoot (cN ℚ k))

instance : NumberField (EN k) where
  to_finiteDimensional := (AdjoinRoot.powerBasis (monic_cN ℚ k).ne_zero).finite

/-- The ring `𝓞_N`, `N = 2^k` (P01 Definition 15.1); it is `ℤ[θ_1]` by `isIntegral_iff_mem_adjoin`. -/
abbrev ON : Type := 𝓞 (EN k)

/-- `z^j + z^(-j)`, for all integers `j`. -/
@[expose] noncomputable def cheb (j : ℤ) : EN k := aeval (show EN k from AdjoinRoot.root (cN ℚ k)) (Chebyshev.C ℤ j)

/-- `θ_0 = 1` and `θ_j = z^j + z^(-j)` for `j ≥ 1` (P01 Definition 15.1). -/
@[expose] noncomputable def theta (j : ℕ) : EN k := if j = 0 then 1 else cheb k j

theorem theta_of_ne {j : ℕ} (hj : j ≠ 0) : theta k j = cheb k j := ite_eq_right hj

theorem theta_one_eq : theta k 1 = (show EN k from AdjoinRoot.root (cN ℚ k)) := by
  simp only [theta, cheb, one_ne_zero, ite_false, Nat.cast_one, Chebyshev.C_one]
  exact aeval_X _

theorem cheb_eq_aeval (j : ℤ) : cheb k j = aeval (theta k 1) (Chebyshev.C ℤ j) := by
  rw [theta_one_eq, cheb]

theorem map_cheb {L : Type} [CommRing L] (f : EN k →+* L) (j : ℤ) :
    f (cheb k j) = (Chebyshev.C L j).eval (f (theta k 1)) := by
  rw [cheb_eq_aeval, ← Chebyshev.aeval_C (R := ℤ)]
  exact (aeval_algHom_apply f.toIntAlgHom _ _).symm

theorem eval_cheb (i j : ℤ) : (Chebyshev.C (EN k) i).eval (cheb k j) = cheb k (i * j) := by
  rw [cheb_eq_aeval, cheb_eq_aeval, Chebyshev.C_mul, aeval_comp, Chebyshev.aeval_C _ i]

theorem aeval_theta_one_cN : aeval (theta k 1) (cN ℚ k) = 0 := by
  rw [theta_one_eq]
  exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self

theorem cheb_pow : cheb k (2 ^ k : ℕ) = 0 := by
  rw [← aeval_theta_one_cN, cheb_eq_aeval, cN, Chebyshev.aeval_C, Chebyshev.aeval_C]

theorem isIntegral_cheb (j : ℤ) : IsIntegral ℤ (cheb k j) := by
  have h : IsIntegral ℤ (theta k 1) := ⟨cN ℤ k, monic_cN ℤ k, ((cheb_eq_aeval k _).symm.trans (cheb_pow k))⟩
  rw [cheb_eq_aeval]
  exact .of_mem_of_fg _ h.fg_adjoin_singleton _ (aeval_mem_adjoin_singleton _ _)

theorem isIntegral_theta (j : ℕ) : IsIntegral ℤ (theta k j) := by
  unfold theta
  split_ifs
  exacts [isIntegral_one, isIntegral_cheb k j]

/-- `θ_j` as an element of `𝓞_N`. -/
@[expose] noncomputable def thetaO (j : ℕ) : ON k := ⟨theta k j, isIntegral_theta k j⟩

@[simp] theorem finrank_EN : finrank ℚ (EN k) = 2 ^ k :=
  (AdjoinRoot.powerBasis (monic_cN ℚ k).ne_zero).finrank.trans (natDegree_cN ℚ k)

theorem adjoin_theta_one : Algebra.adjoin ℚ {theta k 1} = ⊤ := by
  rw [theta_one_eq]
  exact AdjoinRoot.adjoinRoot_eq_top

theorem EN.hom_ext {L : Type} [Ring L] [Algebra ℚ L] {f g : EN k →+* L} (h : f (theta k 1) = g (theta k 1)) :
    f = g := by
  have : f.toRatAlgHom = g.toRatAlgHom := AlgHom.ext_of_adjoin_eq_top (adjoin_theta_one k) (by simpa using h)
  exact RingHom.ext fun x => DFunLike.congr_fun this x

/-- The homomorphism that sends `θ_1` to a root of `C_N`. -/
@[expose]
noncomputable def EN.lift {L : Type} [CommRing L] [Algebra ℚ L] (x : L) (hx : aeval x (cN ℚ k) = 0) : EN k →+* L :=
  AdjoinRoot.lift (algebraMap ℚ L) x hx

instance : IsTotallyReal (EN k) where
  isReal w := by
    rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
    refine EN.hom_ext k ?_
    obtain ⟨a, ha⟩ := Complex.cos_surjective (w.embedding (theta k 1) / 2)
    have h1 : w.embedding (theta k 1) = 2 * Complex.cos a := by rw [ha]; ring
    have h2 := map_cheb k w.embedding (2 ^ k : ℕ)
    rw [cheb_pow, map_zero, h1, Chebyshev.C_two_mul_complex_cos, eq_comm, mul_eq_zero, or_iff_right two_ne_zero,
      Complex.cos_eq_zero_iff] at h2
    obtain ⟨m, hm⟩ := h2
    have h3 : a = (((2 * m + 1) * Real.pi / 2 / 2 ^ k : ℝ) : ℂ) := by
      push_cast at hm ⊢
      rw [← hm]
      field_simp
    rw [ComplexEmbedding.conjugate_coe_eq, h1, h3, ← Complex.ofReal_cos, map_mul, Complex.conj_ofReal, map_ofNat]

theorem aeval_theta_two_cN : aeval (theta (k + 1) 2) (cN ℚ k) = 0 := by
  rw [cN, Chebyshev.aeval_C, theta_of_ne _ two_ne_zero, eval_cheb, ← Nat.cast_mul, ← pow_succ, cheb_pow]

noncomputable instance : Algebra (EN k) (EN (k + 1)) := (EN.lift k (theta (k + 1) 2) (aeval_theta_two_cN k)).toAlgebra

theorem finrank_tower : finrank (EN k) (EN (k + 1)) = 2 := by
  have := finrank_mul_finrank ℚ (EN k) (EN (k + 1))
  rw [finrank_EN, finrank_EN, pow_succ] at this
  exact Nat.eq_of_mul_eq_mul_left (by positivity) this

end

/-! ## Coordinates (Definition C.2) -/

section

open NumberField Module Polynomial

variable (k : ℕ)

/-- `tr (θ_j²)`. -/
@[expose] def thetaSq (j : ℕ) : ℕ := if j = 0 then 1 else 2

open Classical in
/-- The basis `θ_0, …, θ_{N-1}` of `E_N`; the second case does not occur (`thetaBasis_apply`). -/
@[expose] noncomputable def thetaBasis : Basis (Fin (2 ^ k)) ℚ (EN k) :=
  if h : LinearIndependent ℚ fun j : Fin (2 ^ k) => theta k j then basisOfLinearIndependentOfCardEqFinrank h (by simp)
  else finBasisOfFinrankEq ℚ _ (finrank_EN k)

variable {k}

/-- The coordinates of `x ∈ E_N` (Definition C.2). -/
@[expose] noncomputable def coord (x : EN k) (j : Fin (2 ^ k)) : ℚ := (thetaBasis k).repr x j

/-- The element with given coordinates. -/
@[expose] noncomputable def ofCoord (c : Fin (2 ^ k) → ℚ) : EN k := ∑ j, c j • theta k j

/-- The coordinates of `x ∈ E_ℝ = ℝ^V` (Definition C.2). -/
@[expose]
noncomputable def coordR (x : Place (EN k) → ℝ) (j : Fin (2 ^ k)) : ℝ := (mean fun v => x v * v (theta k j)) / thetaSq j

/-- The coordinates rounded to nearest integers. -/
@[expose] noncomputable def roundInt (x : EN k) : EN k := ofCoord fun j => (round (coord x j) : ℚ)

variable (k)

/-- The ideal `𝔭 = (2 - θ_1) 𝓞_N` (Lemma 15.3). -/
@[expose] noncomputable def prime2 : Ideal (ON k) := Ideal.span {2 - thetaO k 1}

end

/-! ## How elements are written -/

/-- An element of `E_N` is given by its coordinates (Definition C.2). -/
noncomputable instance {k : ℕ} : Enc (EN k) := ⟨fun x => enc (coord x)⟩

noncomputable instance {k : ℕ} : QCoord (EN k) := ⟨2 ^ k, (thetaBasis k).equivFun⟩

/-! ## The basis of E_N over E_(N/2) -/

section

open NumberField Module Polynomial

variable (k : ℕ)

open Classical in
/-- The basis (1, θ₁) of E_N over E_(N/2); the second case does not occur (`coe_towerBasis`). -/
@[expose] noncomputable def towerBasis : Basis (Fin 2) (EN k) (EN (k + 1)) :=
  if h : ⊤ ≤ Submodule.span (EN k) (Set.range ![1, theta (k + 1) 1]) then
    basisOfTopLeSpanOfCardEqFinrank _ h (by simp [finrank_tower])
  else finBasisOfFinrankEq _ _ (finrank_tower k)

end

/-- The exponent `k` with `2^k = ⌈n / 2⌉`, for `n` a power of two. -/
@[expose] def halfLog (n : ℕ) : ℕ := Nat.log 2 n - 1

end QL

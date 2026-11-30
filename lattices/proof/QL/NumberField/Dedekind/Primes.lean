/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
import QL.LinAlg.Finite.FullRank
import Mathlib.RingTheory.Ideal.Int
public import QL.Algebra.Ring.Index

/-! # The primes of a Dedekind domain that divide an integer

Their number and norms, the share of the invertible matrices modulo `Q`. -/

public section

namespace QL

open Finset Ideal UniqueFactorizationMonoid

variable (R : Type*) [CommRing R] [IsDedekindDomain R]

/-- The set of the prime ideals that divide `Q R`. -/
@[expose] noncomputable def primesOf (Q : ℕ) : Finset (Ideal R) := (normalizedFactors (span {(Q : R)})).toFinset

variable {R} {Q : ℕ} {P : Ideal R}

theorem prime_of_mem_primesOf (h : P ∈ primesOf R Q) : Prime P :=
  prime_of_normalized_factor P (Multiset.mem_toFinset.1 h)

theorem isMaximal_of_mem_primesOf (h : P ∈ primesOf R Q) : P.IsMaximal :=
  (isPrime_of_prime (prime_of_mem_primesOf h)).isMaximal (prime_of_mem_primesOf h).ne_zero

theorem pairwise_isCoprime_primesOf : (primesOf R Q : Set (Ideal R)).Pairwise IsCoprime := fun _ hP _ hP' ne =>
  have := isMaximal_of_mem_primesOf hP
  have := isMaximal_of_mem_primesOf hP'
  isCoprime_of_isMaximal ne

section
variable [Infinite R] [Module.Free ℤ R] [Module.Finite ℤ R]

theorem two_le_absNorm (h : Prime P) : 2 ≤ absNorm P := by
  have ne_zero : absNorm P ≠ 0 := mt absNorm_eq_zero_iff.1 h.ne_zero
  have ne_one : absNorm P ≠ 1 := mt absNorm_eq_one_iff.1 (isPrime_of_prime h).ne_top
  omega

theorem two_le_absNorm_of_mem (h : P ∈ primesOf R Q) : 2 ≤ absNorm P := two_le_absNorm (prime_of_mem_primesOf h)

end

variable [CharZero R]

omit [IsDedekindDomain R] in
theorem span_natCast_ne_bot (hQ : 1 ≤ Q) : span {(Q : R)} ≠ ⊥ := by simpa using Nat.ne_zero_of_lt hQ

theorem mem_primesOf (hQ : 1 ≤ Q) : P ∈ primesOf R Q ↔ P.IsPrime ∧ P ∣ span {(Q : R)} := by
  rw [primesOf, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (span_natCast_ne_bot hQ), dvd_iff_le]

theorem liesOver_of_mem_primesOf {p : ℕ} (hp : p.Prime) (h : P ∈ primesOf R p) : P.LiesOver (span {(p : ℤ)}) := by
  have := Fact.mk hp
  rw [liesOver_iff_dvd_map (isMaximal_of_mem_primesOf h).ne_top, map_span, Set.image_singleton, map_natCast]
  exact ((mem_primesOf hp.one_le).1 h).2

/-- A prime of `R` that divides `Q` divides a rational prime `p ∣ Q`. -/
theorem exists_mem_primesOf_prime (hQ : 1 ≤ Q) (h : P ∈ primesOf R Q) : ∃ p ∈ Q.primeFactors, P ∈ primesOf R p := by
  obtain ⟨prime, dvd⟩ := (mem_primesOf hQ).1 h
  rw [dvd_span_singleton, ← Nat.prod_factorization_pow_eq_self (Nat.ne_zero_of_lt hQ), Finsupp.prod, Nat.cast_prod,
    prime.prod_mem_iff] at dvd
  obtain ⟨p, hp, mem⟩ := dvd
  exact ⟨p, hp, (mem_primesOf (Nat.pos_of_mem_primeFactors hp)).2
    ⟨prime, dvd_span_singleton.2 (prime.mem_of_pow_mem _ (Nat.cast_pow (α := R) p _ ▸ mem))⟩⟩

theorem sum_primesOf_le (hQ : 1 ≤ Q) {φ : Ideal R → ℝ} (nonneg : ∀ P, Prime P → 0 ≤ φ P) :
    ∑ P ∈ primesOf R Q, φ P ≤ ∑ p ∈ Q.primeFactors, ∑ P ∈ primesOf R p, φ P := by
  choose! under under_mem over using fun P => exists_mem_primesOf_prime (R := R) (P := P) hQ
  rw [← sum_fiberwise_of_maps_to under_mem]
  refine sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun P hP _ =>
    nonneg P (prime_of_mem_primesOf hP)
  exact (mem_filter.1 hP).2 ▸ over P (mem_filter.1 hP).1

variable [Infinite R]

/-- The share of the invertible matrices over `S = R / Q R`. -/
theorem card_isUnit_div_eq_prod_primesOf (hQ : 1 ≤ Q) {S : Type*} [CommRing S] [Finite S] {φ : R →+* S}
    (onto : Function.Surjective φ) (ker : RingHom.ker φ = span {(Q : R)}) (n : ℕ) :
    (Nat.card {A : Matrix (Fin n) (Fin n) S // IsUnit A} : ℝ) / Nat.card (Matrix (Fin n) (Fin n) S) =
      ∏ P ∈ primesOf R Q, ∏ i ∈ range n, (1 - ((absNorm P : ℝ) ^ (i + 1))⁻¹) := by
  have mem {P} : P ∈ primesOf R Q ↔ P.IsPrime ∧ RingHom.ker φ ≤ P := by rw [mem_primesOf hQ, ker, dvd_iff_le]
  have (P : primesOf R Q) := isMaximal_of_mem_primesOf P.2
  let (P : primesOf R Q) := Quotient.field P.1
  let g (P : primesOf R Q) : S →+* R ⧸ P.1 :=
    φ.liftOfSurjective onto ⟨Ideal.Quotient.mk _, (mem.1 P.2).2.trans_eq mk_ker.symm⟩
  have g_φ (P x) : g P (φ x) = Ideal.Quotient.mk _ x := φ.liftOfSurjective_comp_apply ..
  rw [← prod_coe_sort]
  refine Matrix.card_isUnit_div_eq_prod g (fun y => ?_) (onto.forall.2 fun x ne => by_contra fun hx => ?_) n
  · obtain ⟨x, hx⟩ := pi_quotient_surjective (pairwise_isCoprime_primesOf.subtype ..) y
    exact ⟨φ x, fun P => (g_φ P x).trans (hx P)⟩
  · obtain ⟨M, hM, hx⟩ := exists_max_ideal_of_mem_nonunits hx
    exact ne ⟨M.comap φ, mem.2 ⟨inferInstance, ker_le_comap φ⟩⟩ ((g_φ ..).trans (Quotient.eq_zero_iff_mem.2 hx))

end QL

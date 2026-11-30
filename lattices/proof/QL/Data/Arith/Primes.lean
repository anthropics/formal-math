/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Ring.Sum
public import QL.Num.Prime.Factors
public import Mathlib.NumberTheory.PrimeCounting

/-! # Polynomial time: prime factors -/

public section

namespace QL

open Finset

/-- A list of numbers above `1` is not much longer than their product. -/
theorem two_pow_leafCount_le_prod {l : List ℕ} (h : ∀ p ∈ l, 2 ≤ p) : 2 ^ leafCount l ≤ 2 * l.prod ^ 5 := by
  induction l with
  | nil => simp [leafCount_list]
  | cons p l ih =>
    have two_le : 2 ≤ p.size := Nat.lt_size.2 (h p List.mem_cons_self)
    have head_le : 2 ^ leafCount p ≤ p ^ 5 :=
      calc 2 ^ leafCount p ≤ 2 ^ ((p.size - 1) * 5) :=
        Nat.pow_le_pow_right two_pos ((leafCount_nat_le p).trans (by omega))
        _ ≤ p ^ 5 := (pow_mul ..).trans_le (Nat.pow_le_pow_left (Nat.lt_size.1 (by omega)) 5)
    calc 2 ^ leafCount (p :: l) = 2 ^ leafCount p * 2 ^ leafCount l := pow_add ..
      _ ≤ p ^ 5 * (2 * l.prod ^ 5) := Nat.mul_le_mul head_le (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
      _ = 2 * (p :: l).prod ^ 5 := by rw [List.prod_cons]; ring

private theorem leafCount_primeFactorsList_le (n : ℕ) : leafCount n.primeFactorsList ≤ 5 * leafCount n + 1 := by
  obtain rfl | pos := eq_or_ne n 0
  · simp [leafCount_list]
  refine (Nat.pow_le_pow_iff_right one_lt_two).1 ?_
  calc _ ≤ 2 * n.primeFactorsList.prod ^ 5 :=
        two_pow_leafCount_le_prod fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le
    _ ≤ 2 * (2 ^ leafCount n) ^ 5 := by
        rw [Nat.prod_primeFactorsList pos]
        gcongr
        exact (lt_two_pow_leafCount n).le
    _ = _ := by ring

namespace Poly

variable {Γ : Ctx} {n m p : Γ.ι → ℕ}

@[poly] theorem un_minFac (hn : PolyU Γ n) : PolyU Γ fun i => (n i).minFac := by
  have exists_divisor (i) : ∃ j, 2 ≤ j ∧ j ∣ n i ∨ n i = 1 ∧ j = 1 := by
    by_cases h : n i = 1
    exacts [⟨1, .inr ⟨h, rfl⟩⟩, ⟨_, .inl ⟨(Nat.minFac_prime h).two_le, Nat.minFac_dvd _⟩⟩]
  have find_eq (i) : Nat.find (exists_divisor i) = (n i).minFac := by
    by_cases h : n i = 1
    · simp [Nat.find_eq_iff, h]
    · simpa [Nat.find_eq_iff, h, (Nat.minFac_prime h).two_le, Nat.minFac_dvd] using
        fun j lt two_le dvd => (Nat.minFac_le_of_dvd two_le dvd).not_gt lt
  have find_le (i) : Nat.find (exists_divisor i) ≤ n i + 2 := by
    rw [find_eq]
    obtain h | h := (n i).eq_zero_or_pos
    · simp [h]
    · exact (Nat.minFac_le h).trans (Nat.le_add_right ..)
  exact (un_natFind (h := exists_divisor) ((hn.bd.add (.const 2)).of_le find_le) (by poly [hn.toPoly])).congr fun i =>
    congrArg _ (find_eq i)

/-- Trial division. -/
@[poly low] theorem un_prime (hp : PolyU Γ p) : Poly Γ fun i => (p i).Prime :=
  (((const 2).nat_le hp.toPoly).and' (hp.un_minFac.toPoly.eq hp.toPoly)).congr_iff fun _ => Nat.prime_def_minFac.symm

@[poly] theorem un_padicValNat (hp : Poly Γ p) (hn : Poly Γ n) : PolyU Γ fun i => padicValNat (p i) (n i) := by
  have exponents : Poly Γ fun i => {k ∈ Ico 1 (n i).size | p i ^ k ∣ n i} := by
    refine ((const 1).finset_Ico hn.un_size).finset_filter (nat_dvd (hp.weaken.nat_pow ?_) hn.weaken)
    exact .of_le .var hn.un_size.weaken fun k => (mem_Ico.1 k.2.2).2.le
  have proper : Poly Γ fun i => 1 < p i ∧ 0 < n i := by poly
  refine ((proper.ite' exponents.finset_card (un_const 0)).congr fun i => ?_).resize
    (hn.leafCount.of_le fun i => (padicValNat_le_size ..).trans (size_lt_leafCount _).le).leafCount_un
  simp only [padicValNat_eq_card, apply_ite UnaryNumber.mk]

/-- The exponent of a number that is known to be a prime, `0` or `1`. -/
theorem un_factorization_of_prime (hn : Poly Γ n) (hp : Poly Γ p) (h : ∀ i, (p i).Prime ∨ p i ≤ 1) :
    PolyU Γ fun i => (n i).factorization (p i) := by
  refine (hp.un_padicValNat hn).congr fun i => congrArg _ ?_
  obtain h | h := h i
  · exact (Nat.factorization_def _ h).symm
  · obtain e | e : p i = 0 ∨ p i = 1 := by omega
    all_goals simp [e]

/-- The exponent of `p`, given a test whether `p` is a prime. -/
theorem un_factorization_of_test (hn : Poly Γ n) (hp : Poly Γ p) (ht : Poly Γ fun i => (p i).Prime) :
    PolyU Γ fun i => (n i).factorization (p i) :=
  (hn.un_factorization_of_prime (ht.ite' hp (const 0)) fun i => by split_ifs <;> simp [*]).congr fun i => by
    by_cases h : (p i).Prime <;> simp [h]

/-- Division by the primes up to `m`, as often as possible. -/
theorem smallFactors (hn : Poly Γ n) (hm : PolyU Γ m) : Poly Γ fun i => (n i).primeFactorsList.filter (· ≤ m i) := by
  refine ((hm.un_succ.list_range.list_flatMap
    (list_replicate (un_factorization_of_test hn.weaken .var ?prime) .var)).congr
    fun _ => (Nat.filter_primeFactorsList ..).symm).resize ((((PBd.const 5).mul hn.leafCount).add (.const 1)).of_le
      fun _ => (leafCount_le_of_sublist List.filter_sublist).trans (leafCount_primeFactorsList_le _))
  exact un_prime (.of_le .var hm.weaken fun p => Nat.le_of_lt_succ (List.mem_range.1 p.2.2))

theorem primeFactorsList (hn : Poly Γ n) (hm : PolyU Γ m) (h : ∀ i p, p.Prime → p ∣ n i → p ≤ m i) :
    Poly Γ fun i => (n i).primeFactorsList :=
  (hn.smallFactors hm).congr fun i => Nat.filter_primeFactorsList_eq_self (h i)

end Poly

end QL

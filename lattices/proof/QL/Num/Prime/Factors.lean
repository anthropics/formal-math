/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Size
import QL.Num.Nat.Size

/-! # Prime factors: how many there are, the small ones, their multiplicities -/

public section

namespace Nat

open Finset

/-- A number `n ≠ 0` has at most `log_b n` prime factors that are at least `b`. -/
theorem pow_card_le_of_subset_primeFactors {n b : ℕ} {S : Finset ℕ} (h : n ≠ 0) (sub : S ⊆ n.primeFactors)
    (large : ∀ p ∈ S, b ≤ p) : b ^ #S ≤ n :=
  calc b ^ #S ≤ ∏ p ∈ S, p := pow_card_le_prod _ _ b large
    _ ≤ n := le_of_dvd h.bot_lt ((prod_dvd_prod_of_subset _ _ _ sub).trans n.prod_primeFactors_dvd)

theorem three_pow_card_odd_primeFactors_le {n : ℕ} (h : n ≠ 0) : 3 ^ #(n.primeFactors.erase 2) ≤ n :=
  pow_card_le_of_subset_primeFactors h (erase_subset ..) fun _ hp =>
    (prime_of_mem_primeFactors (mem_of_mem_erase hp)).two_le.lt_of_ne' (ne_of_mem_erase hp)

theorem two_pow_card_primeFactors_le {n : ℕ} (h : n ≠ 0) : 2 ^ #n.primeFactors ≤ n :=
  pow_card_le_of_subset_primeFactors h Subset.rfl fun _ hp => (prime_of_mem_primeFactors hp).two_le

theorem filter_primeFactorsList (n m : ℕ) : n.primeFactorsList.filter (· ≤ m) =
    (List.range (m + 1)).flatMap fun p => List.replicate (n.factorization p) p := by
  have sorted : ((List.range (m + 1)).flatMap fun p => List.replicate (n.factorization p) p).Pairwise (· ≤ ·) :=
    List.pairwise_flatMap.2 ⟨by simp,
      List.pairwise_lt_range.imp fun h => by simp +contextual [List.mem_replicate, h.le]⟩
  refine List.Perm.eq_of_pairwise' (n.primeFactorsList_sorted.pairwise.filter _) sorted
    (List.perm_iff_count.2 fun p => ?_)
  rw [List.count_flatMap, ← List.sum_toFinset _ List.nodup_range]
  by_cases h : p ≤ m
  · simp [List.count_filter, h, List.count_replicate, primeFactorsList_count_eq]
  · simp [List.count_eq_zero.2, h, List.count_replicate]

theorem filter_primeFactorsList_eq_self {n m : ℕ} (h : ∀ p, p.Prime → p ∣ n → p ≤ m) :
    n.primeFactorsList.filter (· ≤ m) = n.primeFactorsList :=
  List.filter_eq_self.2 fun p hp =>
    decide_eq_true (h p (prime_of_mem_primeFactorsList hp) (dvd_of_mem_primeFactorsList hp))

end Nat

open Finset in
theorem padicValNat_eq_card (p n : ℕ) :
    padicValNat p n = if 1 < p ∧ 0 < n then #{k ∈ Ico 1 n.size | p ^ k ∣ n} else 0 := by
  split_ifs with h
  · rw [← Nat.cast_inj (R := ℕ∞), padicValNat_eq_emultiplicity_of_ne_one h.1.ne' h.2.ne']
    refine Nat.emultiplicity_eq_card_pow_dvd h.1.ne' h.2 (Nat.log_lt_of_lt_pow h.2.ne' ?_)
    exact n.lt_size_self.trans_le (Nat.pow_le_pow_left h.1 _)
  · obtain e | e | e : p = 0 ∨ p = 1 ∨ n = 0 := by omega
    all_goals simp [e]

theorem padicValNat_le_size (p n : ℕ) : padicValNat p n ≤ n.size := (padicValNat_le_nat_log n).trans (p.log_le_size n)

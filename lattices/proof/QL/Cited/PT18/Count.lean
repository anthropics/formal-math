/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Size
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.NormNum.Prime
import QL.Num.Logs.Basic
import QL.Comb.Average
import QL.Num.Prime.Factors
import Mathlib.LinearAlgebra.Matrix.Rank
public import QL.Num.ZMod.Crt

/-! # The numbers of solutions and of primes: in place of Lemmas 3 and 4 of [PT18] -/

public section

open Finset

namespace QL.Lagrange

variable {N : ℕ}

/-! ## Points on circles

A point of the circle `x² + y² = a` is rotated by `(1 + t i) / (1 - t i)`, for the slopes `t` with `t² + 1` a unit. -/

/-- The number of slopes. -/
private noncomputable def slopes (R : Type*) [CommRing R] : ℕ := Nat.card {t : R // IsUnit (t ^ 2 + 1)}

private theorem slopes_le {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] {x y : R} (two : IsUnit (2 : R))
    (unit : IsUnit (x ^ 2 + y ^ 2)) : slopes R ≤ #{p : R × R | p.1 ^ 2 + p.2 ^ 2 = x ^ 2 + y ^ 2} := by
  classical
  rw [slopes, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let u (t : R) := Ring.inverse (t ^ 2 + 1)
  have inv {t : R} (ht : IsUnit (t ^ 2 + 1)) : u t * (t ^ 2 + 1) = 1 := Ring.inverse_mul_cancel _ ht
  refine card_le_card_of_injOn (fun t => (u t * ((1 - t ^ 2) * x - 2 * t * y), u t * (2 * t * x + (1 - t ^ 2) * y)))
    (fun t ht => ?_) fun s hs t ht same => ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
    linear_combination (x ^ 2 + y ^ 2) * (u t * (t ^ 2 + 1) + 1) * inv ht
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.mk.injEq] at hs ht same
  have cosine : u s = u t := (two.mul unit).mul_left_cancel
    (by linear_combination x * same.1 + y * same.2 + (x ^ 2 + y ^ 2) * (inv hs - inv ht))
  have sine : u s * s = u t * t := (two.mul unit).mul_left_cancel (by linear_combination x * same.2 - y * same.1)
  exact (IsUnit.of_mul_eq_one _ (inv ht)).mul_left_cancel (cosine ▸ sine)

private theorem le_slopes_prime {p : ℕ} [Fact p.Prime] : 1 - 2 / p ≤ (slopes (ZMod p) / p : ℝ) := by
  have roots : #{t : ZMod p | ¬IsUnit (t ^ 2 + 1)} ≤ 2 := by
    refine le_trans (card_le_card fun t ht => ?_)
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 2 (-1 : ZMod p)))
    simpa [add_eq_zero_iff_eq_neg] using ht
  have all := card_filter_add_card_filter_not (s := univ) fun t : ZMod p => IsUnit (t ^ 2 + 1)
  rw [card_univ, ZMod.card] at all
  rw [slopes, Nat.card_eq_fintype_card, Fintype.card_subtype, sub_le_iff_le_add, ← add_div,
    one_le_div (mod_cast NeZero.pos p)]
  exact_mod_cast all.ge.trans (Nat.add_le_add_left roots _)

/-- The product is least for the numbers `3, 4, …`. -/
private theorem le_prod {S : Finset ℕ} (h : ∀ l ∈ S, 3 ≤ l) :
    2 / ((#S + 1) * (#S + 2)) ≤ ∏ l ∈ S, (1 - 2 / l : ℝ) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert l S max ih =>
    rw [forall_mem_insert] at h
    have large : #S + 3 ≤ l := by
      have := card_le_card fun k hk => mem_Ico.2 ⟨h.2 k hk, max k hk⟩
      rw [Nat.card_Ico] at this
      omega
    have fresh : l ∉ S := fun mem => (max l mem).false
    rw [prod_insert fresh, card_insert_of_notMem fresh]
    calc _ = (1 - 2 / (#S + 3) : ℝ) * (2 / ((#S + 1) * (#S + 2))) := by push_cast; field_simp; ring
      _ ≤ (1 - 2 / l) * (2 / ((#S + 1) * (#S + 2))) := by gcongr; exact_mod_cast large
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih h.2) (by num [h.1])

private theorem three_le (hN : Odd N) : ∀ l ∈ N.primeFactors, 3 ≤ l := fun _ hl =>
  (Nat.prime_of_mem_primeFactors hl).two_le.lt_of_ne' fun two =>
    hN.not_two_dvd_nat (two ▸ Nat.dvd_of_mem_primeFactors hl)

/-- By the Chinese remainder theorem, the share of the slopes is the product of the shares modulo the prime factors. -/
private theorem le_slopes [NeZero N] (hN : Odd N) :
    ∏ l ∈ N.primeFactors, (1 - 2 / l : ℝ) ≤ slopes (ZMod N) / N := by
  let f : ZMod N →+* ∀ p : N.primeFactors, ZMod p := RingHom.pi redPrime
  have share := AddMonoidHom.card_preimage_div (K := ℝ) (f := f.toAddMonoidHom)
    (fun y => (exists_redPrime_eq y).imp fun _ => funext) {y | ∀ p, IsUnit (y p ^ 2 + 1)}
  have units (t : ZMod N) : IsUnit (t ^ 2 + 1) ↔ t ∈ f.toAddMonoidHom ⁻¹' {y | ∀ p, IsUnit (y p ^ 2 + 1)} :=
    ⟨fun h p => by simpa [f] using h.map (redPrime p), fun h => isUnit_of_redPrime _ fun p => by simpa [f] using h p⟩
  have split : Nat.card {y : ∀ p : N.primeFactors, ZMod p | ∀ p, IsUnit (y p ^ 2 + 1)} =
      ∏ p : N.primeFactors, slopes (ZMod p) :=
    (Nat.card_congr (Equiv.subtypePiEquivPi (p := fun (p : N.primeFactors) (t : ZMod p) => IsUnit (t ^ 2 + 1)))).trans
      Nat.card_pi
  rw [← Nat.card_congr (Equiv.subtypeEquivRight units), split, Nat.card_pi, Nat.cast_prod, Nat.cast_prod,
    ← prod_div_distrib] at share
  simp only [Nat.card_zmod] at share
  rw [slopes, share, ← prod_coe_sort]
  exact prod_le_prod₀ (fun p _ => by num [three_le hN p p.2]) fun p _ => le_slopes_prime

/-- A unit is a sum of two squares: by Dirichlet's theorem it is the class of a prime `≡ 1 mod 4`. -/
private theorem exists_sq_add_sq [NeZero N] (hN : Odd N) {a : ZMod N} (ha : IsUnit a) : ∃ x y, x ^ 2 + y ^ 2 = a := by
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective a
  have coprime : (4 : ℕ).Coprime N := (Nat.coprime_two_left.2 hN).pow_left 2
  obtain ⟨k, one, same⟩ := Nat.chineseRemainder coprime 1 a
  obtain ⟨q, -, prime, hq⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * N) (a := k) (by simp [NeZero.ne])
    (.mul_right (by simp [Nat.Coprime, one.gcd_eq]) (same.gcd_eq.trans ((ZMod.isUnit_iff_coprime ..).1 ha)))
  have := Fact.mk prime
  obtain ⟨x, y, rfl⟩ := Nat.Prime.sq_add_sq (p := q) (by rw [(hq.of_mul_right N).trans one]; decide)
  exact ⟨x, y, mod_cast (ZMod.natCast_eq_natCast_iff ..).2 ((hq.of_mul_left 4).trans same)⟩

/-- In place of [PT18], Lemma 3: many points on the circle `x² + y² = a`. -/
theorem le_card_circle [NeZero N] (hN : Odd N) {a : ZMod N} (ha : IsUnit a) :
    N ≤ N.size ^ 2 * #{p : ZMod N × ZMod N | p.1 ^ 2 + p.2 ^ 2 = a} := by
  obtain ⟨x, y, rfl⟩ := exists_sq_add_sq hN ha
  have points := slopes_le ((ZMod.isUnit_iff_coprime 2 N).2 (Nat.coprime_two_left.2 hN)) ha
  have factors : #N.primeFactors + 1 ≤ N.size := Nat.lt_size.2 (Nat.two_pow_card_primeFactors_le (NeZero.ne N))
  have many := (le_prod (three_le hN)).trans (le_slopes hN)
  rw [div_le_div_iff₀ (by positivity) (mod_cast NeZero.pos N), mul_comm 2] at many
  norm_cast at many
  grw [← points]
  refine Nat.le_of_mul_le_mul_right (many.trans ?_) two_pos
  calc _ ≤ slopes (ZMod N) * (N.size * (N.size * 2)) := by gcongr; omega
    _ = _ := by ring

/-- Euler's criterion: half of the residues give a square root of `-1`. -/
theorem le_card_root {p : ℕ} (hp : p.Prime) (mod : p % 4 = 1) :
    p / 2 ≤ #{t ∈ range p | p ∣ (t ^ (p / 4) % p) ^ 2 + 1} := by
  have : Fact p.Prime := ⟨hp⟩
  have two_le : 2 ≤ p := hp.two_le
  have squares : #{t : ZMod p | t ^ (p / 2) = 1} ≤ p / 2 := by
    refine le_trans (card_le_card fun t ht => ?_)
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots (p / 2) (1 : ZMod p)))
    simpa [Polynomial.mem_nthRoots (show 0 < p / 2 by omega)] using ht
  have nonsquares : #{t : ZMod p | t ^ (p / 2) = -1} ≤ #{t ∈ range p | p ∣ (t ^ (p / 4) % p) ^ 2 + 1} := by
    refine card_le_card_of_injOn ZMod.val (fun t ht => ?_) (ZMod.val_injective p).injOn
    replace ht : t ^ (p / 2) = -1 := by simpa using ht
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq, ZMod.val_lt, true_and, ← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val, ← pow_mul, show p / 4 * 2 = p / 2 by omega, ht,
      neg_add_cancel]
  have euler :
      (univ : Finset (ZMod p)) ⊆ insert 0 (univ.filter (· ^ (p / 2) = 1) ∪ univ.filter (· ^ (p / 2) = -1)) := by
    intro t _
    by_cases zero : t = 0
    · simp [zero]
    · simpa [zero] using ZMod.pow_div_two_eq_neg_one_or_one p zero
  have all : p ≤ #{t : ZMod p | t ^ (p / 2) = 1} + #{t : ZMod p | t ^ (p / 2) = -1} + 1 := by
    grw [← card_union_le, ← card_insert_le, ← card_le_card euler, card_univ, ZMod.card]
  omega

/-! ## Primes congruent to 1 modulo 4

For `χ = χ₄` and `g M = ∑_{m ≤ M} χ m`, `∑_{n ≤ N} χ n log n = ∑_{d ≤ N} χ d Λ d g (N / d)`. Chebyshev's bounds do the
rest. -/

section
open Real Chebyshev
open ArithmeticFunction hiding log

/-- The nontrivial character modulo 4. -/
private noncomputable def chi : ArithmeticFunction ℝ := ⟨fun n => ZMod.χ₄ n, by simp⟩

private theorem chi_apply (n : ℕ) : chi n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  simp only [chi, coe_mk, ZMod.χ₄_nat_eq_if_mod_four]
  norm_cast

private theorem chi_mul (a b : ℕ) : chi (a * b) = chi a * chi b := by
  simp only [chi, coe_mk, Nat.cast_mul, map_mul, Int.cast_mul]

private theorem sum_chi (M : ℕ) : ∑ m ∈ Ioc 0 M, chi m = if M % 4 = 1 ∨ M % 4 = 2 then 1 else 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), ih, chi_apply]
    split_ifs <;> first | omega | norm_num

private theorem neg_log_le_sum_chi_mul_log (j : ℕ) : -log (4 * j + 1) ≤ ∑ n ∈ Ioc 0 (4 * j), chi n * log n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have values : chi (4 * j + 1) = 1 ∧ chi (4 * j + 2) = 0 ∧ chi (4 * j + 3) = -1 ∧ chi (4 * j + 4) = 0 := by
      simp [chi_apply, Nat.add_mod, Nat.mul_mod]
    have log_le : log (4 * j + 2 + 1) ≤ log (4 * (j + 1) + 1) := log_le_log (by positivity) (by linarith)
    simp only [mul_add_one 4 j, sum_Ioc_succ_top (Nat.zero_le _), values]
    push_cast
    linarith

private theorem sum_chi_mul_log (N : ℕ) :
    ∑ n ∈ Ioc 0 N, chi n * log n = ∑ d ∈ Ioc 0 N, chi d * Λ d * ∑ m ∈ Ioc 0 (N / d), chi m := by
  simp only [← pmul_apply (f := chi) (g := Λ), ← sum_Ioc_mul_eq_sum_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← vonMangoldt_sum, mul_apply, mul_sum, ← Nat.sum_divisorsAntidiagonal fun d _ => chi n * Λ d]
  refine sum_congr rfl fun x hx => ?_
  rw [← (Nat.mem_divisorsAntidiagonal.1 hx).1, chi_mul, pmul_apply, mul_right_comm]

/-- The primes `≡ 3 mod 4` in `(N / 3, N]` contribute `-log d`; every other term is at most `Λ d`. -/
private theorem term_le {d : ℕ} (hN : 6 ≤ N) (hd : d ∈ Ioc 0 N) : chi d * Λ d * ∑ m ∈ Ioc 0 (N / d), chi m ≤
    2 * (if d.Prime ∧ d % 4 = 1 then log N else 0) + (if ¬d.Prime then Λ d else 0)
      - (if d.Prime then log d else 0) + (if d.Prime ∧ d ≤ N / 3 then log d else 0) := by
  obtain ⟨pos, le⟩ := mem_Ioc.1 hd
  have nonneg : 0 ≤ Λ d := vonMangoldt_nonneg
  rw [sum_chi, chi_apply]
  by_cases prime : d.Prime
  · rw [vonMangoldt_apply_prime prime] at nonneg ⊢
    have log_le : log d ≤ log N := log_le_log (mod_cast pos) (mod_cast le)
    by_cases small : d ≤ N / 3
    · simp only [prime, small, true_and, not_true, ite_true, ite_false]
      split_ifs <;> first | omega | linarith
    · have quot_pos : 0 < N / d := Nat.div_pos le pos
      have quot_lt : N / d < 3 := (Nat.div_lt_iff_lt_mul pos).2 (by omega)
      have odd : d % 2 = 1 := prime.eq_two_or_odd.resolve_left (by omega)
      simp only [prime, small, true_and, not_true, ite_true, ite_false]
      split_ifs <;> first | omega | linarith
  · simp only [prime, false_and, not_false_iff, ite_true, ite_false]
    split_ifs <;> linarith

private theorem mul_log_two_le {j : ℕ} (hN : 6 ≤ N) (hj : N = 4 * j) : N * log 2 / 3 ≤
    2 * (#{p ∈ Ioc 0 N | p.Prime ∧ p % 4 = 1} * log N) + 2 * log (N + 1) + 4 * √N * log N := by
  have third : {p ∈ Ioc 0 N | p.Prime ∧ p ≤ N / 3} = {p ∈ Ioc 0 (N / 3) | p.Prime} := by
    ext p
    simp only [mem_filter, mem_Ioc]
    grind
  have sums : -log (N + 1) ≤ 2 * (#{p ∈ Ioc 0 N | p.Prime ∧ p % 4 = 1} * log N) + (ψ N - θ N) - θ N + θ (N / 3 : ℕ) :=
    calc -log (N + 1) ≤ ∑ n ∈ Ioc 0 N, chi n * log n := by simpa [hj] using neg_log_le_sum_chi_mul_log j
      _ ≤ _ := (sum_chi_mul_log N).trans_le (sum_le_sum fun d => term_le hN)
      _ = _ := by
        simp only [psi_sub_theta_eq_sum_not_prime, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_filter, third]
        simp [theta]
  have theta_third : θ (N / 3 : ℕ) ≤ 2 * log 2 * (N / 3) := by
    grw [theta_le_log4_mul_x (by positivity), log_four_eq, Nat.cast_div_le, Nat.cast_ofNat]
  linarith [psi_sub_theta_le (x := N) (mod_cast by omega), theta_ge N]

private theorem sq_le_two_pow {k : ℕ} (hk : 20 ≤ k) : (48 * k) ^ 2 ≤ 2 ^ k :=
  (mul_pow ..).trans_le (Nat.mul_pow_le_pow_of_base hk)

/-- There are at least `2 ^ k / (12 k)` primes `≡ 1 mod 4` up to `2 ^ k`. -/
private theorem two_pow_le_mul_card_primes {k : ℕ} (hk : 20 ≤ k) :
    2 ^ k ≤ 12 * k * #{p ∈ Ioc 0 (2 ^ k) | p.Prime ∧ p % 4 = 1} := by
  obtain ⟨j, hj⟩ : 4 ∣ 2 ^ k := pow_dvd_pow 2 (show 2 ≤ k by omega)
  have chebyshev := mul_log_two_le (le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hk)) hj
  generalize #_ = c at chebyshev ⊢
  have log_le : log (2 ^ k + 1) ≤ (k + 1) * log 2 := by logs
  have without_log : (2 : ℝ) ^ k / 3 ≤ 2 * (c * k) + 2 * (k + 1) + 4 * √(2 ^ k) * k := by logs
  have sqrt_term : 48 * k * √(2 ^ k) ≤ (2 : ℝ) ^ k := by logs [sq_le_two_pow hk]
  have linear_term : 24 * (k + 1) ≤ 2 ^ k := le_trans (by nlinarith) (sq_le_two_pow hk)
  logs

end

/-- Below `2 ^ 20` one of `5, 13, 17, 29, 37` will do. -/
private theorem exists_prime_not_dvd (hN : 20 < N) (lt : N < 2 ^ 20) : ∃ p < N, p.Prime ∧ p % 4 = 1 ∧ ¬p ∣ N := by
  by_contra! dvd
  have prod_le (S : Finset ℕ) (h : ∀ p ∈ S, p < N ∧ p.Prime ∧ p % 4 = 1) : ∏ p ∈ S, p ≤ N := by
    refine Nat.le_of_dvd (by omega) (prod_primes_dvd N (fun p hp => ?_) fun p hp => ?_) <;>
      obtain ⟨lt, prime, mod⟩ := h p hp
    exacts [prime.prime, dvd p lt prime mod]
  have three : 1105 ≤ N := prod_le {5, 13, 17} (by norm_num; omega)
  have five : 1185665 ≤ N := prod_le {5, 13, 17, 29, 37} (by norm_num; omega)
  omega

/-- In place of [PT18], Lemma 4: the primes `≡ 1 mod 4` below `N` that do not divide `N`. -/
theorem le_card_primes (hN : 20 < N) :
    N ≤ 2 ^ 16 * N.size * #{p ∈ range N | p.Prime ∧ p % 4 = 1 ∧ ¬p ∣ N} := by
  set P := {p ∈ range N | p.Prime ∧ p % 4 = 1 ∧ ¬p ∣ N}
  obtain ⟨k, hk⟩ : ∃ k, N.size = k + 1 := Nat.exists_eq_add_one.2 (Nat.size_pos.2 (by omega))
  have lt : N < 2 ^ (k + 1) := Nat.size_le.1 hk.le
  rw [hk]
  by_cases small : k < 20
  · obtain ⟨p, lt, hp⟩ := exists_prime_not_dvd hN (lt.trans_le (Nat.pow_le_pow_right two_pos small))
    have card_pos : 0 < #P := card_pos.2 ⟨p, mem_filter.2 ⟨mem_range.2 lt, hp⟩⟩
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ card_pos)
    interval_cases k <;> omega
  have le : 2 ^ k ≤ N := Nat.lt_size.1 (by omega)
  have factors : #N.primeFactors ≤ k :=
    Nat.le_of_lt_succ ((Nat.lt_size.2 (Nat.two_pow_card_primeFactors_le (by omega))).trans_eq hk)
  have cover : {p ∈ Ioc 0 (2 ^ k) | p.Prime ∧ p % 4 = 1} ⊆ P ∪ N.primeFactors := fun p hp => by
    simp only [P, mem_union, mem_filter, mem_range, mem_Ioc, Nat.mem_primeFactors] at hp ⊢
    by_cases p ∣ N <;> grind
  have many : 2 ^ k ≤ 12 * k * (#P + k) := by
    grw [two_pow_le_mul_card_primes (not_lt.1 small), card_le_card cover, card_union_le, factors]
  have half : 24 * k ^ 2 ≤ 2 ^ k := le_trans (by nlinarith) (sq_le_two_pow (not_lt.1 small))
  calc N ≤ 2 * 2 ^ k := by omega
    _ ≤ 48 * k * #P := by linarith
    _ ≤ 2 ^ 16 * (k + 1) * #P := by gcongr <;> omega

end QL.Lagrange

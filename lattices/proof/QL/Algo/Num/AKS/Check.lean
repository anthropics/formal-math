/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Prime
public import QL.Text.Alg.Course.Meets
public import QL.Run.Short.Lists
import QL.Data.Algebra.Polynomial
import QL.Data.Number.Root
import QL.Data.Arith.Primes
import QL.Algo.Num.AKS.Introspective
import QL.Close.Format.Marks
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import QL.Run.Inside.Det
import QL.Num.Logs.Basic
import QL.Comb.List.Split

/-! # The primality test of Agrawal, Kayal and Saxena

The algorithm of AKS04 (PRIMES is in P, Section 4), with `log n` read as the rational number `logUp n`,
and its running time (Theorem 5.1, without the exponent). -/

public section

namespace QL.AKS

open Finset

variable {n r : ℕ}

/-! ## The number that stands for `log n` -/

theorem logUp_le_size (n : ℕ) : logUp n ≤ n.size := by
  rcases n.eq_zero_or_pos with rfl | pos
  · simp [logUp]
  have digits : (n ^ n.size ^ 3).size ≤ n.size * n.size ^ 3 := Nat.size_le.2
    (pow_mul 2 _ _ ▸ Nat.pow_lt_pow_left n.lt_size_self (pow_pos (Nat.size_pos.2 pos) 3).ne')
  logs [logUp]

theorem logUp_pow_le (n k : ℕ) : logUp n ^ k ≤ n.size ^ k :=
  pow_le_pow_left₀ (by unfold logUp; positivity) (logUp_le_size n) k

/-- `log n < logUp n ≤ log n + 1 / (size n)³` -/
theorem logUp_mem (pos : 0 < n) : (logUp n : ℝ) ∈ Set.Ioc (Real.logb 2 n) (Real.logb 2 n + 1 / n.size ^ 3) := by
  have size_pos := Nat.size_pos.2 pos
  have power : Real.logb 2 (n ^ n.size ^ 3 : ℕ) = Real.logb 2 n * n.size ^ 3 := by logs
  have lower : Real.logb 2 (n ^ n.size ^ 3 : ℕ) < (n ^ n.size ^ 3).size := by logs [(n ^ n.size ^ 3).lt_size_self]
  constructor <;> logs [logUp, (Real.size_bounds (n ^ n.size ^ 3)).2]

theorem le_two_rpow_logUp (pos : 0 < n) : n ≤ (2 : ℝ) ^ (logUp n : ℝ) :=
  (Real.logb_le_iff_le_rpow one_lt_two (mod_cast pos)).1 (logUp_mem pos).1.le

theorem floor_mul_logUp_sq_le (a n : ℕ) : ⌊a * logUp n ^ 2⌋₊ ≤ a * n.size ^ 2 :=
  Nat.floor_le_of_le (mod_cast mul_le_mul_of_nonneg_left (logUp_pow_le n 2) a.cast_nonneg)

theorem ceil_logUp_pow_le (n : ℕ) : ⌈logUp n ^ 5⌉₊ ≤ n.size ^ 5 := Nat.ceil_le.2 (mod_cast logUp_pow_le n 5)

/-! ## The modulus -/

/-- The order of `n` modulo `r` is defined and larger than `log² n`. -/
@[expose] def LargeOrder (n r : ℕ) : Prop := n.Coprime r ∧ ∀ k < ⌊logUp n ^ 2⌋₊, ¬n ^ (k + 1) ≡ 1 [MOD r]

private theorem iterate_mul_mod (k : ℕ) : (· * n % r)^[k] (n % r) = n ^ (k + 1) % r := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, Nat.mod_mul_mod, ← pow_succ]

/-- The test of step 2. -/
private theorem largeOrder_iff : LargeOrder n r ↔ n.Coprime r ∧ 1 % r ∉ residues n r ⌊logUp n ^ 2⌋₊ := by
  simp [LargeOrder, residues, ← List.range_map_iterate, iterate_mul_mod, Nat.ModEq]

/-- Proof of AKS04 Lemma 4.3: if no `r ≤ B` has the property, every prime power up to `B < 2 ^ e` divides the
product. -/
private theorem lcmUpto_dvd (h : 1 < n) {B K e : ℕ} (hB : B ≠ 0) (he : B < 2 ^ e)
    (H : ∀ r ≤ B, n.Coprime r → ∃ k < K, n ^ (k + 1) ≡ 1 [MOD r]) :
    Nat.lcmUpto B ∣ n ^ e * ∏ k ∈ range K, (n ^ (k + 1) - 1) := by
  rw [Nat.lcmUpto_eq_prod_pow_log]
  refine prod_dvd_of_isRelPrime (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.1 <|
    Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq) ne) fun p hp => ?_
  have hp := Nat.prime_of_mem_primesLE hp
  by_cases hd : p ∣ n
  · have log_lt : p.log B < e := Nat.log_lt_of_lt_pow hB (he.trans_le (Nat.pow_le_pow_left hp.two_le _))
    exact ((pow_dvd_pow_of_dvd hd _).trans (pow_dvd_pow _ log_lt.le)).mul_right _
  obtain ⟨k, hk, hm⟩ := H _ (Nat.pow_log_le_self p hB) ((hp.coprime_iff_not_dvd.2 hd).symm.pow_right _)
  exact (((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).1 hm.symm).trans
    (dvd_prod_of_mem (fun k => n ^ (k + 1) - 1) (mem_range.2 hk))).mul_left _

/-- Proof of AKS04 Lemma 4.3: the product is at least the least common multiple of the first `B` numbers. -/
private theorem le_exponent (h : 1 < n) {L : ℝ} (hL : n ≤ (2 : ℝ) ^ L) {B K e : ℕ} (hB : B ≠ 0) (he : B < 2 ^ e)
    (H : ∀ r ≤ B, n.Coprime r → ∃ k < K, n ^ (k + 1) ≡ 1 [MOD r]) : B ≤ e + L * (e + K * (K + 1) / 2) := by
  have pos : 0 < n ^ e * ∏ k ∈ range K, (n ^ (k + 1) - 1) :=
    Nat.mul_pos (by positivity) (prod_pos fun k _ => Nat.sub_pos_of_lt (Nat.one_lt_pow k.succ_ne_zero h))
  have sum : ((∑ k ∈ range K, (k + 1) : ℕ) : ℝ) = K * (K + 1) / 2 := by
    rw [eq_div_iff two_ne_zero, mul_comm (K : ℝ)]
    exact_mod_cast (congrArg (· * 2) (sum_range_succ' id K)).symm.trans (sum_range_id_mul_two (K + 1))
  have product : 2 ^ B ≤ 2 ^ e * n ^ (e + ∑ k ∈ range K, (k + 1)) :=
    calc 2 ^ B ≤ (B + 1) * Nat.lcmUpto B := Chebyshev.two_pow_le_mul_lcmUpto _
      _ ≤ 2 ^ e * (n ^ e * ∏ k ∈ range K, (n ^ (k + 1) - 1)) :=
        Nat.mul_le_mul he (Nat.le_of_dvd pos (lcmUpto_dvd h hB he H))
      _ ≤ 2 ^ e * (n ^ e * ∏ k ∈ range K, n ^ (k + 1)) := by gcongr; exact Nat.sub_le ..
      _ = 2 ^ e * n ^ (e + ∑ k ∈ range K, (k + 1)) := by rw [prod_pow_eq_pow_sum, ← pow_add]
  rw [← sum]
  generalize ∑ k ∈ range K, (k + 1) = S at product
  logs [product, hL]

/-- AKS04 Lemma 4.3. -/
theorem exists_largeOrder_le (h : 1 < n) : ∃ r ≤ max 3 ⌈logUp n ^ 5⌉₊, LargeOrder n r := by
  rcases lt_or_ge n 8 with small | large
  · refine ⟨[3, 5, 11, 7, 11, 11].getD (n - 2) 0, ?_⟩
    unfold LargeOrder
    interval_cases n <;> decide +kernel
  by_contra! H
  have size_le : 4 ≤ n.size := Nat.lt_size.2 large
  have digits : ⌈logUp n ^ 5⌉₊ < 2 ^ (5 * n.size) := (ceil_logUp_pow_le n).trans_lt (by logs)
  have size_lt : (n.size : ℝ) - 1 < logUp n :=
    (sub_le_iff_le_add.2 ((Real.size_bounds n).2)).trans_lt (logUp_mem (by omega)).1
  have three_lt : (3 : ℝ) < logUp n := size_lt.trans_le' (le_sub_iff_add_le.2 (mod_cast size_le))
  have le_ceil : (logUp n : ℝ) ^ 5 ≤ ⌈logUp n ^ 5⌉₊ := mod_cast Nat.le_ceil (logUp n ^ 5)
  have floor_le : (⌊logUp n ^ 2⌋₊ : ℝ) ≤ logUp n ^ 2 := mod_cast Nat.floor_le (sq_nonneg (logUp n))
  have exponent := le_exponent h (le_two_rpow_logUp (by omega)) (K := ⌊logUp n ^ 2⌋₊)
    (fun zero => by rw [zero, Nat.cast_zero] at le_ceil; exact le_ceil.not_gt (by positivity)) digits
    fun r hr cop => by simpa using not_and.1 (H r (hr.trans (le_max_right ..))) cop
  push_cast at exponent
  generalize (logUp n : ℝ) = L at *
  have bound : L ^ 5 ≤ 5 * (L + 1) + L * (5 * (L + 1) + L ^ 2 * (L ^ 2 + 1) / 2) := by
    refine le_ceil.trans (exponent.trans ?_)
    gcongr <;> linarith
  obtain ⟨x, x_pos, rfl⟩ : ∃ x > 0, L = 3 + x := ⟨L - 3, by linarith, by ring⟩
  refine bound.not_gt (sub_pos.1 ?_)
  ring_nf
  positivity

/-- The smallest `r` with `o_r(n) > log² n`. -/
@[expose] noncomputable def modulus (n : ℕ) : ℕ := sInf {r | LargeOrder n r}

theorem largeOrder_modulus {n : ℕ} (h : 1 < n) : LargeOrder n (modulus n) :=
  Nat.sInf_mem ((exists_largeOrder_le h).imp fun _ => And.right)

theorem modulus_le (h : 1 < n) : modulus n ≤ n.size ^ 5 := by
  obtain ⟨r, le, ord⟩ := exists_largeOrder_le h
  have two_le : 2 ≤ n.size := Nat.lt_size.2 h
  exact (Nat.sInf_le ord).trans (le.trans (max_le (by logs) (ceil_logUp_pow_le n)))

/-- CONSISTENCY: with `logUp n` in place of `log n`, the bounds in steps 2 and 5 grow by less than 1. -/
theorem logUp_close (h : 1 < n) : (logUp n : ℝ) ^ 2 < Real.logb 2 n ^ 2 + 1 ∧
    √(modulus n).totient * (logUp n : ℝ) < √(modulus n).totient * Real.logb 2 n + 1 := by
  obtain ⟨lower, upper⟩ := logUp_mem (one_pos.trans h)
  have two_le : 2 ≤ n.size := Nat.lt_size.2 h
  have root_lt : √(modulus n).totient < n.size ^ 3 := by logs [(Nat.totient_le _).trans (modulus_le h)]
  have gap (x : ℝ) (nonneg : 0 ≤ x) (lt : x < n.size ^ 3) : x * (logUp n - Real.logb 2 n) < 1 :=
    calc x * (logUp n - Real.logb 2 n) ≤ x * (1 / n.size ^ 3) := by gcongr; linarith
      _ < 1 := by logs
  have log_nonneg : 0 ≤ Real.logb 2 n := by logs
  have sum_lt : logUp n + Real.logb 2 n < n.size ^ 3 := by logs [logUp_le_size n, 2 * n.size < n.size ^ 3]
  exact ⟨by linarith [gap _ (by linarith) sum_lt], by linarith [gap _ (Real.sqrt_nonneg _) root_lt]⟩

theorem LargeOrder.ne_zero {n r : ℕ} (h : 1 < n) (ord : LargeOrder n r) : r ≠ 0 := by
  rintro rfl
  exact h.ne' (by simpa using ord.1)

theorem one_lt_of_not_isPower {n : ℕ} (h : ¬IsPower n) : 1 < n :=
  not_le.1 fun le => h ⟨n, 2, one_lt_two, by interval_cases n <;> rfl⟩

/-- The exponent is smaller than the number of digits, and the base is a root. -/
theorem isPower_iff {n : ℕ} : IsPower n ↔ n ≤ 1 ∨ ∃ b < n.size, 1 < b ∧ b.nthRoot n ^ b = n := by
  refine ⟨fun ⟨a, b, hb, e⟩ => (le_or_gt n 1).imp_right fun h => ?_, ?_⟩
  · subst e
    exact ⟨b, Nat.lt_size.2 (Nat.pow_le_pow_left ((Nat.one_lt_pow_iff (by omega)).1 h) _), hb, by
      rw [Nat.nthRoot_pow (by omega)]⟩
  · rintro (le | ⟨b, -, hb, e⟩)
    exacts [by_contra fun h => (one_lt_of_not_isPower h).not_ge le, ⟨_, b, hb, e.symm⟩]

open Polynomial

/-- The condition of step 3: `1 < (a, n) < n` for some `a ≤ r`. -/
@[expose] def SmallFactor (n r : ℕ) : Prop := ∃ a < r + 1, 1 < a.gcd n ∧ a.gcd n < n

/-- The congruence of step 5: `(X + a) ^ n = X ^ n + a` modulo `(X ^ r - 1, n)`. -/
abbrev Passes (n r a : ℕ) : Prop := Congr n r a ((X + C (a : ZMod n)) ^ n)

/-- AKS04 Lemma 4.2: a prime passes the tests. -/
theorem tests_of_prime (hp : n.Prime) : ¬IsPower n ∧ ¬SmallFactor n r ∧ ∀ a, Passes n r a := by
  have : Fact n.Prime := ⟨hp⟩
  refine ⟨?_, ?_, fun a => ?_⟩
  · rintro ⟨a, b, hb, rfl⟩
    exact Nat.Prime.not_prime_pow hb hp
  · rintro ⟨a, -, h₁, h₂⟩
    rcases (Nat.dvd_prime hp).1 (a.gcd_dvd_right n) with e | e <;> omega
  · rw [Passes, Congr, add_pow_char, ← C_pow, ZMod.pow_card, sub_self]
    exact dvd_zero _

/-- AKS04 Lemma 4.9: a number that passes the tests is prime. -/
theorem prime_of_tests (power : ¬IsPower n) (ord : LargeOrder n r) (factor : ¬SmallFactor n r)
    (congr : n ≤ r ∨ ∀ a < trials (logUp n) r, Passes n r (a + 1)) : n.Prime := by
  have h := one_lt_of_not_isPower power
  have : Fact (1 < n) := ⟨h⟩
  have r0 := ord.ne_zero h
  have hp := Nat.minFac_prime h.ne'
  by_contra hn
  have lt := (Nat.not_prime_iff_minFac_lt h).1 hn
  have hr : r < n.minFac := lt_of_not_ge fun le =>
    factor ⟨n.minFac, by omega, by rw [Nat.gcd_eq_left n.minFac_dvd]; exact ⟨hp.one_lt, lt⟩⟩
  replace congr := congr.resolve_left (by omega)
  obtain ⟨q, e⟩ := exists_eq_mul_left_of_dvd n.minFac_dvd
  generalize n.minFac = p at *
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (r : ZMod p) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt r0.pos hr⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure (ZMod p)) r
  have floor (a : ℕ) : ⌊a * (logUp n : ℝ) ^ 2⌋₊ = ⌊a * logUp n ^ 2⌋₊ := by
    rw [← Int.floor_toNat, ← Int.floor_toNat, ← Rat.floor_cast (α := ℝ)]
    norm_cast
  have floor_sq : ⌊(logUp n : ℝ) ^ 2⌋₊ = ⌊logUp n ^ 2⌋₊ := by simpa using floor 1
  obtain ⟨k, rfl⟩ := eq_pow_of_introspective (q := q) (L := logUp n) hζ r0.pos hr (by nlinarith) (e ▸ ord.1)
    (e ▸ le_two_rpow_logUp (by omega)) (e ▸ floor_sq ▸ ord.2) fun a ha x hx => by
      rcases a with _ | a
      · simp
      obtain ⟨c, hc⟩ := congr a (floor r.totient ▸ ha :)
      have := congrArg (eval₂ (ZMod.castHom ⟨q, e.trans (mul_comm ..)⟩ (AlgebraicClosure (ZMod p))) x) hc
      simpa [eval₂_pow, hx, sub_eq_zero, ← e] using this
  rcases k with _ | k
  · simp [e] at lt
  · exact power ⟨p, k + 2, by omega, e.trans (pow_succ ..).symm⟩

open Alg

variable {S : Interface} {ans : AllowedAnswers S} {ok : S.Query → Prop}

private theorem lt_modulus (h : 1 < n) (le : r ≤ modulus n) (small : ¬LargeOrder n r) : r < modulus n :=
  le.lt_of_ne fun e => small (e ▸ largeOrder_modulus h)

/-- Step 2 finds the smallest `r`. -/
private theorem meets_search (h : 1 < n) : Meets ans ok (search n (logUp n)) 0 (n.size ^ 5) (· = modulus n) := by
  have pos : 1 ≤ modulus n := ((largeOrder_modulus h).ne_zero h).pos
  refine .step_bind ((Meets.loop_measure (c := 0) (e := 0) (· ≤ modulus n) (modulus n - ·) pos fun r le => ?_).le
    (mul_zero _).le (((mul_one _).trans (Nat.sub_add_cancel pos)).trans_le (modulus_le h)))
  refine .step_bind (.step_bind (.pure ?_))
  split_ifs with large <;> rw [decide_eq_true_iff, ← largeOrder_iff] at large
  · exact le.antisymm (Nat.sInf_le large)
  · have lt := lt_modulus h le large
    exact ⟨lt, by omega⟩

/-- Step 3 ends early if and only if it meets a factor. -/
private theorem meets_divisors : Meets ans ok (divisors n r) 0 (r + 1) fun o => o.isRight = true ↔ SmallFactor n r := by
  refine (Meets.forEachUntil (l := .range' 1 r) (c := 0) (e := 0) (P := fun _ => SmallFactor n r)
    (fun u _ => ∀ a ∈ u, ¬(1 < a.gcd n ∧ a.gcd n < n)) (by simp) fun u a v _ e h => ?_).mono
    (mul_zero _).le (by simp) ?_
  · refine .step_bind (.pure ?_)
    have le : a < r + 1 := by simpa [add_comm] using (List.mem_range'_1.1 (show a ∈ List.range' 1 r by simp [e])).2
    split_ifs with c
    · exact ⟨a, le, c⟩
    · exact List.forall_mem_append.2 ⟨h, List.forall_mem_singleton.2 c⟩
  · rintro (_ | _) h
    · refine iff_of_false nofun fun ⟨a, le, c⟩ => h a (List.mem_range'_1.2 ⟨?_, by omega⟩) c
      rcases a with _ | a
      · simp at c
      · omega
    · exact iff_of_true rfl h

/-- After the digits above the place `j` the state is the power with these digits as exponent. -/
private theorem meets_power {a : ℕ} : Meets ans ok (power n r a) 0 (n.size + 1) fun y =>
    AdjoinRoot.mk (X ^ r - 1) y = AdjoinRoot.mk (X ^ r - 1) ((X + C (a : ZMod n)) ^ n) := by
  have start : n >>> n.size = 0 := by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt n.lt_size_self]
  refine (Meets.forEach (c := 0) (e := 0) (fun u y => AdjoinRoot.mk (X ^ r - 1) y =
    AdjoinRoot.mk (X ^ r - 1) ((X + C (a : ZMod n)) ^ (n >>> (n.size - u.length)))) (by simp [start])
    fun u j v y e h => .step ?_).mono (mul_zero _).le (by simp) (by simp)
  have place : j + u.length + 1 = n.size := List.reverse_range_eq_append_cons e
  have digit : n >>> j = n >>> (j + 1) + n >>> (j + 1) + (n.testBit j).toNat := by
    rw [Nat.toNat_testBit, Nat.shiftRight_succ, Nat.shiftRight_eq_div_pow]
    omega
  rw [show n.size - u.length = j + 1 by omega] at h
  rw [AdjoinRoot.mk_modByMonic, map_mul, map_mul, h, show n.size - (u ++ [j]).length = j by simp; omega, digit, pow_add,
    pow_add, map_mul, map_mul]
  cases n.testBit j <;> simp

/-- Step 5 runs to its end if and only if all congruences hold. -/
private theorem meets_trials {l : List ℕ} : Meets ans ok (forEachUntil l () fun a _ => trial n r a) 0
    (l.length * (n.size + 2) + 1) fun o => o.isLeft = true ↔ ∀ a ∈ l, Passes n r a := by
  refine (Meets.forEachUntil (f := fun a _ => trial n r a) (c := 0 + 0) (e := n.size + 1 + 0)
    (P := fun _ => ∃ a ∈ l, ¬Passes n r a) (fun u _ => ∀ a ∈ u, Passes n r a) (by simp)
    fun u a v _ e h => meets_power.bind fun y hy => .step_bind (.pure ?_)).mono (mul_zero _).le le_rfl ?_
  · have same : Congr n r a y ↔ Passes n r a := by simp only [Congr, ← AdjoinRoot.mk_eq_mk, hy]
    by_cases c : Passes n r a
    · simpa [same, c, or_imp, forall_and] using h
    · simpa [same, c] using ⟨a, by simp [e], c⟩
  · rintro (_ | _) h <;> simpa using h

/-- A bound for the number of rounds. -/
@[expose] def rounds (n : ℕ) : ℕ := n.size ^ 5 + (n.size ^ 5 + 1 + (n.size ^ 5 * n.size ^ 2 * (n.size + 2) + 1))

theorem trials_le (h : 1 < n) : trials (logUp n) (modulus n) ≤ n.size ^ 5 * n.size ^ 2 :=
  (Nat.sqrt_le_self _).trans ((floor_mul_logUp_sq_le ..).trans
    (Nat.mul_le_mul_right _ ((Nat.totient_le _).trans (modulus_le h))))

/-- AKS04 Theorem 4.1: the algorithm returns PRIME if and only if `n` is prime. -/
theorem meets_text : Meets ans ok (text n) 0 (rounds n) fun b => b = true ↔ n.Prime := by
  classical
  refine .step_bind ?_
  split_ifs with power <;> rw [decide_eq_true_iff] at power
  · exact .pure (iff_of_false nofun fun hp => (tests_of_prime (r := 0) hp).1 power)
  have h := one_lt_of_not_isPower power
  have prime := prime_of_tests power (largeOrder_modulus h)
  refine .step_bind ((meets_search h).bind (c' := 0) ?_)
  rintro _ rfl
  refine (meets_divisors.le le_rfl (Nat.succ_le_succ (modulus_le h))).bind (c' := 0) fun o found => ?_
  split_ifs with factor <;> rw [found] at factor
  · exact .pure (iff_of_false nofun fun hp => (tests_of_prime hp).2.1 factor)
  refine .step_bind ?_
  split_ifs with small <;> rw [decide_eq_true_iff] at small
  · exact .pure (iff_of_true rfl (prime factor (.inl small)))
  refine (meets_trials.bind (c' := 0) (e' := 0) fun o ho => .step (ho.trans ?_)).le le_rfl
    (by simpa using trials_le h)
  exact ⟨fun H => prime factor (.inr fun a ha => H _ (List.mem_range'_1.2 (by omega))),
    fun hp a _ => (tests_of_prime hp).2.2 a⟩

end AKS

open AKS Polynomial Alg

/-! ## Time -/

variable {Γ : Ctx} {n r m a : Γ.ι → ℕ}

@[poly] theorem Poly.un_totient (hn : PolyU Γ n) : PolyU Γ fun i => (n i).totient := by
  refine (finset_card (finset_filter (P := fun i => (n i).Coprime) hn.finset_range ?_)).congr fun _ => rfl
  poly

namespace AKS

section
variable (h : ∀ i, 1 < n i) (h' : ∀ i, r i ≠ 0) (hn : Poly Γ n) (ha : Poly Γ a)
  (hq : Poly Γ fun i => (X ^ r i - 1 : (ZMod (n i))[X]))
include h h' hn ha hq

/-- The modulus `X ^ r - 1` and the remainder of `X ^ n` are given. -/
private theorem poly_congr {y : ∀ i, (ZMod (n i))[X]} (hy : Poly Γ y)
    (hx : Poly Γ fun i => (X ^ n i %ₘ (X ^ r i - 1) : (ZMod (n i))[X])) :
    Poly Γ fun i => Congr (n i) (r i) (a i) (y i) :=
  have : ∀ i, NeZero (n i) := fun i => ⟨(h i).ne_zero⟩
  have monic i := monic_X_pow_sub_C (1 : ZMod (n i)) (h' i)
  (hq.pol_dvd_monic (hy.pol_sub (hx.pol_add (hn.zmod_natCast ha).pol_C)) monic).congr_iff fun _ =>
    by simp only [Congr, ← AdjoinRoot.mk_eq_zero, map_sub, map_add, AdjoinRoot.mk_modByMonic]

private theorem feas_power {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {pace : Pace} :
    Feas Γ ans fun i => power (n i) (r i) (a i) := by
  have : ∀ i, NeZero (n i) := fun i => ⟨(h i).ne_zero⟩
  have h1 := hn.zmod_one
  have monic i := monic_X_pow_sub_C (1 : ZMod (n i)) (h' i)
  have factor := (Poly.pol_X h1).pol_add (hn.zmod_natCast ha).pol_C
  refine .forEach (fun i _ y => y.natDegree ≤ (X ^ r i - 1 : (ZMod (n i))[X]).natDegree) (by simp)
    (fun i _ _ _ _ _ _ _ out => out_step.1 out ▸ natDegree_modByMonic_le _ (monic i))
    ((Small.pol_of_le hq).mono fun _ _ ⟨_, _, _, le⟩ => le) (by poly) (.pol_one h1) (.step _ ?_)
  exact ((Poly.var.snd.pol_mul_even Poly.var.snd).pol_mul_even (by poly)).pol_modByMonic hq.weaken fun p => monic p.1

end

theorem poly_logUp (hn : Poly Γ n) : Poly Γ fun i => logUp (n i) := by poly [logUp]

theorem polyU_floor_mul_logUp_sq (ha : PolyU Γ a) (hn : Poly Γ n) (hL : Poly Γ fun i => logUp (n i)) :
    PolyU Γ fun i => ⌊a i * logUp (n i) ^ 2⌋₊ :=
  .of_le (by poly) (by poly) fun i => floor_mul_logUp_sq_le ..

private theorem poly_residues (h' : ∀ i, r i ≠ 0) (hn : Poly Γ n) (hr : Poly Γ r) (hm : PolyU Γ m) :
    Poly Γ fun i => residues (n i) (r i) (m i) :=
  .list_iterate hm (by poly) (by poly) ((Small.nat_le hr).mono fun i _ ⟨_, _, e⟩ =>
    e ▸ iterate_mul_mod _ ▸ (Nat.mod_lt _ (h' i).pos).le)

theorem poly_isPower (hn : Poly Γ n) : Poly Γ fun i => IsPower (n i) := by poly [isPower_iff]

variable {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace}

/-- The values of `r` are tried. -/
private theorem feas_moduli (h : ∀ i, 1 < n i) (hn : Poly Γ n)
    (hK : Poly Γ fun i => UnaryNumber.mk ⌊logUp (n i) ^ 2⌋₊) :
    Feas Γ ans fun i => loop (tryModulus (n i) ⌊logUp (n i) ^ 2⌋₊) 1 := by
  have bound : PolyU Γ fun i => (n i).size ^ 5 := by poly
  refine .loop_measure (fun i r => 1 ≤ r ∧ r ≤ modulus (n i)) (fun i r => modulus (n i) - r) (.const 1)
    (.step_share (poly_residues (fun p => Nat.ne_of_gt p.2.2.1) hn.weaken .var hK.weaken) fun listed => by poly)
    ((Small.nat_le bound.toPoly).mono fun i _ le => (And.right le).trans (modulus_le (h i)))
    (bound.bd.of_le fun i => (Nat.sub_le ..).trans (modulus_le (h i)))
    (fun i => ⟨le_rfl, ((largeOrder_modulus (h i)).ne_zero (h i)).pos⟩) fun i r r' le o => ?_
  obtain ⟨_, tested, next⟩ := out_step_bind.1 o
  obtain rfl := out_step.1 tested
  dsimp only at next
  split_ifs at next with large <;> rw [decide_eq_true_iff, ← largeOrder_iff] at large
  · cases next
  · have lt := lt_modulus (h i) le.2 large
    cases next
    omega

/-- Step 2. -/
private theorem feas_search (h : ∀ i, 1 < n i) (hn : Poly Γ n) (hL : Poly Γ fun i => logUp (n i)) :
    Feas Γ ans fun i => search (n i) (logUp (n i)) :=
  .step_share (by poly) fun recorded => feas_moduli (fun _ => h _) hn.weaken
    (PolyU.of_le (n := fun p => (n p.1).size ^ 2) recorded (by poly) fun p => by
      simpa using floor_mul_logUp_sq_le 1 (n p.1))

/-- Step 3. -/
private theorem feas_divisors (hn : Poly Γ n) (hr : PolyU Γ r) : Feas Γ ans fun i => divisors (n i) (r i) :=
  .forEachUntil (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial) .unit
    ((Poly.const 1).list_range' hr) (.const ()) (by poly)

section
variable (h : ∀ i, 1 < n i) (hn : Poly Γ n) (hL : Poly Γ fun i => logUp (n i))
include h hn hL

/-- Step 5. -/
private theorem feas_trials (h' : ∀ i, r i ≠ 0) (hr : PolyU Γ r) : Feas Γ ans fun i =>
    forEachUntil (List.range' 1 (trials (logUp (n i)) (r i))) () fun a _ => trial (n i) (r i) a := by
  classical
  have : ∀ i, NeZero (n i) := fun i => ⟨(h i).ne_zero⟩
  have count : PolyU Γ fun i => trials (logUp (n i)) (r i) :=
    (polyU_floor_mul_logUp_sq (Poly.un_totient hr) hn hL).un_sqrt
  have hq : Poly Γ fun i => (X ^ r i - 1 : (ZMod (n i))[X]) :=
    (Poly.pol_X_pow hn.zmod_one hr).pol_sub (.pol_one hn.zmod_one)
  have hx := (Poly.pol_X hn.zmod_one).pol_pow_mod hn hq fun i => monic_X_pow_sub_C (1 : ZMod (n i)) (h' i)
  refine .forEachUntil (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
    .unit ((Poly.const 1).list_range' count) (.const ()) ?_
  refine .bind (feas_power (fun _ => h _) (fun _ => h' _) hn.weaken Poly.var.fst hq.weaken) ?_
  refine .bind (.step _ (.mk (by poly) (.decide ?_))) ?_
  · exact poly_congr (fun _ => h _) (fun _ => h' _) hn.weaken⁺ (by poly) hq.weaken⁺ .var hx.weaken⁺
  poly

private theorem feas_tests (h' : ∀ i, r i ≠ 0) (hr : PolyU Γ r) :
    Feas Γ ans fun i => tests (n i) (logUp (n i)) (r i) := by poly [feas_trials, feas_divisors, tests]

/-- Steps 2 to 6. -/
private theorem feas_modulus : Feas Γ ans fun i => (search (n i) (logUp (n i))).bind (tests (n i) (logUp (n i))) :=
  have found i := (meets_search (ans := ans i) (ok := ⊤) (h i)).sure
  .bind (feas_search h hn hL) (feas_tests (fun p => h p.1) hn.weaken hL.weaken
    (fun p => found _ _ p.2.2 ▸ (largeOrder_modulus (h p.1)).ne_zero (h p.1))
    (.of_le (n := fun p => (n p.1).size ^ 5) .var (by poly) fun p => (found _ _ p.2.2).trans_le (modulus_le (h p.1))))

end

/-- AKS04 Theorem 5.1, without the exponent. -/
@[poly] theorem feas_text (hn : Poly Γ n) : Feas Γ ans fun i => text (n i) := by
  classical
  exact .bind (.step _ (poly_isPower hn).decide) (.ite Poly.var.eq_true (.pure (.const _))
    (.step_share (poly_logUp hn.weaken⁺) (feas_modulus
      (fun p => one_lt_of_not_isPower (mt decide_eq_true (out_step.1 p.1.1.2.2 ▸ p.1.2))) hn.weaken⁺)))

end AKS

end QL

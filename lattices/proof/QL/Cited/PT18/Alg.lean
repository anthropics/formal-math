/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.PT18.Hurwitz
public import QL.Text.Alg.Course.Meets
public import QL.Run.Short.Lists
import Mathlib.NumberTheory.SumTwoSquares
import QL.Cited.PT18.Count
import QL.Num.Bits.Basic
import QL.Text.Alg.Semantics.Walk
import QL.Num.Special.Exp
import Mathlib.NumberTheory.Primorial
import QL.Text.Alg.Loops.Reject
import QL.Run.Texts.Draw
public import QL.Prob.Sampling.Reject

/-! # The unconditional algorithm of [PT18], Section 4: its output and its expected number of trials -/

public section

namespace QL.Lagrange

open Quaternion
open scoped ENNReal

local notation "ℤ[i]" => GaussianInt

/-! ## Gaussian integers: Lemmas 1 and 5 of [PT18], and the part of a number that consists of small primes -/

section

/-- [PT18], Lemma 1. -/
theorem norm_gcd {n : ℕ} {z g : ℤ[i]} (_ : Odd n) (hd : (n : ℤ) ∣ z.norm) (hz : gcd z.re z.im = 1)
    (h : Ideal.span {g} = Ideal.span {(n : ℤ[i]), z}) : g.norm = n := by
  have hm : ∀ x, g ∣ x ↔ x ∈ Ideal.span {(n : ℤ[i]), z} := fun x => by rw [← h, Ideal.mem_span_singleton]
  have dvd_n : g ∣ n := (hm _).2 (Ideal.subset_span (by simp))
  have dvd_z : g ∣ z := (hm _).2 (Ideal.subset_span (by simp))
  refine Int.dvd_antisymm (GaussianInt.norm_nonneg g) (by positivity) ?_ ?_
  · have : ((g.norm : ℤ) : ℤ[i]) ∣ (n : ℤ) * z := by
      rw [Zsqrtd.norm_eq_mul_conj, mul_comm _ z]
      exact mul_dvd_mul dvd_z (by simpa [starRingEnd_apply] using map_dvd (starRingEnd ℤ[i]) dvd_n)
    rw [Zsqrtd.intCast_dvd, Zsqrtd.re_smul, Zsqrtd.im_smul, ← dvd_gcd_iff, gcd_mul_left, hz] at this
    simpa using this
  · obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 ((hm g).1 dvd_rfl)
    obtain ⟨k, hk⟩ := (Zsqrtd.intCast_dvd_intCast (d := -1) ..).2 hd
    rw [← Zsqrtd.intCast_dvd_intCast (d := -1), Zsqrtd.norm_eq_mul_conj] at *
    refine ⟨a * star a * n + a * star b * star z + b * z * star a + b * star b * k, ?_⟩
    simp only [star_add, star_mul', star_natCast, Int.cast_natCast] at hk ⊢
    linear_combination b * star b * hk

/-- Division with remainder. -/
theorem two_mul_norm_mod (x : ℤ[i]) {y : ℤ[i]} (hy : y ≠ 0) : 2 * (x % y).norm ≤ y.norm := by
  have ne : (y : ℂ) ≠ 0 := by rwa [Ne, ← GaussianInt.toComplex_zero, GaussianInt.toComplex_inj]
  have near : Complex.normSq ((x / y : ℂ) - (x / y : ℤ[i])) ≤ 1 / 2 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, GaussianInt.toComplex_re_div,
      GaussianInt.toComplex_im_div]
    nlinarith [abs_le.1 (abs_sub_round (x / y : ℂ).re), abs_le.1 (abs_sub_round (x / y : ℂ).im)]
  have norm : ((x % y).norm : ℝ) = y.norm * Complex.normSq ((x / y : ℂ) - (x / y : ℤ[i])) := by
    rw [GaussianInt.intCast_real_norm y, ← Complex.normSq_mul, mul_sub, mul_div_cancel₀ _ ne]
    simp [GaussianInt.mod_def]
  have nonneg : (0 : ℝ) ≤ y.norm := by exact_mod_cast GaussianInt.norm_nonneg y
  have : 2 * ((x % y).norm : ℝ) ≤ y.norm := by rw [norm]; nlinarith
  exact_mod_cast this

/-- A step of Euclid's algorithm keeps the ideal and halves the norm. -/
theorem euclid_step {J : Ideal ℤ[i]} (x y : ℤ[i]) (h : Ideal.span {x, y} = J) (hy : y ≠ 0) :
    Ideal.span {y, x % y} = J ∧ (x % y).norm.natAbs ≤ y.norm.natAbs / 2 ∧ y.norm.natAbs ≠ 0 := by
  refine ⟨?_, by grind [two_mul_norm_mod x hy, GaussianInt.norm_nonneg (x % y)], by simpa using hy⟩
  rw [EuclideanDomain.mod_eq_sub_mul_div, sub_eq_add_neg, ← mul_neg, mul_comm, Ideal.span_pair_comm,
    Ideal.span_pair_add_mul_right, h]

variable {W : List (ℕ × ℤ[i])} {w : ℕ × ℤ[i]} {L l r p s : ℕ} {g : ℤ[i]}

private theorem norm_of_mem_sums (h : w ∈ sums L) : w.2.norm = w.1 := by
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
  simp [Zsqrtd.norm_def, sq]

/-- A prime `l ≤ L` that is not `≡ 3 mod 4` is among the numbers `X² + Y²`. -/
private theorem exists_mem_sums (hl : l.Prime) (h : l % 4 ≠ 3) (hL : l ≤ L) : ∃ w ∈ sums L, w.1 = l := by
  have := Fact.mk hl
  obtain ⟨a, b, sum⟩ := Nat.Prime.sq_add_sq h
  refine ⟨_, List.mem_map_of_mem (a := (a, b)) ?_, sum⟩
  simp only [List.mem_product, List.mem_range, Nat.lt_succ_iff, Nat.le_sqrt']
  omega

private theorem part_cons (w : ℕ × ℤ[i]) (W : List (ℕ × ℤ[i])) (r : ℕ) :
    part (factored (w :: W) r) = w.1 ^ padicValNat w.1 r * part (factored W r) := by
  simp [part, factored]

private theorem part_eq (W : List (ℕ × ℤ[i])) (r : ℕ) :
    part (factored W r) = ((W.map (·.1)).map fun l => l ^ padicValNat l r).prod := by
  simp [part, factored, Function.comp_def]

/-- The first entries of the pairs are distinct primes. -/
structure Primes (W : List (ℕ × ℤ[i])) : Prop where
  nodup : (W.map (·.1)).Nodup
  prime : ∀ l ∈ W.map (·.1), l.Prime

namespace Primes

private theorem tail (h : Primes (w :: W)) : Primes W := ⟨h.nodup.of_cons, fun l hl => h.prime l (.tail _ hl)⟩

private theorem mem_of_dvd_part (h : Primes W) (hl : l.Prime) (hd : l ∣ part (factored W r)) : l ∈ W.map (·.1) := by
  obtain ⟨_, hx, hd⟩ := (Prime.dvd_prod_iff hl.prime).1 (part_eq .. ▸ hd)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  rwa [(Nat.prime_dvd_prime_iff_eq hl (h.prime k hk)).1 (hl.dvd_of_dvd_pow hd)]

private theorem coprime_part (h : Primes (w :: W)) : (w.1 ^ padicValNat w.1 r).Coprime (part (factored W r)) :=
  have hl := h.prime w.1 (.head _)
  .pow_left _ <| hl.coprime_iff_not_dvd.2 fun hd => (List.nodup_cons.1 h.nodup).1 (h.tail.mem_of_dvd_part hl hd)

theorem part_dvd (h : Primes W) (r : ℕ) : part (factored W r) ∣ r := by
  induction W with
  | nil => simp [part, factored]
  | cons w W ih => exact part_cons .. ▸ h.coprime_part.mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd (ih h.tail)

private theorem not_dvd_div_part (h : Primes W) (hr : r ≠ 0) (hl : l ∈ W.map (·.1)) :
    ¬l ∣ r / part (factored W r) := by
  intro hd
  have := Fact.mk (h.prime l hl)
  refine pow_succ_padicValNat_not_dvd (p := l) hr ?_
  have power : l ^ padicValNat l r ∣ part (factored W r) := part_eq .. ▸ List.dvd_prod (List.mem_map_of_mem hl)
  rw [pow_succ]
  exact (mul_dvd_mul power hd).trans (Nat.mul_div_cancel' (h.part_dvd r)).dvd

/-- For a prime `p` what remains is 1 or `p`. -/
private theorem div_part_prime (h : Primes W) (hp : p.Prime) :
    p / part (factored W p) = 1 ∨ p / part (factored W p) = p :=
  hp.eq_one_or_self_of_dvd _ (Nat.div_dvd_of_dvd (h.part_dvd p))

end Primes

private theorem norm_pow (z : ℤ[i]) (v : ℕ) : (z ^ v).norm = z.norm ^ v := map_pow Zsqrtd.normMonoidHom z v

private theorem gaussPart_cons (w : ℕ × ℤ[i]) (W : List (ℕ × ℤ[i])) (r : ℕ) :
    gaussPart (factored (w :: W) r) = w.2 ^ padicValNat w.1 r * gaussPart (factored W r) := by
  simp [gaussPart, factored]

theorem norm_gaussPart (h : ∀ w ∈ W, w.2.norm = w.1) (r : ℕ) :
    (gaussPart (factored W r)).norm = part (factored W r) := by
  induction W with
  | nil => simp [part, gaussPart, factored]
  | cons w W ih =>
    rw [List.forall_mem_cons] at h
    rw [gaussPart_cons, part_cons, Zsqrtd.norm_mul, norm_pow, h.1, ih h.2]
    simp

/-- `g` is a greatest common divisor of `p` and `s + i`. -/
@[expose] def IsRoot (p s : ℕ) (g : ℤ[i]) : Prop := Ideal.span {g} = Ideal.span {(p : ℤ[i]), ⟨s, 1⟩}

theorem IsRoot.norm_eq (h : IsRoot p s g) (hp : Odd p) (hs : p ∣ s ^ 2 + 1) : g.norm = p := by
  refine norm_gcd hp ?_ (by simp) h
  rw [show Zsqrtd.norm (⟨s, 1⟩ : ℤ[i]) = (s ^ 2 + 1 : ℕ) by simp [Zsqrtd.norm_def, sq]]
  exact_mod_cast hs

/-- `z` is prime to its conjugate. -/
private def Primitive (z : ℤ[i]) : Prop := IsCoprime z (star z)

/-- The ideal of `z` and its conjugate contains the norm, and `2 y` if `z` divides `x + y i`. -/
private theorem primitive_of_dvd {z w : ℤ[i]} (hd : z ∣ w) (h : IsCoprime z.norm (2 * w.im)) : Primitive z := by
  obtain ⟨a, b, bezout⟩ := h
  obtain ⟨c, rfl⟩ := hd
  have twice : ((2 * (z * c).im : ℤ) : ℤ[i]) = ⟨0, 1⟩ * (star (z * c) - z * c) := by
    generalize z * c = w
    ext <;> simp [two_mul]
  have cast := congrArg (Int.cast : ℤ → ℤ[i]) bezout
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul b, twice, Zsqrtd.norm_eq_mul_conj, star_mul', Int.cast_one] at cast
  exact ⟨a * star z - b * ⟨0, 1⟩ * c, b * ⟨0, 1⟩ * star c, by linear_combination cast⟩

private theorem Primitive.mul {m n : ℕ} {a b : ℤ[i]} (ha : Primitive a) (hb : Primitive b) (hm : a.norm = m)
    (hn : b.norm = n) (h : m.Coprime n) : Primitive (a * b) := by
  have norms : IsCoprime (a * star a) (b * star b) := by
    simpa only [← Zsqrtd.norm_eq_mul_conj, hm, hn, Int.cast_natCast] using h.cast
  rw [Primitive, star_mul']
  exact (ha.mul_right norms.of_mul_left_left.of_mul_right_right).mul_left
    (norms.symm.of_mul_left_left.of_mul_right_right.mul_right hb)

/-- The two primes above `l` are distinct. -/
private theorem primitive_pow {z : ℤ[i]} (hl : l.Prime) (h : l % 4 = 1) (hz : z.norm = l) (v : ℕ) :
    Primitive (z ^ v) := by
  have prime := Nat.prime_iff_prime_int.1 hl
  rw [Primitive, star_pow]
  refine IsCoprime.pow (primitive_of_dvd dvd_rfl (hz ▸ prime.coprime_iff_not_dvd.2 fun hd => ?_))
  rw [Zsqrtd.norm_def] at hz
  obtain two | ⟨b, hb⟩ := prime.dvd_or_dvd hd
  · have := Int.le_of_dvd two_pos two
    have := hl.two_le
    omega
  obtain ⟨a, ha⟩ := prime.dvd_of_dvd_pow (a := z.re) (n := 2) ⟨1 - l * b * b, by rw [hb] at hz; linear_combination hz⟩
  refine prime.not_dvd_one ⟨a * a + b * b, mul_left_cancel₀ prime.ne_zero ?_⟩
  rw [ha, hb] at hz
  linear_combination -hz

/-- The pairs `(l, X_l + Y_l i)` belong to distinct primes `l ≡ 1 mod 4`, and `l = X_l² + Y_l²`. -/
structure Recorded (W : List (ℕ × ℤ[i])) : Prop extends Primes W where
  mod : ∀ w ∈ W, w.1 % 4 = 1
  norm : ∀ w ∈ W, w.2.norm = w.1

private theorem Recorded.primitive (h : Recorded W) : Primitive (gaussPart (factored W r)) := by
  induction W with
  | nil => exact isCoprime_one_left
  | cons w W ih =>
    have tail : Recorded W := ⟨h.tail, fun v hv => h.mod v (.tail _ hv), fun v hv => h.norm v (.tail _ hv)⟩
    have norm := h.norm w (.head _)
    have power := primitive_pow (h.prime _ (.head _)) (h.mod w (.head _)) norm (padicValNat w.1 r)
    exact gaussPart_cons .. ▸ power.mul (ih tail) (by simp [norm_pow, norm]) (norm_gaussPart tail.norm r)
      h.coprime_part

/-- [PT18], Lemma 5. -/
theorem Recorded.gcd_eq_one (h : Recorded W) (hr : Odd r) (hp : p = r / part (factored W r)) (hs : p ∣ s ^ 2 + 1)
    (root : IsRoot p s g) : gcd (gaussPart (factored W r) * g).re (gaussPart (factored W r) * g).im = 1 := by
  have coprime : (part (factored W r)).Coprime p := Nat.coprime_of_dvd fun q hq dvd =>
    hp ▸ h.not_dvd_div_part hr.pos.ne' (h.mem_of_dvd_part hq dvd)
  have odd : Odd p := hr.of_dvd_nat (hp ▸ Nat.div_dvd_of_dvd (h.part_dvd r))
  have primitive_root : Primitive g := primitive_of_dvd (w := ⟨s, 1⟩)
    (Ideal.mem_span_singleton.1 (root ▸ Ideal.subset_span (by simp)))
    (by simpa [root.norm_eq odd hs] using odd.coprime_two_right.cast (R := ℤ))
  have primitive := (h.primitive (r := r)).mul primitive_root (norm_gaussPart h.norm r) (root.norm_eq odd hs) coprime
  generalize gaussPart (factored W r) * g = z at primitive
  have unit : IsUnit ((gcd z.re z.im : ℤ) : ℤ[i]) := primitive.isUnit_of_dvd'
    ((Zsqrtd.intCast_dvd ..).2 ⟨gcd_dvd_left .., gcd_dvd_right ..⟩)
    ((Zsqrtd.intCast_dvd ..).2 ⟨gcd_dvd_left .., by simpa using gcd_dvd_right ..⟩)
  rw [← normalize_gcd, normalize_eq_one, isUnit_iff_dvd_one, ← Zsqrtd.intCast_dvd_intCast (d := -1)]
  simpa using unit.dvd

end

/-! ## The algorithm -/

variable {n m N L : ℕ} {W : List (ℕ × ℤ[i])}

/-! ### Random numbers -/

/-- One draw succeeds with probability at least one half, and its value is uniform in `[1, m]`. -/
private theorem dist_draw (hm : 0 < m) : ∃ a ∈ Set.Icc (2⁻¹ : ℝ) 1,
    ((Draw.bits m.size).bind fun x => .pure (if 1 ≤ x ∧ x ≤ m then some x else none)).Dist .fair
      (thinned (.uniformOnSet (Finset.Icc 1 m)) a) := by
  have le := m.two_pow_size_le
  have even : 2 ∣ 2 ^ m.size := dvd_pow_self 2 (Nat.size_pos.2 hm).ne'
  have half : 2 ^ m.size ≤ 2 * m := by omega
  have lt := m.lt_size_self
  refine ⟨m / (2 ^ m.size : ℕ), ⟨by num, by num⟩, ((Draw.dist_bits _).map _).congr ?_⟩
  rw [uniformBelow_eq_uniformOnSet Nat.one_le_two_pow]
  simpa using kept_uniformOnSet (t := .range (2 ^ m.size)) (Finset.nonempty_Icc.2 hm) (by grind)
    fun _ => Finset.mem_Icc.symm

/-- The number is uniform in `[1, m]`. -/
theorem dist_pick (hm : 0 < m) : (pick m).Dist .fair (.uniformOnSet (Finset.Icc 1 m)) :=
  (dist_draw hm).elim fun _ ⟨ha, dist⟩ => dist.retry_thinned ⟨by linarith [ha.1], ha.2⟩

/-- The expected number of calls and rounds is at most four. -/
theorem events_pick (hm : 0 < m) : (pick m).wp (Laws.fair.fn 1) 1 0 ≤ 4 := by
  obtain ⟨a, ha, dist⟩ := dist_draw hm
  exact (dist.wp_retry_le (N := 2) ⟨by linarith [ha.1], ha.2⟩ (by linarith [ha.1]) (Alg.wp_ask_le ..)).trans_eq
    (by norm_num)

/-- The probability of "failure" after a random choice is the mean of the probabilities. -/
private theorem prob_pick {α : Type} {k : ℕ → Alg coinSig (Option α)} {g : ℕ → ℝ} (hm : 0 < m)
    (hg : ∀ x ∈ Finset.Icc 1 m, g x ≤ 1)
    (h : ∀ x ∈ Finset.Icc 1 m, (k x).prob Laws.fair (· = none) ≤ .ofReal (1 - g x)) :
    ((pick m).bind k).prob Laws.fair (· = none) ≤ .ofReal (1 - (∑ x ∈ Finset.Icc 1 m, g x) / m) := by
  have pos : (0 : ℝ) < m := mod_cast hm
  have mean (f : ℕ → ℝ≥0∞) : ∑' x, PMF.uniformOnSet (Finset.Icc 1 m) x * f x = (∑ x ∈ Finset.Icc 1 m, f x) / m := by
    have weight := PMF.uniformOnSet_apply (Finset.nonempty_Icc.2 (show 1 ≤ m from hm))
    rw [tsum_eq_sum (s := Finset.Icc 1 m) (by simp +contextual only [weight, ite_false, zero_mul, implies_true]),
      ENNReal.div_eq_inv_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by simp [weight, hx]
  refine ((dist_pick hm _).trans (mean _)).trans_le ((ENNReal.div_le_div_right (Finset.sum_le_sum h) _).trans_eq ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun x hx => sub_nonneg.2 (hg x hx), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos pos, Finset.sum_sub_distrib, sub_div]
  simp [pos.ne']

/-! ### The trial (T) -/

private theorem cast_residue (hN : 0 < N) (x y : ℕ) : (residue N x y : ℤ) = -(x ^ 2 + y ^ 2 : ℤ) % N :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (mod_cast hN.ne'))

/-- What a successful trial has found. -/
structure Victory.Valid (N : ℕ) (W : List (ℕ × ℤ[i])) (v : Victory) : Prop where
  residue : v.r = residue N v.x v.y
  mod : v.r % 4 = 1
  factors : v.factors = factored W v.r
  cofactor : v.p = v.r / part (factored W v.r)
  root : v.p ∣ v.s ^ 2 + 1

theorem sure_trial : (trial N W).Sure ⊤ (·.elim True (Victory.Valid N W)) := by
  walk [trial]
  exacts [⟨rfl, (‹_ ∧ _›).1, rfl, rfl, by simp [*]⟩, ⟨rfl, (‹_ ∧ _›).1, rfl, rfl, ‹_›⟩]

theorem Primes.cofactor_pos (primes : Primes W) {r : ℕ} (h : r % 4 = 1) : 0 < r / part (factored W r) :=
  have dvd := primes.part_dvd r
  have pos : 0 < r := by omega
  Nat.div_pos (Nat.le_of_dvd pos dvd) (Nat.pos_of_dvd_of_pos dvd pos)

private theorem events_trial (hN : 0 < N) (primes : Primes W) :
    (trial N W).wp (Laws.fair.fn 1) 1 0 ≤ 4 + (4 + (4 + 0)) := by
  refine Alg.wp_bind_le (Laws.good ..) (events_pick hN) fun x _ =>
    Alg.wp_bind_le (Laws.good ..) (events_pick hN) fun y _ => ?_
  simp only [Alg.bind_eq, Alg.wp_bind (t := .step ..), Alg.wp_step, Alg.wp_ite]
  split_ifs with test one
  · exact zero_le
  · have := primes.cofactor_pos test.1
    exact Alg.wp_bind_le (Laws.good ..) (events_pick (by omega)) fun _ _ => le_rfl
  · exact zero_le

open Finset in
/-- When `p` is a prime, `s` is a square root of `-1` half the time. -/
private theorem prob_root {α : Type} {p : ℕ} (hp : p.Prime) (mod : p % 4 = 1) (l) (f : ℕ → α) :
    ((pick (p - 1)).bind fun u => (Alg.step l (u ^ ((p - 1) / 4) % p)).bind fun s =>
      .pure (if p ∣ s ^ 2 + 1 then some (f s) else none)).prob Laws.fair (· = none) ≤ .ofReal (1 - 1 / 2) := by
  have two_le := hp.two_le
  refine (prob_pick (g := fun u => if p ∣ (u ^ ((p - 1) / 4) % p) ^ 2 + 1 then 1 else 0) (by omega)
    (fun u _ => by split <;> simp) fun u _ => by rw [Alg.prob_step_bind]; split <;> simp [*]).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have half : p - 1 ≤ 2 * #{u ∈ Icc 1 (p - 1) | p ∣ (u ^ ((p - 1) / 4) % p) ^ 2 + 1} := by
    refine le_trans (by omega) (Nat.mul_le_mul_left 2 ((le_card_root hp mod).trans (card_le_card fun u hu => ?_)))
    simp only [mem_filter, mem_range, mem_Icc, show (p - 1) / 4 = p / 4 by omega] at hu ⊢
    refine ⟨⟨Nat.pos_of_ne_zero ?_, by omega⟩, hu.2⟩
    rintro rfl
    simp [zero_pow (show p / 4 ≠ 0 by omega), hp.ne_one] at hu
  have pos : (0 : ℝ) < (p - 1 : ℕ) := mod_cast by omega
  rw [sum_boole, sub_le_sub_iff_left, div_le_div_iff₀ two_pos pos, one_mul, mul_comm]
  exact_mod_cast half

/-- The modulus `N` is an odd multiple of `n > 20`. -/
private structure Modulus (n N : ℕ) : Prop where
  lt : 20 < n
  dvd : n ∣ N
  odd : Odd N

/-- The primes that lead to success. -/
private def good (N : ℕ) : Finset ℕ := {p ∈ Finset.range N | p.Prime ∧ p % 4 = 1 ∧ ¬p ∣ N}

open Finset in
private theorem Modulus.le_card_pairs (h : Modulus n N) :
    N * #(good N) ≤ N.size ^ 2 * #{q ∈ Icc 1 N ×ˢ Icc 1 N | residue N q.1 q.2 ∈ good N} := by
  have pos := h.odd.pos
  have : NeZero N := ⟨pos.ne'⟩
  rw [← sum_card_fiberwise_eq_card_filter, mul_sum, mul_comm, ← smul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun p hp => ?_
  obtain ⟨lt, prime, -, coprime⟩ := mem_filter.1 hp
  have unit : IsUnit (-p : ZMod N) := ((ZMod.isUnit_iff_coprime ..).2 (prime.coprime_iff_not_dvd.2 coprime)).neg
  refine (le_card_circle h.odd unit).trans
    (Nat.mul_le_mul_left _ (card_le_card_of_surjOn (fun q => (q.1, q.2)) fun ⟨a, b⟩ hq => ?_))
  have value : residue N ((a - 1).val + 1) ((b - 1).val + 1) = p := by
    zify
    rw [cast_residue pos, ← Int.emod_eq_of_lt (a := p) (b := N) (by omega) (mod_cast mem_range.1 lt)]
    refine (ZMod.intCast_eq_intCast_iff ..).1 ?_
    simpa [add_comm] using congrArg Neg.neg (show a ^ 2 + b ^ 2 = -p by simpa using hq)
  exact ⟨((a - 1).val + 1, (b - 1).val + 1), by simp [value, ZMod.val_lt], by simp⟩

open Finset in
private theorem Modulus.prob_trial (h : Modulus n N) (primes : Primes W) :
    (trial N W).prob Laws.fair (· = none) ≤ .ofReal (1 - 1 / (2 ^ 17 * N.size ^ 3 : ℕ)) := by
  have pos := h.odd.pos
  have pos' : (0 : ℝ) < N := mod_cast pos
  let g (x y : ℕ) : ℝ := if residue N x y ∈ good N then 1 / 2 else 0
  have g_le x y : g x y ≤ 1 := by unfold g; split <;> norm_num
  refine (prob_pick (g := fun x => (∑ y ∈ Icc 1 N, g x y) / N) pos (fun x _ => ?_)
    fun x _ => prob_pick pos (fun y _ => g_le x y) fun y _ => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [div_le_one pos']
    simpa using sum_le_card_nsmul (Icc 1 N) _ _ fun y _ => g_le x y
  · by_cases hr : residue N x y ∈ good N
    · obtain ⟨-, hp, mod, hd⟩ := mem_filter.1 hr
      simp only [g, ite_eq_left hr, Alg.bind_eq, Alg.prob_step_bind,
        ite_eq_left (And.intro mod (hp.coprime_iff_not_dvd.2 hd))]
      split_ifs with one
      · simp
      rw [(primes.div_part_prime hp).resolve_left one]
      exact prob_root hp mod _ _
    · exact Alg.prob_le_one.trans (by simp [g, hr])
  have pairs := h.le_card_pairs
  have many : N ≤ 2 ^ 16 * N.size * #(good N) := le_card_primes (h.lt.trans_le (Nat.le_of_dvd pos h.dvd))
  have size_pos : (0 : ℝ) < N.size := mod_cast Nat.size_pos.2 pos
  rw [sub_le_sub_iff_left, ← sum_div, ← sum_product', ← sum_filter, sum_const, nsmul_eq_mul]
  generalize #{q ∈ Icc 1 N ×ˢ Icc 1 N | residue N q.1 q.2 ∈ good N} = c at *
  have count : N * N ≤ 2 ^ 16 * N.size ^ 3 * c :=
    calc N * N ≤ 2 ^ 16 * N.size * (N * #(good N)) := by nlinarith
      _ ≤ 2 ^ 16 * N.size * (N.size ^ 2 * c) := by gcongr
      _ = _ := by ring
  rify at count
  push_cast
  field_simp
  linarith

/-- The expected number of trials is `O(lg³ N)`. -/
private theorem Modulus.events_retry (h : Modulus n N) (primes : Primes W) :
    (trial N W).retry.wp (Laws.fair.fn 1) 1 0 ≤ 13 * (2 ^ 17 * N.size ^ 3 : ℕ) := by
  have pos := Nat.mul_pos (Nat.two_pow_pos 17) (pow_pos (Nat.size_pos.2 h.odd.pos) 3)
  refine (Alg.wp_retry_le_of_prob (y := 0) (events_trial h.odd.pos primes) (h.prob_trial primes) ?_
    fun _ _ => le_rfl).trans_eq (add_zero _)
  generalize 2 ^ 17 * N.size ^ 3 = t at pos
  have one_le : (1 : ℝ) ≤ t := mod_cast pos
  rw [mul_left_comm, show (1 + (4 + (4 + (4 + 0))) : ℝ≥0∞) = 13 * 1 by norm_num, ← mul_add]
  gcongr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' (by linarith), ← ENNReal.ofReal_one,
    sub_mul, one_div_mul_cancel (by linarith), ← ENNReal.ofReal_add zero_le_one (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### Euclid's algorithm -/

section
variable {ans : AllowedAnswers coinSig} {ok : coinSig.Query → Prop}

/-- The steps keep `I` and halve the norm `ν` of the divisor. -/
theorem meets_euclid {R : Type} [Zero R] [Enc R] {line rem} {α β : R} {I : R → R → Prop} (ν : R → ℕ) (start : I α β)
    (step : ∀ a b, I a b → b ≠ 0 → I b (rem a b) ∧ ν (rem a b) ≤ ν b / 2 ∧ ν b ≠ 0) :
    Alg.Meets ans ok (euclid line rem α β) 0 ((ν β).size + 1) (I · 0) := by
  refine (Alg.Meets.loop_measure (c := 0) (e := 0) (fun p : R × R => I p.1 p.2) (fun p => (ν p.2).size) start
    fun p h => ?_).le (mul_zero _).le (mul_one _).le
  refine .step_bind (.pure ?_)
  split_ifs with zero
  · exact zero ▸ h
  · obtain ⟨next, half, ne⟩ := step _ _ h zero
    exact ⟨next, (Nat.lt_succ_of_le (Nat.size_le_size half)).trans_eq (Nat.size_div_two ne)⟩

theorem meets_gaussRoot {p s : ℕ} : Alg.Meets ans ok (gaussRoot p s) 0 ((p * p).size + 1) (IsRoot p s) := by
  unfold gaussRoot
  split_ifs with one
  · exact .pure (by simp [IsRoot, one, Ideal.span_insert])
  · refine (meets_euclid (I := fun x y => Ideal.span {x, y} = Ideal.span {⟨s, 1⟩, (p : ℤ[i])})
      (fun z => z.norm.natAbs) rfl euclid_step).mono le_rfl (by simp [Int.natAbs_mul]) fun g h => ?_
    rwa [Ideal.span_pair_comm, Ideal.span_insert_zero, Ideal.span_pair_comm] at h

theorem meets_gcrd {α : ℍ[ℚ]} {line} (hα : α ∈ hurwitz) :
    Alg.Meets ans ok (euclid line rem α n) 0 ((n * n).size + 1) (IsGcrd · n α) := by
  refine (meets_euclid (fun x => ⌊normSq x⌋₊) ⟨hα, natCast_mem hurwitz n, rfl⟩ euclid_step_quat).mono le_rfl
    (by rw [normSq_def', ← Nat.floor_natCast (R := ℚ) (n * n)]; simp [sq]) fun g h => ?_
  rw [IsGcrd, Set.pair_comm, ← h.2.2, Set.pair_comm, Submodule.span_insert_zero]

end

/-! ### The algorithm -/

theorem normSq_search (h : n ≤ 20) : normSq (search n) = (n : ℤ) := by
  rw [normSq_def']
  revert n
  decide +kernel

theorem mem_primesUpTo {l : ℕ} : l ∈ primesUpTo L ↔ l ≤ L ∧ l.Prime := by simp [primesUpTo]

/-- The pairs that are recorded for the primes up to `L`. -/
abbrev pairs (L : ℕ) : List (ℕ × ℤ[i]) := recorded (sums L) (primesUpTo L)

private theorem fst_find {T : List (ℕ × ℤ[i])} {l : ℕ} : ((T.find? (·.1 = l)).getD (l, 0)).1 = l := by
  cases found : T.find? (·.1 = l)
  exacts [rfl, by simpa using List.find?_some found]

private theorem map_fst_pairs : (pairs L).map (·.1) = (primesUpTo L).filter (· % 4 ≠ 3) := by
  simp [recorded, Function.comp_def, fst_find]

private theorem primes_pairs : Primes (pairs L) where
  nodup := map_fst_pairs ▸ (List.nodup_range.filter _).filter _
  prime _ hl := (mem_primesUpTo.1 (List.mem_filter.1 (map_fst_pairs ▸ hl)).1).2

private theorem norm_pairs : ∀ w ∈ pairs L, w.2.norm = w.1 := List.forall_mem_map.2 fun l hl => by
  obtain ⟨⟨le, prime⟩, mod⟩ : (l ≤ L ∧ l.Prime) ∧ l % 4 ≠ 3 := by simpa [mem_primesUpTo] using hl
  obtain ⟨w, mem, value⟩ := exists_mem_sums prime mod le
  cases found : (sums L).find? (·.1 = l)
  exacts [absurd (by simpa using value) (List.find?_eq_none.1 found w mem),
    norm_of_mem_sums (List.mem_of_find?_eq_some found)]

/-- The pairs for the small primes `≡ 1 mod 4`. -/
theorem recorded_filter (T : ℕ) : Recorded ((pairs L).filter fun w => w.1 ≤ T ∧ w.1 % 4 = 1) where
  nodup := primes_pairs.nodup.sublist (List.filter_sublist.map _)
  prime l hl := primes_pairs.prime l ((List.filter_sublist.map _).subset hl)
  mod _ h := (of_decide_eq_true (List.mem_filter.1 h).2).2
  norm w h := norm_pairs w (List.mem_filter.1 h).1

/-- The modulus of the algorithm, for an odd number `n > 20`. -/
private theorem modulus (lt : 20 < n) (odd : Odd n) (T : ℕ) {P : List ℕ}
    (hP : P = (primesUpTo L).filter fun l => l ≤ T ∧ l % 4 = 3) : Modulus n (n * P.prod / P.prod.gcd n) := by
  rw [Nat.mul_div_assoc _ (Nat.gcd_dvd_left ..)]
  refine ⟨lt, dvd_mul_right .., odd.mul (.of_dvd_nat ?_ (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)))⟩
  refine List.prod_induction Odd (fun _ _ => Odd.mul) odd_one fun l hl => Nat.odd_iff.2 ?_
  have := (of_decide_eq_true (List.mem_filter.1 (hP ▸ hl)).2).2
  omega

/-- The concluding steps, by Lemmas 1, 2 and 5 of [PT18]. -/
private theorem Modulus.normSq_conclude (h : Modulus n N) (hW : Recorded W) {v : Victory} (hv : v.Valid N W)
    {u z : ℤ[i]} (root : IsRoot v.p v.s u) (hz : z = gaussPart v.factors * u) {g : ℍ[ℚ]}
    (isGcrd : IsGcrd g n (ratQ ⟨v.x, v.y, z.re, z.im⟩)) : normSq (integral g) = (n : ℤ) := by
  have odd : Odd v.r := Nat.odd_iff.2 (by have := hv.mod; omega)
  have dvd := hW.part_dvd v.r
  rw [hv.factors] at hz
  have coprime : gcd z.re z.im = 1 := hz ▸ hW.gcd_eq_one odd hv.cofactor hv.root root
  have norm : z.norm = v.r := by
    rw [hz, Zsqrtd.norm_mul, norm_gaussPart hW.norm, root.norm_eq (odd.of_dvd_nat (hv.cofactor ▸
      Nat.div_dvd_of_dvd dvd)) hv.root, ← Nat.cast_mul, hv.cofactor, Nat.mul_div_cancel' dvd]
  have multiple : (n : ℤ) ∣ normSq (⟨v.x, v.y, z.re, z.im⟩ : ℍ[ℤ]) := by
    rw [Zsqrtd.norm_def] at norm
    have sum : normSq (⟨v.x, v.y, z.re, z.im⟩ : ℍ[ℤ]) = v.r - -(v.x ^ 2 + v.y ^ 2) := by rw [normSq_def', ← norm]; ring
    rw [sum, hv.residue, cast_residue h.odd.pos]
    exact (Int.natCast_dvd_natCast.2 h.dvd).trans (Int.mod_modEq _ _).symm.dvd
  have mem := ratQ_mem ⟨v.x, v.y, z.re, z.im⟩
  exact_mod_cast (normSq_integral (isGcrd.mem (natCast_mem hurwitz n) mem)).trans
    (isGcrd.normSq_eq (h.odd.of_dvd_nat h.dvd) multiple (by simp [coprime]))

/-- The concluding steps take `O(lg N)` rounds. -/
private theorem Modulus.meets_conclude (h : Modulus n N) (hW : Recorded W) {v : Victory}
    (hv : v.Valid N W) : Alg.Meets ⊤ ⊤ (conclude n v) 0 (4 * N.size + 2) (normSq · = (n : ℤ)) := by
  have square {m : ℕ} (le : m ≤ N) : (m * m).size ≤ 2 * N.size := by
    rw [Nat.size_le, two_mul, pow_add]
    exact Nat.mul_lt_mul'' (le.trans_lt N.lt_size_self) (le.trans_lt N.lt_size_self)
  have residue_le : (v.r : ℤ) ≤ N := by
    rw [hv.residue, cast_residue h.odd.pos]
    exact (Int.emod_lt_of_pos _ (mod_cast h.odd.pos)).le
  have cofactor := square ((hv.cofactor ▸ Nat.div_le_self ..).trans (mod_cast residue_le) : v.p ≤ N)
  have input := square (Nat.le_of_dvd h.odd.pos h.dvd)
  unfold conclude
  refine .step_bind (.le (c := 0 + (0 + 0)) (e := (v.p * v.p).size + 1 + ((n * n).size + 1 + 0)) ?_ le_rfl (by omega))
  refine meets_gaussRoot.bind fun u root => .step_bind ?_
  exact (meets_gcrd (ratQ_mem _)).bind fun g isGcrd => .step (h.normSq_conclude hW hv root rfl isGcrd)

private theorem sure_afterReduction (odd : Odd n) :
    (afterReduction (primesUpTo L) (pairs L) n).Sure ⊤ (normSq · = (n : ℤ)) := by
  unfold afterReduction
  split_ifs with small
  · exact .step (normSq_search small)
  have modulus := modulus (L := L) (by omega) odd ⌊Real.log n⌋₊ rfl
  exact .step_bind <| .step_bind <| .step_bind <| .step_bind <|
    (Alg.Sure.retry fun v => sure_trial (some v)).bind fun _ hv => (modulus.meets_conclude (recorded_filter _) hv).sure

/-- `N ≤ n P`, and `P` divides the product of the primes up to `L`. -/
private theorem size_modulus_le {P : List ℕ} (hP : P.Sublist (primesUpTo L)) :
    (n * P.prod / P.prod.gcd n).size ≤ n.size + 2 * L := by
  have all : (primesUpTo L).prod = primorial L := by
    simp [primesUpTo, primorial, Finset.prod, Finset.range, Multiset.range]
  have le : P.prod ≤ 4 ^ L :=
    (Nat.le_of_dvd (primorial_pos L) (all ▸ hP.prod_dvd_prod)).trans (primorial_le_four_pow L)
  refine Nat.size_le.2 ((Nat.div_le_self ..).trans_lt ?_)
  rw [pow_add, pow_mul]
  exact Nat.mul_lt_mul_of_lt_of_le n.lt_size_self le (by positivity)

private theorem events_afterReduction (odd : Odd n) :
    (afterReduction (primesUpTo L) (pairs L) n).wp (Laws.fair.fn 1) 1 0 ≤
      (14 * (2 ^ 17 * (n.size + 2 * L) ^ 3) : ℕ) := by
  unfold afterReduction
  split_ifs with small
  · exact zero_le
  have modulus := modulus (L := L) (by omega) odd ⌊Real.log n⌋₊ rfl
  have recorded := recorded_filter (L := L) ⌊Real.log n⌋₊
  have digits := size_modulus_le (n := n) (L := L) (List.filter_sublist (p := fun l => l ≤ ⌊Real.log n⌋₊ ∧ l % 4 = 3))
  simp only [bind, Alg.wp_bind, Alg.wp_step]
  generalize n * _ / _ = N at *
  have rest v (out : (trial N _).retry.Out Laws.fair.ans v) := (modulus.meets_conclude recorded
    (sure_trial _ (Alg.out_retry.1 (out.mono fun _ _ _ => trivial)))).wp_le (L := .fair)
    (p := 1) (x := 1) (fun _ _ => le_rfl) 1
  grw [Alg.wp_le_add (g := 0) (Laws.fair.good 1) fun v out => (rest v out).trans_eq (add_zero _).symm,
    modulus.events_retry recorded.toPrimes]
  have := Nat.size_pos.2 modulus.odd.pos
  have := Nat.le_self_pow three_ne_zero N.size
  have := Nat.pow_le_pow_left digits 3
  norm_cast
  omega

/-- The reduction takes out the prime 2. -/
private theorem odd_div (hn : 20 < n) :
    Odd (n / part (factored (pairs ⌊Real.log n⌋₊) n)) := by
  have two_le : 2 ≤ ⌊Real.log n⌋₊ := by
    rw [Nat.le_floor_iff (Real.log_natCast_nonneg n), Real.le_log_iff_exp_le (by positivity)]
    exact (Real.exp_natCast_le_two_pow 2).trans (mod_cast by omega)
  exact Nat.not_even_iff_odd.1 fun even => primes_pairs.not_dvd_div_part (by omega)
    (map_fst_pairs ▸ List.mem_filter.2 ⟨mem_primesUpTo.2 ⟨two_le, Nat.prime_two⟩, rfl⟩) even.two_dvd

/-- Every output is a representation as a sum of four squares. -/
theorem sure_fourSquares : (fourSquares n).Sure ⊤ (normSq · = (n : ℤ)) := by
  unfold fourSquares
  split_ifs with small
  · exact .step (normSq_search small)
  walk [sure_afterReduction (odd_div (not_le.1 small))]
  have norm := norm_gaussPart (norm_pairs (L := ⌊Real.log n⌋₊)) n
  have product := Nat.div_mul_cancel ((primes_pairs (L := ⌊Real.log n⌋₊)).part_dvd n)
  rw [map_mul, hx, normSq_def', ← congrArg (Nat.cast : ℕ → ℤ) product, Nat.cast_mul, ← norm, Zsqrtd.norm_def]
  ring

/-- The expected number of calls and rounds is `O(lg³ n)`. -/
theorem events_fourSquares :
    (fourSquares n).wp (Laws.fair.fn 1) 1 0 ≤ (14 * (2 ^ 17 * (n.size + 2 * ⌊Real.log n⌋₊) ^ 3) : ℕ) := by
  unfold fourSquares
  split_ifs with small
  · exact zero_le
  refine (events_afterReduction (odd_div (by omega))).trans (Nat.cast_le.2 ?_)
  gcongr
  exact Nat.size_le_size (Nat.div_le_self ..)

end QL.Lagrange

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LS19.Order.Trace
import QL.Algebra.Ring.Integers
import QL.NumberField.Order.Embeddings
import Mathlib.NumberTheory.Basic
import Mathlib.Data.Nat.Prime.Factorial

/-! # The roots of unity of the rings `e A` that lie in `A` (for LS19, Proposition 14.4)

Let `R` be the product of the domains `e A`, `e` a primitive idempotent of `A_ℚ`. The roots of unity of `R` are given
by vectors of exponents; the group of those that lie in `A` is cut out by conditions on pairs of components and, for
each small prime `p`, by conditions along a filtration. -/

public section

/-! ## Roots of unity of a product of rings that lie in a subring (for LS19, Proposition 14.4)
The ring `R` is the product of the rings `e A` for orthogonal idempotents `e`. The part of order prime to `p` of a root
of unity lies in `A + p ^ c R` if any two components come from `A`; the `p`-part is followed along a filtration. -/

namespace QL.LS

theorem dvd_pow_sub_pow {R : Type} [CommRing R] {x y : R} {p k c s : ℕ} (hp : p.Prime)
    (h : (p : R) ∣ (x - y) ^ k) (hs : k + c ≤ s) : (p : R) ^ c ∣ x ^ p ^ s - y ^ p ^ s := by
  obtain ⟨t, rfl⟩ : ∃ t, s = k + (c + t) := ⟨s - (k + c), by omega⟩
  have h₁ : (p : R) ∣ x ^ p ^ k - y ^ p ^ k := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (x - y) y k
    rw [sub_add_cancel] at hr
    rw [hr, add_right_comm, add_sub_cancel_right]
    exact dvd_add (h.trans (pow_dvd_pow _ (Nat.lt_pow_self hp.one_lt).le)) (by simp [mul_assoc])
  simpa only [pow_add p k, pow_mul] using (pow_dvd_pow _ (by omega)).trans (dvd_sub_pow_of_dvd_sub h₁ (c + t))

theorem exists_sub_mem {A : Type} [CommRing A] [Module.Finite ℤ A] {p : ℕ} (hp : p.Prime) (x : Ideal A → A) :
    ∃ a, ∀ m : Ideal A, m.IsPrime → (p : A) ∈ m → a - x m ∈ m := by
  have : IsNoetherianRing A := .of_finite ℤ A
  let S := (Ideal.span {(p : A)}).minimalPrimes
  have : Finite S := Ideal.finite_minimalPrimes_of_isNoetherianRing A _
  have max (m : S) : m.1.IsMaximal := have := m.2.1.1; isMaximal_of_natCast_mem hp.pos (by simpa using m.2.1.2)
  obtain ⟨a, ha⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun m : S => m.1) (fun m m' h => by
    have := max m; have := max m'
    exact Ideal.isCoprime_of_isMaximal (Subtype.coe_ne_coe.2 h)) fun m => x m
  refine ⟨a, fun m hm h => ?_⟩
  obtain ⟨q, hq, le⟩ := Ideal.exists_minimalPrimes_le (I := .span {(p : A)}) (J := m) (by simpa using h)
  obtain rfl : q = m := (max ⟨q, hq⟩).eq_of_le hm.ne_top le
  exact ha ⟨q, hq⟩

variable {R : Type} [CommRing R] {A : Subring R}

section Components

variable {ι : Type} [Fintype ι] {e : ι → R}

/-- Any two components of `u` come from one element of `A`. -/
@[expose] def Agrees (A : Subring R) (e : ι → R) (u : R) : Prop := ∀ i j, ∃ a ∈ A, e i * a = e i * u ∧ e j * a = e j * u

private theorem dvd_pow_of_components (sum : ∑ i, e i = 1) {c x : R} {k : ι → ℕ} (h : ∀ i, c ∣ e i * x ^ k i) {N : ℕ}
    (le : ∀ i, k i ≤ N) : c ∣ x ^ N := by
  rw [← one_mul (x ^ N), ← sum, Finset.sum_mul]
  exact Finset.dvd_sum fun i _ => (h i).trans (mul_dvd_mul_left _ (pow_dvd_pow x (le i)))

/-- Modulo `p`, such an element differs from an element of `A` by a nilpotent element. -/
private theorem Agrees.exists_dvd_pow [Module.Finite ℤ A] (he : CompleteOrthogonalIdempotents e) {u : R}
    (h : Agrees A e u) {p : ℕ} (hp : p.Prime) : ∃ a ∈ A, ∃ k, (p : R) ∣ (a - u) ^ k := by
  classical
  let I (i) : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A R (e i))
  have mem_I {i} {x : A} : x ∈ I i ↔ e i * x = 0 := by simp [I, Subring.smul_def, mul_comm]
  choose b b_mem hb using fun i => h i i
  obtain ⟨a, ha⟩ := exists_sub_mem hp fun m : Ideal A => if ex : ∃ i, I i ≤ m then ⟨b ex.choose, b_mem _⟩ else 0
  have nilpotent (i) : a - ⟨b i, b_mem i⟩ ∈ (I i ⊔ .span {(p : A)}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro m ⟨le, hm⟩
    have ex : ∃ i, I i ≤ m := ⟨i, le_sup_left.trans le⟩
    have a_near := ha m hm (le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    rw [dite_eq_left ex] at a_near
    obtain ⟨z, z_mem, hi, hj⟩ := h i ex.choose
    have near (j) (hj : e j * z = e j * u) : (⟨z, z_mem⟩ - ⟨b j, b_mem j⟩ : A) ∈ I j :=
      mem_I.2 (by simp [mul_sub, hj, (hb j).1])
    convert m.sub_mem (m.add_mem a_near ((le_sup_left.trans le) (near i hi))) (ex.choose_spec (near _ hj)) using 1
    ring
  have component (i) : ∃ k, (p : R) ∣ e i * (a - u) ^ k := by
    obtain ⟨k, hk⟩ := nilpotent i
    obtain ⟨y, hy, z, hz, sum⟩ := Submodule.mem_sup.1 hk
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 hz
    have power : (a - b i : R) ^ k = y + p * z := by simpa using congrArg Subtype.val sum.symm
    have same : e i * (a - u) = e i * (a - b i) := by rw [mul_sub, mul_sub, (hb i).1]
    refine ⟨k + 1, e i * z * (a - b i), ?_⟩
    rw [← (he.idem i).pow_succ_eq k, ← mul_pow, same, mul_pow, (he.idem i).pow_succ_eq, pow_succ, power]
    linear_combination (a - b i) * mem_I.1 hy
  choose k hk using component
  exact ⟨a, a.2, ∑ i, k i, dvd_pow_of_components he.complete hk fun i =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩

/-- If `p` does not divide its order, such a root of unity lies in `A` modulo every power of `p`. -/
theorem Agrees.exists_eq [Module.Finite ℤ A] (he : CompleteOrthogonalIdempotents e) {u : R} (h : Agrees A e u)
    {N p : ℕ} (hN : u ^ N = 1) (hp : p.Prime) (hpN : ¬p ∣ N) (c : ℕ) : ∃ a ∈ A, ∃ r, u = a + (p : R) ^ c * r := by
  obtain ⟨a, ha, k, hk⟩ := h.exists_dvd_pow he hp
  have pos : 0 < N.totient := Nat.totient_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at hpN))
  obtain ⟨r, hr⟩ := dvd_pow_sub_pow hp hk (Nat.le_mul_of_pos_left (k + c) pos)
  have fixed := (Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.2 hpN)).pow (k + c)
  rw [← pow_mul, one_pow] at fixed
  rw [pow_eq_pow_of_modEq fixed hN, pow_one] at hr
  exact ⟨_, pow_mem ha (p ^ (N.totient * (k + c))), -r, by linear_combination -hr⟩

/-- If `g` has order a power of `p` in each component, at most `W`, then `(g - 1) ^ W ∈ p R`. -/
theorem dvd_sub_one_pow_of_components (he : CompleteOrthogonalIdempotents e) {g : R} {p W : ℕ} (hp : p.Prime)
    (h : ∀ i, ∃ k, p ^ k ≤ W ∧ e i * g ^ p ^ k = e i) : (p : R) ∣ (g - 1) ^ W := by
  choose k le hk using h
  refine dvd_pow_of_components he.complete (fun i => ?_) le
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (g - 1) 1 (k i)
  rw [sub_add_cancel, one_pow] at hr
  exact ⟨-(e i * (g - 1) * r), by linear_combination hk i - e i * hr⟩

end Components

theorem mem_of_forall_prime {D : ℤ} (hD : D ≠ 0) (le : ∀ r : R, D * r ∈ A) {u : R}
    (h : ∀ p : ℕ, p.Prime → ∃ a ∈ A, ∃ r, u = a + (p : R) ^ D.natAbs.size * r) : u ∈ A := by
  have le' (r : R) : (D.natAbs : R) * r ∈ A := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    rcases abs_choice D with e | e <;> rw [e]
    exacts [le r, by simpa using le (-r)]
  have hn : D.natAbs ≠ 0 := by simpa using hD
  refine (QuotientAddGroup.eq_zero_iff (N := A.toAddSubgroup) u).1
    (AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_iff_not_exists_prime_dvd.2 fun p hp dvd => ?_))
  obtain ⟨e, n, hpn, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  obtain ⟨a, ha, r, hu⟩ := h p hp
  have lt : e ≤ D.natAbs.size := by
    have : p ^ e ≤ D.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨n, he⟩
    have := (Nat.pow_le_pow_left hp.two_le e).trans this
    exact (Nat.lt_size.2 this).le
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le lt
  have hnu : (n : R) * u ∈ A := by
    have := add_mem (mul_mem (natCast_mem A n) ha) (le' ((p : R) ^ c * r))
    rw [hu, hc]
    convert this using 1
    rw [he]
    push_cast
    ring
  exact hpn (dvd.trans (addOrderOf_dvd_of_nsmul_eq_zero ((QuotientAddGroup.eq_zero_iff (n • u)).2 (by simpa))))

/-- The ring `A + d ^ k R + q R`. -/
@[expose] def level (A : Subring R) (d q : R) (k : ℕ) : Subring R where
  carrier := {u | ∃ a ∈ A, ∃ r r', u = a + d ^ k * r + q * r'}
  mul_mem' := by
    rintro _ v ⟨a, ha, r, r', rfl⟩ ⟨b, hb, s, s', hv⟩
    exact ⟨a * b, mul_mem ha hb, a * s + r * v, a * s' + r' * v, by linear_combination a * hv⟩
  one_mem' := ⟨1, one_mem A, 0, 0, by ring⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, r, r', rfl⟩ ⟨b, hb, s, s', rfl⟩
    exact ⟨a + b, add_mem ha hb, r + s, r' + s', by ring⟩
  zero_mem' := ⟨0, zero_mem A, 0, 0, by ring⟩
  neg_mem' := by
    rintro _ ⟨a, ha, r, r', rfl⟩
    exact ⟨-a, neg_mem ha, -r, -r', by ring⟩

variable {d q : R} {k : ℕ}

/-- The class in `level k / level (k + 1)` is a homomorphism on the elements that are `1` modulo `(d, q)`. -/
theorem mul_sub_mem_level (hk : 1 ≤ k) {u v : R} (hu : u ∈ level A d q k) (hv : v ∈ level A d q k)
    (hu' : u - 1 ∈ Ideal.span {d, q}) (hv' : v - 1 ∈ Ideal.span {d, q}) : u * v - (u + v) ∈ level A d q (k + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨a, ha, r, r', rfl⟩ := hu
  obtain ⟨b, hb, s, s', rfl⟩ := hv
  obtain ⟨x, y, hx⟩ := Ideal.mem_span_pair.1 hu'
  obtain ⟨z, w, hz⟩ := Ideal.mem_span_pair.1 hv'
  exact ⟨a * b - (a + b), sub_mem (mul_mem ha hb) (add_mem ha hb), (x - d ^ j * r) * s + r * z,
    (y - r') * d ^ (j + 1) * s + (a - 1) * s' + d ^ (j + 1) * r * w + r' * (b + d ^ (j + 1) * s + q * s' - 1), by
    linear_combination -(d ^ (j + 1) * s) * hx - d ^ (j + 1) * r * hz⟩

theorem mem_level_one {u : R} (h : u - 1 ∈ Ideal.span {d, q}) : u ∈ level A d q 1 := by
  obtain ⟨x, y, hx⟩ := Ideal.mem_span_pair.1 h
  exact ⟨1, one_mem A, x, y, by linear_combination -hx⟩

theorem of_mem_level {p : R} {W c : ℕ} (h : p ∣ d ^ W) {u : R} (hu : u ∈ level A d (p ^ c) (W * c)) :
    ∃ a ∈ A, ∃ r, u = a + p ^ c * r := by
  obtain ⟨a, ha, r, r', rfl⟩ := hu
  obtain ⟨s, hs⟩ := h
  exact ⟨a, ha, s ^ c * r + r', by rw [pow_mul, hs]; ring⟩

/-- The same for products of powers. -/
theorem comb_sub_mem_level {R V κ : Type} [CommRing R] [AddCommGroup V] [Fintype κ] {A : Subring R} {d q : R}
    {k : ℕ} (hk : 1 ≤ k) {f : V → R} (add : ∀ y z, f (y + z) = f y * f z) (zero : f 0 = 1)
    (one : ∀ z, f z - 1 ∈ Ideal.span {d, q}) {S : Submodule ℤ V} (hS : ∀ z ∈ S, f z ∈ level A d q k) {g : κ → V}
    (hg : ∀ j, g j ∈ S) (y : κ → ℤ) : f (latticePoint g y) - ∑ j, y j • f (g j) ∈ level A d q (k + 1) := by
  have key {y z} (hy : y ∈ S) (hz : z ∈ S) := mul_sub_mem_level hk (hS y hy) (hS z hz) (one y) (one z)
  let T : AddSubgroup (V × R) :=
    { carrier := {p | p.1 ∈ S ∧ f p.1 - p.2 ∈ level A d q (k + 1)}
      add_mem' := fun {a c} ha hc => ⟨add_mem ha.1 hc.1, by
        convert add_mem (add_mem (key ha.1 hc.1) ha.2) hc.2 using 1
        simp only [Prod.fst_add, Prod.snd_add, add]; ring⟩
      zero_mem' := ⟨zero_mem _, by simp [zero]⟩
      neg_mem' := fun {a} ha => ⟨neg_mem ha.1, by
        have := key ha.1 (neg_mem ha.1)
        rw [← add, add_neg_cancel, zero] at this
        convert sub_mem (sub_mem (one_mem _) this) ha.2 using 1
        simp only [Prod.fst_neg, Prod.snd_neg]; ring⟩ }
  have : ∑ j, y j • (g j, f (g j)) ∈ T := sum_mem fun j _ => zsmul_mem (show _ ∧ _ from ⟨hg j, by simp⟩) _
  simpa [Prod.fst_sum, Prod.snd_sum, latticePoint_apply] using this.2

/-! ### The `p`-part of an exponent -/

/-- A number that is `1` modulo `p ^ W` and `0` modulo `l ^ W` for the other primes `l ≤ W`. -/
@[expose] def partExp (W p : ℕ) : ℤ :=
  let a := (((List.range (W + 1)).filter fun l => l.Prime ∧ l ≠ p).prod) ^ W
  a * Nat.gcdA a (p ^ W)

variable {W p : ℕ}

/-- The product of the primes up to `W` other than `p`, to the power `W`. -/
private def rest (W p : ℕ) : ℕ := (((List.range (W + 1)).filter fun l => l.Prime ∧ l ≠ p).prod) ^ W

private theorem coprime_rest (hp : p.Prime) (W : ℕ) : p.Coprime (rest W p) := by
  refine Nat.Coprime.pow_right _ (Nat.coprime_list_prod_right_iff.2 fun l hl => ?_)
  simp only [List.mem_filter, decide_eq_true_eq] at hl
  exact (Nat.coprime_primes hp hl.2.1).2 hl.2.2.symm

private theorem exists_dvd_rest (hp : p.Prime) {w : ℕ} (pos : 0 < w) (le : w ≤ W) :
    ∃ e, p ^ e ≤ W ∧ w ∣ rest W p * p ^ e := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' p hp.ne_one
  have m0 : 0 < m := Nat.pos_of_mul_pos_left pos
  have mW : m ≤ W := (Nat.le_mul_of_pos_left _ (pow_pos hp.pos e)).trans le
  refine ⟨e, (Nat.le_mul_of_pos_right _ m0).trans le, mul_comm (p ^ e) m ▸ Nat.mul_dvd_mul_right ?_ _⟩
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun l k hl hk => ?_
  rcases k with _ | k
  · simp
  have hlm : l ∣ m := (dvd_pow_self l k.succ_ne_zero).trans hk
  refine (pow_dvd_pow l ?_).trans (pow_dvd_pow_of_dvd (List.dvd_prod ?_) W)
  · exact (Nat.lt_pow_self hl.one_lt).le.trans ((Nat.le_of_dvd m0 hk).trans mW)
  · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd m0 hlm).trans mW), hl, fun e => hm (e ▸ hlm)⟩

theorem exists_dvd_mul_one_sub_partExp (hp : p.Prime) (W : ℕ) :
    ∃ N : ℕ, ¬p ∣ N ∧ ∀ w : ℕ, 0 < w → w ≤ W → (w : ℤ) ∣ N * (1 - partExp W p) := by
  refine ⟨rest W p, hp.coprime_iff_not_dvd.1 (coprime_rest hp W), fun w pos le => ?_⟩
  obtain ⟨e, he, hw⟩ := exists_dvd_rest hp pos le
  have h := Nat.gcd_eq_gcd_ab (rest W p) (p ^ W)
  rw [((coprime_rest hp W).pow_left W).symm.gcd_eq_one] at h
  refine (Int.natCast_dvd_natCast.2 (hw.trans (Nat.mul_dvd_mul_left _
    (pow_dvd_pow p ((Nat.lt_pow_self hp.one_lt).le.trans he))))).trans ⟨Nat.gcdB (rest W p) (p ^ W), ?_⟩
  have e : partExp W p = rest W p * Nat.gcdA (rest W p) (p ^ W) := rfl
  push_cast at h ⊢
  linear_combination (rest W p : ℤ) * h - (rest W p : ℤ) * e

theorem exists_dvd_partExp_mul (hp : p.Prime) {w : ℕ} (pos : 0 < w) (le : w ≤ W) :
    ∃ e, p ^ e ≤ W ∧ (w : ℤ) ∣ partExp W p * (p ^ e : ℕ) := by
  obtain ⟨e, he, hw⟩ := exists_dvd_rest hp pos le
  refine ⟨e, he, (Int.natCast_dvd_natCast.2 hw).trans ?_⟩
  rw [Nat.cast_mul]
  exact mul_dvd_mul_right (dvd_mul_right _ _) _

end QL.LS

/-! ## The rings `e A` -/

namespace QL.LS.Unity

open scoped Pointwise

/-- An idempotent `e`, and a root of unity that generates `μ(e A)` and is `1` in the other components, with its
order. -/
structure Cyclic (K : Type) where
  /-- The idempotent `e`. -/
  idem : K
  /-- The root of unity. -/
  gen : K
  /-- Its order. -/
  period : ℕ

variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {s : ℕ} (C : Fin s → Cyclic K)

/-! ### The algorithm -/

/-- The root of unity with the exponents `x`. -/
@[expose] def root (x : Vec s) : K := ∏ i, (C i).gen ^ (x i % (C i).period).toNat

/-- The multiples of the orders. -/
@[expose] def periodVec (i : Fin s) : Vec s := Pi.single i (C i).period

open Classical in
/-- The exponents for which the components `i ≠ j` come from one element of `A`. -/
@[expose] noncomputable def pairLattice (i j : Fin s) : Submodule ℤ (Vec s) :=
  let pairs : List (Vec s) := (List.range (C i).period ×ˢ List.range (C j).period).map fun a =>
    Pi.single i (a.1 : ℤ) + Pi.single j (a.2 : ℤ)
  let both := (C i).idem + (C j).idem
  let agreeing := pairs.filter fun x => both * root C x ∈ Submodule.span (order K) {both}
  let others : List (Vec s) := List.ofFn fun k => if k = i ∨ k = j then periodVec C k else Pi.single k 1
  .span ℤ {x | x ∈ agreeing ++ others}

/-- The exponents for which any two components come from one element of `A`. -/
@[expose] noncomputable def agreeing : Submodule ℤ (Vec s) :=
  ((List.finRange s ×ˢ List.finRange s).filter fun k => k.1 ≠ k.2).foldl (fun H k => H ⊓ pairLattice C k.1 k.2) ⊤

/-- The ring `R` as an `A`-module. -/
@[expose] def productFrac : Submodule (order K) K := .span _ (Set.range fun i => (C i).idem)

variable (K) in
/-- A bound for the orders. -/
abbrev periodBound : ℕ := 2 * rank K ^ 2

variable (K) in
/-- The number `c` of bits of the discriminant `D` of `A`; we have `D R ⊆ A`. -/
noncomputable abbrev discBits : ℕ := (disc (tab (basisZ K))).natAbs.size

/-- The `p`-part of the root of unity with the exponents `x`. -/
@[expose] def primePart (p : ℕ) (x : Vec s) : K := root C (partExp (periodBound K) p • x)

/-- `A + d ^ k R + p ^ c R` for `d = g - 1`, where `g` has generators of the `p`-parts as components. -/
@[expose] noncomputable def levelFrac (p k : ℕ) : Submodule (order K) K :=
  1 ⊔ (primePart C p 1 - 1) ^ k • productFrac C ⊔ (p : K) ^ discBits K • productFrac C

/-- The elements `∑ y h • h` of `H`, where `h` runs through a basis of `H`, such that `∑ y h • val h ∈ N`. -/
@[expose]
noncomputable def refine (val : Vec s → K) (N : Submodule ℤ K) (H : Submodule ℤ (Vec s)) : Submodule ℤ (Vec s) :=
  (N.comap (latticePoint fun j => val (zgen H j))).map (latticePoint (zgen H))

/-- The passage from level `k` to level `k + 1` at the prime `p`. -/
@[expose] noncomputable def levelStep (H : Submodule ℤ (Vec s)) (k : ℕ × ℕ) : Submodule ℤ (Vec s) :=
  refine (primePart C k.1) ((levelFrac C k.1 (k.2 + 1)).restrictScalars ℤ) H

variable (K) in
/-- The pairs `(p, k)`, in lexicographic order. -/
@[expose] noncomputable def levels : List (ℕ × ℕ) :=
  (List.range (periodBound K + 1)).filter Nat.Prime ×ˢ List.range' 1 (periodBound K * discBits K)

/-- The exponents of the roots of unity that lie in `A`. -/
@[expose] noncomputable def exponents : Submodule ℤ (Vec s) := (levels K).foldl (levelStep C) (agreeing C)

/-! ### The ring `R` and its roots of unity -/

/-- `C` lists orthogonal idempotents `e` with sum `1` and roots of unity of the rings `e A`. -/
structure Model : Prop where
  complete : CompleteOrthogonalIdempotents fun i => (C i).idem
  gen_mem : ∀ i, ∃ a ∈ order K, (C i).idem * a = (C i).idem * (C i).gen
  idem_mul_gen : ∀ i j, i ≠ j → (C i).idem * (C j).gen = (C i).idem
  orderOf_gen : ∀ i, orderOf (C i).gen = (C i).period
  pos : ∀ i, 0 < (C i).period
  le : ∀ i, (C i).period ≤ periodBound K

/-- The ring `R`. -/
@[expose] def product : Subring K where
  carrier := {x | ∀ i, ∃ a ∈ order K, (C i).idem * a = (C i).idem * x}
  mul_mem' {x y} hx hy i := by
    obtain ⟨a, ha, ea⟩ := hx i
    obtain ⟨b, hb, eb⟩ := hy i
    exact ⟨a * b, mul_mem ha hb, by linear_combination b * ea + x * eb⟩
  one_mem' _ := ⟨1, one_mem _, rfl⟩
  add_mem' hx hy i := by
    obtain ⟨a, ha, ea⟩ := hx i
    obtain ⟨b, hb, eb⟩ := hy i
    exact ⟨a + b, add_mem ha hb, by linear_combination ea + eb⟩
  zero_mem' _ := ⟨0, zero_mem _, rfl⟩
  neg_mem' hx i := by
    obtain ⟨a, ha, ea⟩ := hx i
    exact ⟨-a, neg_mem ha, by linear_combination -ea⟩

/-- The order `A` as a subring of `R`. -/
abbrev inner : Subring (product C) := (order K).comap (product C).subtype

instance : Module.Finite ℤ (inner C) :=
  .of_injective (((product C).subtype.restrict (inner C) (order K) fun _ h => h).toIntAlgHom.toLinearMap)
    fun _ _ e => Subtype.ext (Subtype.ext (congrArg (Subtype.val : order K → K) e))

variable {C} {x y : Vec s} {i j : Fin s}

omit [StarRing K] [Algebra ℚ K] [CMOrder K] in
theorem refine_eq {val : Vec s → K} {N : Submodule ℤ K} {H H' : Submodule ℤ (Vec s)}
    (iff : ∀ y, latticePoint (fun j => val (zgen H j)) y ∈ N ↔ latticePoint (zgen H) y ∈ H') :
    refine val N H = H ⊓ H' := by
  refine le_antisymm ?_ fun x ⟨mem, mem'⟩ => ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨(isBasis_zgen (Submodule.FG.of_finite)).latticePoint_mem y, (iff y).1 hy⟩
  · have coord := (isBasis_zgen (Submodule.FG.of_finite)).latticePoint_intSolve mem
    exact ⟨_, (iff _).2 (coord.symm ▸ mem'), coord⟩

omit [StarRing K] [Algebra ℚ K] [CMOrder K] in
theorem refine_le {val : Vec s → K} {N : Submodule ℤ K} {H : Submodule ℤ (Vec s)} : refine val N H ≤ H := by
  rintro _ ⟨y, -, rfl⟩
  exact (isBasis_zgen (Submodule.FG.of_finite)).latticePoint_mem y

private theorem mem_foldl_inf {x : Vec s} (l : List (Fin s × Fin s)) (H) :
    x ∈ l.foldl (fun H k => H ⊓ pairLattice C k.1 k.2) H ↔ x ∈ H ∧ ∀ k ∈ l, x ∈ pairLattice C k.1 k.2 := by
  induction l generalizing H <;> simp_all [and_assoc]

theorem agreeing_le {i j : Fin s} (ne : i ≠ j) : agreeing C ≤ pairLattice C i j :=
  fun _ hx => ((mem_foldl_inf ..).1 hx).2 (i, j) (by simp [ne])

theorem exponents_le_agreeing : exponents C ≤ agreeing C :=
  List.foldlRecOn (motive := (· ≤ agreeing C)) _ _ le_rfl fun _ le _ _ => refine_le.trans le

namespace Model

variable (h : Model C)
include h

theorem idem_sq (i) : (C i).idem * (C i).idem = (C i).idem := h.complete.idem i

theorem idem_mul_idem (ne : i ≠ j) : (C i).idem * (C j).idem = 0 := h.complete.ortho ne

private theorem idem_mem (j) : (C j).idem ∈ product C := fun i => by
  obtain rfl | ne := eq_or_ne i j
  exacts [⟨1, one_mem _, by rw [mul_one, h.idem_sq]⟩, ⟨0, zero_mem _, by rw [mul_zero, h.idem_mul_idem ne]⟩]

private theorem gen_mem_product (j) : (C j).gen ∈ product C := fun i => by
  obtain rfl | ne := eq_or_ne i j
  exacts [h.gen_mem i, ⟨1, one_mem _, by rw [mul_one, h.idem_mul_gen i j ne]⟩]

/-- The idempotents as elements of `R`. -/
private def idemR (i : Fin s) : product C := ⟨_, h.idem_mem i⟩

private theorem completeR : CompleteOrthogonalIdempotents h.idemR where
  idem i := Subtype.ext (h.idem_sq i)
  ortho _ _ ne := Subtype.ext (h.idem_mul_idem ne)
  complete := Subtype.ext (by simpa [idemR] using h.complete.complete)

/-- The generators as units of `R`. -/
private def unit (i : Fin s) : (product C)ˣ :=
  .ofPowEqOne ⟨_, h.gen_mem_product i⟩ _ (Subtype.ext (h.orderOf_gen i ▸ pow_orderOf_eq_one _)) (h.pos i).ne'

private theorem orderOf_unit (i) : orderOf (h.unit i) = (C i).period := by
  rw [← orderOf_units, ← orderOf_injective (product C).subtype.toMonoidHom Subtype.val_injective]
  exact h.orderOf_gen i

/-- The root of unity with the exponents `x`, in `R`. -/
private def rootR (x : Vec s) : product C := (∏ i, h.unit i ^ x i :)

private theorem coe_rootR (x : Vec s) : (h.rootR x : K) = root C x := by
  have reduce (i) : h.unit i ^ x i = h.unit i ^ (x i % (C i).period).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (mod_cast (h.pos i).ne')), ← h.orderOf_unit,
      zpow_mod_orderOf]
  rw [rootR, Finset.prod_congr rfl fun i _ => reduce i]
  simp [root, unit]

private theorem rootR_add (x y : Vec s) : h.rootR (x + y) = h.rootR x * h.rootR y := by
  simp [rootR, zpow_add, Finset.prod_mul_distrib]

private theorem rootR_eq_one (dvd : ∀ i, ((C i).period : ℤ) ∣ x i) : h.rootR x = 1 := by
  rw [rootR, Finset.prod_eq_one fun i _ => orderOf_dvd_iff_zpow_eq_one.1 (h.orderOf_unit i ▸ dvd i), Units.val_one]

private theorem rootR_zero : h.rootR 0 = 1 := h.rootR_eq_one fun _ => dvd_zero _

private theorem rootR_nsmul (k : ℕ) (x : Vec s) : h.rootR (k • x) = h.rootR x ^ k := by
  induction k with
  | zero => rw [zero_smul, rootR_zero, pow_zero]
  | succ k ih => rw [succ_nsmul, rootR_add, ih, pow_succ]

private theorem rootR_single (i) (a : ℕ) : (h.rootR (Pi.single i a) : K) = (C i).gen ^ a := by
  rw [rootR, Finset.prod_eq_single i (fun j _ ne => by simp [ne]) (by simp)]
  simp [unit]

theorem idem_mul_root (i) (x : Vec s) :
    (C i).idem * root C x = (C i).idem * (C i).gen ^ (x i % (C i).period).toNat := by
  have other (j) (hj : j ∈ Finset.univ.erase i) (k : ℕ) : (C i).idem * (C j).gen ^ k = (C i).idem := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, h.idem_mul_gen i j (Finset.ne_of_mem_erase hj).symm]
  rw [root, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_left_comm, mul_comm]
  congr 1
  exact Finset.prod_induction _ (fun z => (C i).idem * z = (C i).idem)
    (fun a b ha hb => by rw [← mul_assoc, ha, hb]) (mul_one _) fun j hj => other j hj _

theorem isOfFinOrder_root (x : Vec s) : IsOfFinOrder (root C x) :=
  Finset.prod_induction _ IsOfFinOrder (fun _ _ => .mul) .one fun i _ =>
    (orderOf_pos_iff.1 (h.orderOf_gen i ▸ h.pos i)).pow

private theorem idemR_mul_rootR (same : x i ≡ y i [ZMOD (C i).period]) :
    h.idemR i * h.rootR x = h.idemR i * h.rootR y :=
  Subtype.ext (by simp only [idemR, Subring.coe_mul, coe_rootR, h.idem_mul_root, same.eq])

/-- The exponents of the roots of unity in `S`. -/
private def expIn (S : Submonoid (product C)) : Submodule ℤ (Vec s) :=
  AddSubgroup.toIntSubmodule
    { carrier := {x | h.rootR x ∈ S}
      add_mem' hx hy := by simpa only [Set.mem_ofPred_eq, rootR_add] using S.mul_mem hx hy
      zero_mem' := by simpa only [Set.mem_ofPred_eq, rootR_zero] using S.one_mem
      neg_mem' {x} hx := by
        have pos : 1 ≤ ∏ i, (C i).period := Finset.prod_pos fun i _ => h.pos i
        have period : h.rootR ((∏ i, (C i).period) • -x) = 1 := h.rootR_eq_one fun i =>
          (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))).mul_right _
        have split : -x = (∏ i, (C i).period - 1) • x + (∏ i, (C i).period) • -x := by
          rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ, Nat.cast_sub pos]
          module
        rw [Set.mem_ofPred_eq, split, rootR_add, period, mul_one, rootR_nsmul]
        exact S.pow_mem hx _ }

private theorem mem_expIn {S : Submonoid (product C)} : x ∈ h.expIn S ↔ h.rootR x ∈ S := .rfl

/-! ### The conditions on pairs of components -/

variable (C i j) in
/-- The elements whose components `i` and `j` come from one element of `A`. -/
private def pairMonoid : Submonoid (product C) where
  carrier := {u | ∃ a ∈ order K, (C i).idem * a = (C i).idem * u ∧ (C j).idem * a = (C j).idem * u}
  mul_mem' {u v} := fun ⟨a, ha, hi, hj⟩ ⟨b, hb, hi', hj'⟩ => ⟨a * b, mul_mem ha hb,
    by push_cast; linear_combination b * hi + u * hi', by push_cast; linear_combination b * hj + u * hj'⟩
  one_mem' := ⟨1, one_mem _, rfl, rfl⟩

private theorem mem_span_iff (ne : i ≠ j) :
    ((C i).idem + (C j).idem) * root C x ∈ Submodule.span (order K) {(C i).idem + (C j).idem} ↔
      x ∈ h.expIn (pairMonoid C i j) := by
  rw [Submodule.mem_span_singleton, ← h.coe_rootR]
  refine ⟨fun ⟨a, e⟩ => ⟨a, a.2, ?_, ?_⟩, fun ⟨a, ha, hi, hj⟩ => ⟨⟨a, ha⟩, ?_⟩⟩
  all_goals rw [Subring.smul_def, smul_eq_mul] at *
  · linear_combination (C i).idem * e - (a - h.rootR x) * (h.idem_sq i + h.idem_mul_idem ne)
  · linear_combination (C j).idem * e - (a - h.rootR x) * (h.idem_sq j + h.idem_mul_idem ne)
  · linear_combination hi + hj

private theorem pairLattice_le (ne : i ≠ j) : pairLattice C i j ≤ h.expIn (pairMonoid C i j) := by
  classical
  refine Submodule.span_le.2 fun x hx => ?_
  rcases List.mem_append.1 hx with hx | hx
  · exact (h.mem_span_iff ne).1 (of_decide_eq_true (List.mem_filter.1 hx).2)
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
  refine h.mem_expIn.2 ?_
  split_ifs with hk
  · rw [h.rootR_eq_one fun l => by by_cases e : l = k <;> simp [periodVec, e]]
    exact one_mem _
  · have single : (h.rootR (Pi.single k 1) : K) = (C k).gen := by simpa using h.rootR_single k 1
    rw [not_or] at hk
    exact ⟨1, one_mem _, by rw [single, h.idem_mul_gen i k (Ne.symm hk.1), mul_one],
      by rw [single, h.idem_mul_gen j k (Ne.symm hk.2), mul_one]⟩

private theorem pairLattice_eq (ne : i ≠ j) : pairLattice C i j = h.expIn (pairMonoid C i j) := by
  classical
  refine le_antisymm (h.pairLattice_le ne) fun x hx => ?_
  have pos (k) : (0 : ℤ) < (C k).period := mod_cast h.pos k
  have cast (k) : ((x k % (C k).period).toNat : ℤ) = x k % (C k).period :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (pos k).ne')
  have lt (k) : (x k % (C k).period).toNat ∈ List.range (C k).period :=
    List.mem_range.2 (by exact_mod_cast (cast k).trans_lt (Int.emod_lt_of_pos (x k) (pos k)))
  let y : Vec s := Pi.single i ((x i % (C i).period).toNat : ℤ) + Pi.single j ((x j % (C j).period).toNat : ℤ)
  have diff_mem : x - y ∈ pairLattice C i j := by
    have diff : x - y = ∑ k, (if k = i ∨ k = j then x k / (C k).period else x k) •
        if k = i ∨ k = j then periodVec C k else Pi.single k 1 := by
      ext l
      rw [Finset.sum_apply, Finset.sum_eq_single l (fun k _ ne => by split <;> simp [periodVec, ne.symm]) (by simp)]
      by_cases hi : l = i <;> by_cases hj : l = j <;> simp_all [y, periodVec, Int.emod_def, mul_comm]
    rw [diff]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span (List.mem_append_right _ (List.mem_ofFn.2 ⟨k, rfl⟩)))
  have y_mem : y ∈ h.expIn (pairMonoid C i j) := by simpa using sub_mem hx (h.pairLattice_le ne diff_mem)
  have listed : y ∈ pairLattice C i j := Submodule.subset_span (List.mem_append_left _ (List.mem_filter.2
    ⟨List.mem_map.2 ⟨(_, _), List.pair_mem_product.2 ⟨lt i, lt j⟩, rfl⟩,
      decide_eq_true ((h.mem_span_iff ne).2 y_mem)⟩))
  simpa using add_mem diff_mem listed

private theorem mem_agreeing : x ∈ agreeing C ↔ Agrees (inner C) h.idemR (h.rootR x) := by
  have pair (i j) : h.rootR x ∈ pairMonoid C i j ↔
      ∃ a ∈ inner C, h.idemR i * a = h.idemR i * h.rootR x ∧ h.idemR j * a = h.idemR j * h.rootR x :=
    ⟨fun ⟨a, ha, hi, hj⟩ => ⟨⟨a, fun _ => ⟨a, ha, rfl⟩⟩, ha, Subtype.ext hi, Subtype.ext hj⟩,
      fun ⟨a, ha, hi, hj⟩ => ⟨a, ha, congrArg Subtype.val hi, congrArg Subtype.val hj⟩⟩
  rw [agreeing, mem_foldl_inf]
  refine ⟨fun ⟨_, all⟩ i j => (pair i j).1 ?_, fun all => ⟨trivial, fun k hk => ?_⟩⟩
  · obtain rfl | ne := eq_or_ne i j
    · obtain ⟨a, ha, e⟩ := (h.rootR x).2 i
      exact ⟨a, ha, e, e⟩
    · exact h.mem_expIn.1 (h.pairLattice_eq ne ▸ all (i, j) (by simp [ne]))
  · rw [h.pairLattice_eq (of_decide_eq_true (List.mem_filter.1 hk).2)]
    exact (pair ..).2 (all ..)

/-! ### The conditions at the small primes -/

variable {p k : ℕ} {H : Submodule ℤ (Vec s)}

/-- The `p`-part, in `R`. -/
private def partR (h : Model C) (p : ℕ) (x : Vec s) : product C := h.rootR (partExp (periodBound K) p • x)

/-- The ring `A + d ^ k R + p ^ c R`. -/
private noncomputable abbrev levelRing (h : Model C) (p k : ℕ) : Subring (product C) :=
  level (inner C) (h.partR p 1 - 1) ((p : product C) ^ discBits K) k

private theorem coe_partR (x : Vec s) : (h.partR p x : K) = primePart C p x := h.coe_rootR _

private theorem mem_productFrac {z : K} : z ∈ productFrac C ↔ z ∈ product C := by
  rw [productFrac, Submodule.span_range_eq_iSup]
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · induction hz using Submodule.iSup_induction' with
    | mem i z hz =>
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
      exact mul_mem (fun _ => ⟨a, a.2, rfl⟩) (h.idem_mem i)
    | zero => exact zero_mem _
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
  · rw [← one_mul z, ← h.complete.complete, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ?_
    obtain ⟨a, ha, e⟩ := hz i
    exact Submodule.mem_span_singleton.2 ⟨⟨a, ha⟩, (mul_comm ..).trans e⟩

private theorem mem_levelFrac {z : product C} : (z : K) ∈ levelFrac C p k ↔ z ∈ h.levelRing p k := by
  simp only [levelFrac, Submodule.mem_sup, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_one,
    h.mem_productFrac, ← h.coe_partR]
  constructor
  · rintro ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨r, hr, rfl⟩, rfl⟩, _, ⟨r', hr', rfl⟩, e⟩
    exact ⟨⟨a, fun _ => ⟨a, a.2, rfl⟩⟩, a.2, ⟨r, hr⟩, ⟨r', hr'⟩, Subtype.ext e.symm⟩
  · rintro ⟨a, ha, r, r', rfl⟩
    exact ⟨_, ⟨_, ⟨⟨a, ha⟩, rfl⟩, _, ⟨r, r.2, rfl⟩, rfl⟩, _, ⟨r', r'.2, rfl⟩, rfl⟩

private theorem partR_sub_one (x : Vec s) :
    h.partR p x - 1 ∈ Ideal.span {h.partR p 1 - 1, (p : product C) ^ discBits K} := by
  refine Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) (Ideal.mem_span_singleton.2 ?_)
  have pos (i) : (0 : ℤ) < (C i).period := mod_cast h.pos i
  have component (i) : h.idemR i * h.partR p x = h.idemR i * h.partR p 1 ^ (x i % (C i).period).toNat := by
    rw [partR, partR, ← rootR_nsmul]
    refine h.idemR_mul_rootR ?_
    simpa [Int.toNat_of_nonneg (Int.emod_nonneg _ (pos i).ne'), mul_comm] using
      (Int.mod_modEq (x i) _).symm.mul_left (partExp (periodBound K) p)
  have dvd (i) : h.partR p 1 - 1 ∣ h.idemR i * (h.partR p x - 1) := by
    rw [mul_sub, component, ← mul_sub]
    exact (sub_one_dvd_pow_sub_one ..).mul_left _
  simpa [← Finset.sum_mul, h.completeR.complete] using Finset.dvd_sum fun i (_ : i ∈ Finset.univ) => dvd i

/-- The exponents whose `p`-part lies in the ring of level `k`. -/
private noncomputable def atLevel (h : Model C) (p k : ℕ) : Submodule ℤ (Vec s) :=
  (h.expIn (h.levelRing p k).toSubmonoid).comap (LinearMap.lsmul ℤ _ (partExp (periodBound K) p))

private theorem mem_atLevel : x ∈ h.atLevel p k ↔ h.partR p x ∈ h.levelRing p k := .rfl

private theorem levelStep_eq (hk : 1 ≤ k) (le : H ≤ h.atLevel p k) :
    levelStep C H (p, k) = H ⊓ h.atLevel p (k + 1) := by
  refine refine_eq fun y => ?_
  have additive := comb_sub_mem_level hk (f := h.partR p) (fun y z => by rw [partR, smul_add, rootR_add]; rfl)
    (by rw [partR, smul_zero, rootR_zero]) h.partR_sub_one (S := H) (fun _ hz => le hz)
    (isBasis_zgen (Submodule.FG.of_finite)).mem y
  have value : latticePoint (fun j => primePart C p (zgen H j)) y = (∑ j, y j • h.partR p (zgen H j) : product C) := by
    simp [latticePoint_apply, coe_partR]
  rw [value, Submodule.restrictScalars_mem, h.mem_levelFrac, mem_atLevel]
  exact ⟨fun mem => by simpa using add_mem additive mem, fun mem => by simpa using sub_mem mem additive⟩

private theorem atLevel_succ_le : h.atLevel p (k + 1) ≤ h.atLevel p k := fun _ ⟨a, ha, r, r', e⟩ =>
  ⟨a, ha, (h.partR p 1 - 1) * r, r', e.trans (by ring)⟩

private theorem foldl_prime (H) (k : ℕ) :
    (List.range' 1 k).foldl (fun H k => levelStep C H (p, k)) H = H ⊓ h.atLevel p (k + 1) := by
  induction k with
  | zero => exact (inf_eq_left.2 fun x _ => mem_level_one (h.partR_sub_one x)).symm
  | succ k ih =>
    rw [List.range'_1_concat, List.foldl_concat, ih, add_comm 1 k, h.levelStep_eq (by omega) inf_le_right, inf_assoc,
      inf_eq_right.2 h.atLevel_succ_le]

private theorem mem_foldl_levels (l : List ℕ) (H) :
    x ∈ (l ×ˢ List.range' 1 k).foldl (levelStep C) H ↔ x ∈ H ∧ ∀ p ∈ l, x ∈ h.atLevel p (k + 1) := by
  induction l generalizing H with
  | nil => simp
  | cons p l ih => simp [List.product_cons, List.foldl_map, ih, h.foldl_prime, and_assoc]

private theorem rootR_pow_eq_one {N : ℕ} {e : ℤ} (hN : ∀ w : ℕ, 0 < w → w ≤ periodBound K → (w : ℤ) ∣ N * e)
    (x : Vec s) : h.rootR (e • x) ^ N = 1 := by
  rw [← rootR_nsmul]
  exact h.rootR_eq_one fun i => by simpa [← mul_assoc] using (hN _ (h.pos i) (h.le i)).mul_right (x i)

/-- The part of order prime to `p` lies in `A + p ^ c R`. -/
private theorem exists_coprimePart (hp : p.Prime) (hx : x ∈ agreeing C) : ∃ a ∈ inner C, ∃ r,
    h.rootR ((1 - partExp (periodBound K) p) • x) = a + (p : product C) ^ discBits K * r := by
  obtain ⟨N, hpN, hN⟩ := exists_dvd_mul_one_sub_partExp hp (periodBound K)
  exact (h.mem_agreeing.1 (Submodule.smul_mem _ _ hx)).exists_eq h.completeR (h.rootR_pow_eq_one hN x) hp hpN _

/-- The `p`-part lies in `A + p ^ c R` at the last level. -/
private theorem exists_primePart (hp : p.Prime) (hx : x ∈ h.atLevel p (periodBound K * discBits K)) :
    ∃ a ∈ inner C, ∃ r, h.partR p x = a + (p : product C) ^ discBits K * r := by
  refine of_mem_level (dvd_sub_one_pow_of_components h.completeR hp fun i => ?_) hx
  obtain ⟨e, he, dvd⟩ := exists_dvd_partExp_mul hp (h.pos i) (h.le i)
  refine ⟨e, he, ?_⟩
  rw [partR, ← rootR_nsmul, h.idemR_mul_rootR (y := 0), rootR_zero, mul_one]
  simpa [Int.modEq_zero_iff_dvd, mul_comm] using dvd

private theorem disc_mul_mem_inner (r : product C) : disc (tab (basisZ K)) * r ∈ inner C := by
  rw [← one_mul r, ← h.completeR.complete, Finset.sum_mul, Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨a, ha, e⟩ := r.2 i
  simpa [idemR, e, mul_assoc] using mul_mem (disc_mul_mem_of_idem (h.idem_sq i)) ha

theorem disc_mul_mem_of_productFrac {z : K} (hz : z ∈ productFrac C) : disc (tab (basisZ K)) * z ∈ order K :=
  h.disc_mul_mem_inner ⟨z, h.mem_productFrac.1 hz⟩

theorem one_le_productFrac : 1 ≤ productFrac C := by
  rintro _ ⟨a, rfl⟩
  exact h.mem_productFrac.2 fun _ => ⟨a, a.2, by simp [Subring.smul_def]⟩

theorem levelFrac_le : levelFrac C p k ≤ productFrac C := by
  have smul_le (u : product C) : (u : K) • productFrac C ≤ productFrac C := by
    rintro _ ⟨z, hz, rfl⟩
    exact h.mem_productFrac.2 (mul_mem u.2 (h.mem_productFrac.1 hz))
  refine sup_le (sup_le h.one_le_productFrac ?_) ?_
  · simpa [h.coe_partR] using smul_le ((h.partR p 1 - 1) ^ k)
  · simpa using smul_le (p ^ discBits K)

theorem disc_mul_gen_mem (i) : disc (tab (basisZ K)) * (C i).gen ∈ order K :=
  h.disc_mul_mem_inner ⟨_, h.gen_mem_product i⟩

theorem disc_mul_root_mem (x : Vec s) : disc (tab (basisZ K)) * root C x ∈ order K :=
  h.coe_rootR x ▸ h.disc_mul_mem_inner (h.rootR x)

private theorem rootR_mem (hx : x ∈ agreeing C)
    (small : ∀ p, p.Prime → p ≤ periodBound K → x ∈ h.atLevel p (periodBound K * discBits K)) :
    h.rootR x ∈ inner C := by
  refine mem_of_forall_prime (disc_ne_zero (b := basisZ K)) h.disc_mul_mem_inner fun p hp => ?_
  by_cases le : p ≤ periodBound K
  · obtain ⟨a, ha, r, e⟩ := h.exists_coprimePart hp hx
    obtain ⟨a', ha', r', e'⟩ := h.exists_primePart hp (small p hp le)
    have split : h.rootR x = h.partR p x * h.rootR ((1 - partExp (periodBound K) p) • x) := by
      rw [partR, ← rootR_add, ← add_smul, add_sub_cancel, one_smul]
    exact ⟨a' * a, mul_mem ha' ha, r' * a + a' * r + p ^ discBits K * r * r', by rw [split, e, e']; ring⟩
  · have one := h.rootR_pow_eq_one (N := (periodBound K).factorial) (e := 1)
      (fun w pos le => by simpa using Int.natCast_dvd_natCast.2 (Nat.dvd_factorial pos le)) x
    rw [one_smul] at one
    exact (h.mem_agreeing.1 hx).exists_eq h.completeR one hp ((Nat.Prime.dvd_factorial hp).not.2 le) _

theorem mem_exponents : x ∈ exponents C ↔ root C x ∈ order K := by
  rw [exponents, levels, h.mem_foldl_levels, ← h.coe_rootR]
  refine ⟨fun ⟨hx, small⟩ => h.rootR_mem hx fun p hp le => h.atLevel_succ_le (small p (by simp [hp]; omega)),
    fun mem => ⟨h.mem_agreeing.2 fun _ _ => ⟨_, mem, rfl, rfl⟩, fun p _ => ?_⟩⟩
  have part_mem : h.partR p x ∈ inner C := (h.expIn (inner C).toSubmonoid).smul_mem _ mem
  exact ⟨_, part_mem, 0, 0, by rw [mul_zero, mul_zero, add_zero, add_zero]; rfl⟩

theorem smul_mem_exponents (x : Vec s) : ((∏ i, (C i).period : ℕ) : ℤ) • x ∈ exponents C := by
  rw [h.mem_exponents, ← h.coe_rootR, h.rootR_eq_one fun i =>
    (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))).mul_right _]
  exact one_mem _

/-- The roots of unity of a basis of `H` generate all those with exponents in `H`. -/
theorem root_mem_closure (hx : x ∈ H) : root C x ∈ Submonoid.closure (Set.range fun j => root C (zgen H j)) := by
  have le : H ≤ h.expIn ((Submonoid.closure (Set.range fun j => root C (zgen H j))).comap (product C).subtype) := by
    refine (isBasis_zgen (Submodule.FG.of_finite)).spannedLattice_eq.ge.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨j, rfl⟩
    exact Submonoid.subset_closure ⟨j, (h.coe_rootR _).symm⟩
  exact h.coe_rootR x ▸ le hx

end Model

end QL.LS.Unity

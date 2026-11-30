/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Number.Rat
public import QL.Data.Index.Choices
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import QL.Num.Round.Floor
import QL.Comb.Sums
public import QL.Num.Rat.Denominator

/-! # Heights

In a ring with a `Height` the size of an element is bounded through a denominator and an absolute value (`Tame`).
`HtOn m S` says that the elements of a set have a common denominator and absolute values of `m` bits; these numbers add
along a computation. -/

public section

namespace QL

open Matrix

/-! ## Rings with a height -/

/-- Integral elements and an absolute value by which the bit length is bounded, and conversely; any element `y` shows
the size of the ring. -/
class Height (A : Type) [CommRing A] [Enc A] where
  /-- the integral elements -/
  int : Subring A
  /-- the absolute value -/
  nrm : RingSeminorm A
  nrm_one : nrm 1 ≤ 1
  exists_den : ∀ x : A, ∃ d : ℕ, 0 < d ∧ d ≤ 2 ^ leafCount x ∧ d * x ∈ int
  nrm_le : ∀ x : A, nrm x ≤ 2 ^ leafCount x
  nrm_le_mul : ∀ (x : A) (d : ℕ), 0 < d → nrm x ≤ nrm (d * x)
  bits_le : ∀ (x y : A) (d M : ℕ), 0 < d → d * x ∈ int → nrm x ≤ M →
    leafCount x ≤ 12 * leafCount y * (d.size + M.size + 1)

/-- The height of a ring of numbers: the absolute value is that of the image in a normed field. -/
@[expose, reducible] noncomputable def Height.ofHom {A F : Type} [CommRing A] [Enc A] [NormedField F]
    [NormedAlgebra ℝ F] (f : A →+* F) (int : Subring A)
    (exists_den : ∀ x : A, ∃ d : ℕ, 0 < d ∧ d ≤ 2 ^ leafCount x ∧ d * x ∈ int)
    (nrm_le : ∀ x : A, ‖f x‖ ≤ 2 ^ leafCount x) (bits_le : ∀ (x : A) (d M : ℕ), 0 < d → d * x ∈ int → ‖f x‖ ≤ M →
      leafCount x ≤ 12 * (d.size + M.size + 1)) : Height A where
  int := int
  nrm := ⟨⟨fun x => ‖f x‖, by simp, fun _ _ => by simpa using norm_add_le _ _, by simp⟩, by simp⟩
  nrm_one := show ‖f 1‖ ≤ 1 by simp
  exists_den := exists_den
  nrm_le := nrm_le
  nrm_le_mul x d h := show ‖f x‖ ≤ ‖f (d * x)‖ by
    rw [map_mul, map_natCast, norm_mul, ← map_natCast (algebraMap ℝ F), norm_algebraMap', Real.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (mod_cast h)
  bits_le x y d M pos mem le := (bits_le x d M pos mem le).trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (BinaryTree.size_pos _)))

noncomputable instance : Height ℤ :=
  .ofHom (Int.castRingHom ℝ) ⊤ (fun _ => ⟨1, one_pos, Nat.one_le_two_pow, trivial⟩)
    (fun z => show |(z : ℝ)| ≤ _ by exact_mod_cast (abs_lt_two_pow_leafCount z).le)
    fun z d M _ _ (h : |(z : ℝ)| ≤ M) => by
      have h : |z| ≤ 2 ^ M.size := le_trans (by exact_mod_cast h) (by exact_mod_cast M.lt_size_self.le)
      exact (leafCount_int_le_of_le h).trans (by omega)

noncomputable instance : Height ℚ :=
  .ofHom (Rat.castHom ℝ) ((⊥ : Subring ℚ).copy {q | ∃ z : ℤ, q = z} (by ext; simp [Subring.mem_bot, eq_comm]))
    (fun q => ⟨q.den, q.pos, (den_lt_two_pow_leafCount q).le, q.num, by simp⟩)
    (fun q => show |(q : ℝ)| ≤ _ by exact_mod_cast (rat_abs_lt_two_pow_leafCount q).le)
    fun q d M hd ⟨z, hz⟩ (h : |(q : ℝ)| ≤ M) => by
      have h : |q| ≤ 2 ^ M.size := le_trans (by exact_mod_cast h) (by exact_mod_cast M.lt_size_self.le)
      have hq : q.den ≤ 2 ^ d.size := (Rat.den_le_of_mul_eq hd hz).trans d.lt_size_self.le
      exact (leafCount_rat_le_of_le hq h).trans (by omega)

/-- The height of `K` on a ring `A` of integral elements that are written as elements of `K`. -/
@[expose, reducible] noncomputable def Height.comap {A K : Type} [CommRing A] [Enc A] [CommRing K] [Enc K] [Height K]
    (f : A →+* K) (written : ∀ a, enc a = enc (f a)) (integral : ∀ a, f a ∈ Height.int) : Height A where
  int := ⊤
  nrm := ⟨⟨fun a => Height.nrm (f a), by simp, fun _ _ => by simpa using map_add_le_add .., by simp⟩,
    fun _ _ => by simpa using map_mul_le_mul ..⟩
  nrm_one := (congrArg Height.nrm f.map_one).trans_le Height.nrm_one
  exists_den _ := ⟨1, one_pos, Nat.one_le_two_pow, trivial⟩
  nrm_le a := (Height.nrm_le (f a)).trans_eq (by rw [leafCount, leafCount, written])
  nrm_le_mul a d pos := (Height.nrm_le_mul (f a) d pos).trans_eq (by rw [← map_natCast f, ← map_mul]; rfl)
  bits_le a y d M pos _ le := by
    simpa only [leafCount, written] using Height.bits_le (f a) (f y) d M pos (mul_mem (natCast_mem ..) (integral a)) le

variable {R : Type} [CommRing R] [Enc R] [Height R] {d d' M M' m m' n : ℕ} {x y : R} {κ μ ν : Type}

/-- `d` is a denominator of `x`. -/
@[expose] def Den (d : ℕ) (x : R) : Prop := d * x ∈ Height.int

namespace Den

theorem intCast (z : ℤ) : Den d (z : R) := mul_mem (natCast_mem ..) (intCast_mem ..)
theorem zero : Den d (0 : R) := by simpa using intCast 0
theorem one : Den d (1 : R) := by simpa using intCast 1
theorem neg (h : Den d x) : Den d (-x) := by simpa [Den] using h
theorem add (h : Den d x) (h' : Den d y) : Den d (x + y) := by simpa [Den, mul_add] using add_mem h h'
theorem sub (h : Den d x) (h' : Den d y) : Den d (x - y) := sub_eq_add_neg x y ▸ h.add h'.neg
theorem mul (h : Den d x) (h' : Den d' y) : Den (d * d') (x * y) := by
  simpa [Den, mul_mul_mul_comm] using mul_mem h h'
theorem of_dvd (h : Den d x) (e : d ∣ d') : Den d' x := by
  obtain ⟨c, rfl⟩ := e
  simpa using h.mul (one (d := c))
theorem sum {s : Finset κ} {f : κ → R} (h : ∀ k ∈ s, Den d (f k)) : Den d (∑ k ∈ s, f k) :=
  Finset.sum_induction f (Den d) (fun _ _ => add) zero h
theorem den_le {q : ℚ} (h : Den d q) (h₀ : 0 < d) : q.den ≤ d := h.elim fun _ => Rat.den_le_of_mul_eq h₀
theorem grid {q : ℚ} (h : ∃ z : ℤ, q = z / 2 ^ n) : Den (2 ^ n) q := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨z, by simp [mul_div_cancel₀]⟩
theorem two_pow (h : Den (2 ^ m) x) (e : m ≤ n) : Den (2 ^ n) x := h.of_dvd (pow_dvd_pow 2 e)

/-- A power of 2 that is at least `2^(-n)`. -/
theorem zpow {j : ℤ} (h : 1 / 2 ^ n ≤ (2 : ℚ) ^ j) : Den (2 ^ n) ((2 : ℚ) ^ j) := by
  rw [one_div, ← zpow_natCast, ← _root_.zpow_neg, zpow_le_zpow_iff_right₀ one_lt_two] at h
  refine ⟨2 ^ (n + j).toNat, ?_⟩
  push_cast
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]

end Den

/-- `d` is a denominator of `x`, and `M` bounds its absolute value. -/
structure Tame (d M : ℕ) (x : R) : Prop where
  den : Den d x
  nrm : Height.nrm x ≤ M

theorem tame_int {z : ℤ} : Tame d M z ↔ |z| ≤ M :=
  ⟨fun h => by exact_mod_cast (show |(z : ℝ)| ≤ M from h.nrm),
    fun h => ⟨trivial, show |(z : ℝ)| ≤ M by exact_mod_cast h⟩⟩

theorem tame_rat {q : ℚ} : Tame d M q ↔ (∃ z : ℤ, d * q = z) ∧ |q| ≤ M :=
  ⟨fun h => ⟨h.den, by exact_mod_cast (show |(q : ℝ)| ≤ M from h.nrm)⟩,
    fun h => ⟨h.1, show |(q : ℝ)| ≤ M by exact_mod_cast h.2⟩⟩

namespace Tame

theorem mono (h : Tame d M x) (hd : d ∣ d') (hM : M ≤ M') : Tame d' M' x := ⟨h.den.of_dvd hd, h.nrm.trans (mod_cast hM)⟩
theorem zero : Tame d M (0 : R) := ⟨.zero, by simp⟩
theorem one : Tame 1 1 (1 : R) := ⟨.one, by simpa using Height.nrm_one⟩
theorem neg (h : Tame d M x) : Tame d M (-x) := ⟨h.den.neg, by simpa using h.nrm⟩
theorem add (h : Tame d M x) (h' : Tame d M' y) : Tame d (M + M') (x + y) :=
  ⟨h.den.add h'.den, (map_add_le_add ..).trans (by push_cast; exact add_le_add h.nrm h'.nrm)⟩
theorem sub (h : Tame d M x) (h' : Tame d M' y) : Tame d (M + M') (x - y) := sub_eq_add_neg x y ▸ h.add h'.neg
theorem mul (h : Tame d M x) (h' : Tame d' M' y) : Tame (d * d') (M * M') (x * y) :=
  ⟨h.den.mul h'.den,
    (map_mul_le_mul ..).trans (by push_cast; exact mul_le_mul h.nrm h'.nrm (apply_nonneg ..) (by positivity))⟩

theorem of_or (h : Tame d M y) (hM : 0 < M) (e : x = y ∨ x = 1 ∨ x = 0) : Tame d M x := by
  obtain rfl | rfl | rfl := e
  exacts [h, one.mono (one_dvd _) hM, zero]

theorem sum {s : Finset κ} {f : κ → R} (h : ∀ k ∈ s, Tame d M (f k)) : Tame d (s.card * M) (∑ k ∈ s, f k) := by
  simpa using Finset.sum_rel (f := fun _ => M) (Tame d) zero add h

theorem prod {s : Finset κ} {d M : κ → ℕ} {f : κ → R} (h : ∀ k ∈ s, Tame (d k) (M k) (f k)) :
    Tame (∏ k ∈ s, d k) (∏ k ∈ s, M k) (∏ k ∈ s, f k) := by
  simpa only [Prod.fst_prod, Prod.snd_prod] using
    Finset.prod_rel (f := fun k => (d k, M k)) (fun p => Tame p.1 p.2) one mul h

theorem pow (h : Tame d M x) (n : ℕ) : Tame (d ^ n) (M ^ n) (x ^ n) := by
  simpa using prod (s := .range n) fun _ _ => h
theorem list_sum {l : List R} (h : ∀ y ∈ l, Tame d M y) : Tame d (l.length * M) l.sum := by
  simpa using sum (s := .univ) (f := fun j : Fin l.length => l[j.1]) fun _ _ => h _ (List.getElem_mem _)
theorem natCast (n : ℕ) : Tame 1 n (n : R) := by simpa using sum (s := .range n) fun _ _ => one (R := R)
theorem intCast (z : ℤ) : Tame 1 z.natAbs (z : R) := by
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · simpa using natCast n
  · simpa using (natCast n).neg

/-- A quotient of an integer by a natural number. -/
theorem of_mul_eq {z : ℤ} (h₀ : 0 < d) (e : d * x = z) : Tame d z.natAbs x :=
  ⟨by rw [Den, e]; exact intCast_mem .., (Height.nrm_le_mul x d h₀).trans (e ▸ (intCast z).nrm)⟩

theorem ratCast {K : Type} [Field K] [Enc K] [Height K] (q : ℚ) : Tame q.den q.num.natAbs (q : K) := by
  rcases eq_or_ne (q.den : K) 0 with h | h
  · simpa [Rat.cast_def, h] using zero
  · exact of_mul_eq q.pos (by rw [Rat.cast_def, mul_div_cancel₀ _ h])

theorem dotProduct [Fintype ν] {u v : ν → R} (hu : ∀ j, Tame d M (u j)) (hv : ∀ j, Tame d' M' (v j)) :
    Tame (d * d') (Fintype.card ν * (M * M')) (u ⬝ᵥ v) := sum fun j _ => (hu j).mul (hv j)

theorem leafCount_le (h : Tame d M x) (h₀ : 0 < d) (hd : d ≤ 2 ^ m) (hM : M ≤ 2 ^ m) :
    leafCount x ≤ leafCount (1 : R) * (24 * m + 36) := by
  have size_d : d.size ≤ m + 1 := Nat.size_le_succ hd
  have size_M : M.size ≤ m + 1 := Nat.size_le_succ hM
  refine (Height.bits_le x 1 d M h₀ h.den h.nrm).trans ?_
  rw [mul_comm 12, mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end Tame

/-! ## The height of a set -/

/-- The elements of `S` have a common denominator and absolute values of at most `m` bits. -/
@[expose] def HtOn (m : ℕ) (S : R → Prop) : Prop := ∃ d, 0 < d ∧ d ≤ 2 ^ m ∧ ∀ x, S x → Tame d (2 ^ m) x

namespace HtOn

variable {S S' : R → Prop}

@[gcongr] theorem of_le (h : HtOn m S) (e : m ≤ m') : HtOn m' S :=
  have le := Nat.pow_le_pow_right two_pos e
  h.imp fun _ h => ⟨h.1, h.2.1.trans le, fun x hx => (h.2.2 x hx).mono dvd_rfl le⟩

theorem mono (h : HtOn m S) (e : ∀ x, S' x → S x) : HtOn m S' :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun x hx => h.2.2 x (e x hx)⟩

theorem min (h : HtOn m S) (h' : HtOn m' S) : HtOn (min m m') S := (min_choice m m').elim (·.symm ▸ h) (·.symm ▸ h')

theorem leafCount_le (h : HtOn m S) (hx : S x) : leafCount x ≤ leafCount (1 : R) * (24 * m + 36) :=
  have ⟨_, h₀, hd, h⟩ := h
  (h x hx).leafCount_le h₀ hd le_rfl

/-- What is built from two sets has the product of the denominators. -/
theorem combine {T : R → Prop} (h : HtOn m S) (h' : HtOn m' S') (hn : m + m' ≤ n)
    (e : ∀ {d d'}, (∀ x, S x → Tame d (2 ^ m) x) → (∀ x, S' x → Tame d' (2 ^ m') x) →
      ∀ x, T x → Tame (d * d') (2 ^ n) x) :
    HtOn n T := by
  obtain ⟨d, h₀, hd, h⟩ := h
  obtain ⟨d', h₀', hd', h'⟩ := h'
  refine ⟨d * d', mul_pos h₀ h₀', ?_, e h h'⟩
  grw [hd, hd', ← pow_add]
  exact Nat.pow_le_pow_right two_pos hn

theorem one : HtOn 0 fun x : R => x = 1 := ⟨1, one_pos, le_rfl, fun _ e => e ▸ .one⟩

theorem natCast (hn : n ≤ 2 ^ m) : HtOn m fun x : R => ∃ k ≤ n, x = k :=
  ⟨1, one_pos, Nat.one_le_two_pow, fun _ ⟨k, hk, e⟩ => e ▸ (Tame.natCast k).mono dvd_rfl (hk.trans hn)⟩

theorem union (h : HtOn m S) (h' : HtOn m' S') : HtOn (m + m') fun x => S x ∨ S' x := by
  refine h.combine h' le_rfl ?_
  rintro d d' h h' x (hx | hx)
  · exact (h x hx).mono (dvd_mul_right ..) (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..))
  · exact (h' x hx).mono (dvd_mul_left ..) (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..))

/-- The product of the denominators serves all members of a family. -/
theorem iUnion [Fintype κ] {m : κ → ℕ} {S : κ → R → Prop} (h : ∀ j, HtOn (m j) (S j)) :
    HtOn (∑ j, m j) fun x => ∃ j, S j x := by
  have part (s : Finset κ) : HtOn (∑ j ∈ s, m j) fun x => ∃ j ∈ s, S j x := by
    induction s using Finset.cons_induction with
    | empty => exact HtOn.one.mono (by simp)
    | cons j s hj ih => rw [Finset.sum_cons]; exact ((h j).union ih).mono (by simp)
  exact (part .univ).mono fun _ ⟨j, hj⟩ => ⟨j, Finset.mem_univ j, hj⟩

theorem or_one_or_zero (h : HtOn m S) : HtOn m fun x => ∃ y, S y ∧ (x = y ∨ x = 1 ∨ x = 0) :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun _ ⟨y, hy, e⟩ => (h.2.2 y hy).of_or (by positivity) e⟩

theorem neg (h : HtOn m S) : HtOn m fun x => ∃ y, S y ∧ x = -y :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun _ ⟨y, hy, e⟩ => e ▸ (h.2.2 y hy).neg⟩

theorem mul (h : HtOn m S) (h' : HtOn m' S') : HtOn (m + m') fun x => ∃ y z, S y ∧ S' z ∧ x = y * z :=
  h.combine h' le_rfl fun h h' _ ⟨y, z, hy, hz, e⟩ => e ▸ pow_add 2 m m' ▸ (h y hy).mul (h' z hz)

theorem add (h : HtOn m S) (h' : HtOn m' S') : HtOn (m + m' + 1) fun x => ∃ y z, S y ∧ S' z ∧ x = y + z := by
  obtain ⟨d, pos, le, tame⟩ := h.union h'
  refine ⟨d, pos, le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _)), ?_⟩
  rintro _ ⟨y, z, hy, hz, rfl⟩
  exact ((tame y (.inl hy)).add (tame z (.inr hz))).mono dvd_rfl (by rw [pow_succ, mul_two])

theorem sub (h : HtOn m S) (h' : HtOn m' S') : HtOn (m + m' + 1) fun x => ∃ y z, S y ∧ S' z ∧ x = y - z :=
  (h.add h'.neg).mono fun _ ⟨y, z, hy, hz, e⟩ => ⟨y, -z, hy, ⟨z, hz, rfl⟩, e.trans (sub_eq_add_neg ..)⟩

/-- Sums of at most `2 ^ n` terms. -/
theorem sum (h : HtOn m S) (n : ℕ) :
    HtOn (n + m) fun x => ∃ l : List R, l.length ≤ 2 ^ n ∧ (∀ y ∈ l, S y) ∧ x = l.sum := by
  obtain ⟨d, h₀, hd, h⟩ := h
  refine ⟨d, h₀, hd.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..)), ?_⟩
  rintro _ ⟨l, hl, hS, rfl⟩
  exact (Tame.list_sum fun y hy => h y (hS y hy)).mono dvd_rfl (pow_add 2 n m ▸ Nat.mul_le_mul_right _ hl)

/-- Products of at most `n` factors. -/
theorem prod (h : HtOn m S) (n : ℕ) :
    HtOn (n * m) fun x => ∃ l : List R, l.length ≤ n ∧ (∀ y ∈ l, S y) ∧ x = l.prod := by
  induction n with
  | zero =>
    refine ⟨1, one_pos, Nat.one_le_two_pow, ?_⟩
    rintro _ ⟨l, hl, -, rfl⟩
    simpa [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)] using Tame.one
  | succ n ih =>
    refine (((h.union one).mul ih).of_le (le_of_eq (by ring))).mono ?_
    rintro _ ⟨_ | ⟨a, l⟩, hl, hS, rfl⟩
    · exact ⟨1, 1, .inr rfl, ⟨[], n.zero_le, by simp, rfl⟩, by simp⟩
    · exact ⟨a, _, .inl (hS a (.head _)), ⟨l, by simpa using hl, fun y hy => hS y (.tail _ hy), rfl⟩, List.prod_cons⟩

/-- Inner products of vectors of length at most `2 ^ n`. -/
theorem dot [Fintype ν] (h : HtOn m S) (h' : HtOn m' S') (hn : Fintype.card ν ≤ 2 ^ n) :
    HtOn (m + m' + n) fun x => ∃ u v : ν → R, (∀ j, S (u j)) ∧ (∀ j, S' (v j)) ∧ x = u ⬝ᵥ v := by
  refine h.combine h' (Nat.le_add_right ..) ?_
  rintro d d' h h' _ ⟨u, v, hu, hv, rfl⟩
  refine (Tame.dotProduct (fun j => h _ (hu j)) fun j => h' _ (hv j)).mono dvd_rfl ?_
  grw [hn]
  exact le_of_eq (by ring)

theorem elem (a : R) : HtOn (leafCount a) (· = a) := by
  obtain ⟨d, h₀, hd, h⟩ := Height.exists_den a
  exact ⟨d, h₀, hd, by rintro _ rfl; exact ⟨h, mod_cast Height.nrm_le _⟩⟩

theorem mul_elem (h : HtOn m (· = x)) (y : R) : HtOn (m + leafCount y) (· = x * y) :=
  (h.mul (elem y)).mono fun _ e => ⟨x, y, rfl, rfl, e⟩

theorem add_elem (x y : R) : HtOn (leafCount x + leafCount y + 1) (· = x + y) :=
  ((elem x).add (elem y)).mono fun _ e => ⟨x, y, rfl, rfl, e⟩

theorem of_tame (h : Tame d M x) (h₀ : 0 < d) (hd : d ≤ 2 ^ m) (hM : M ≤ 2 ^ m) : HtOn m (· = x) :=
  ⟨d, h₀, hd, fun _ e => e ▸ h.mono dvd_rfl hM⟩

theorem ratCast {K : Type} [Field K] [Enc K] [Height K] (q : ℚ) : HtOn (leafCount q) (· = (q : K)) :=
  of_tame (.ratCast q) q.pos (den_lt_two_pow_leafCount q).le (natAbs_num_lt_two_pow_leafCount q).le

/-- The elements of a list and the products of its prefixes. -/
theorem list_prefix (l : List R) : HtOn (leafCount l) fun x => x ∈ l ∨ ∃ u, u <+: l ∧ x = u.prod := by
  induction l with
  | nil => exact ⟨1, one_pos, Nat.one_le_two_pow, by simpa using Tame.one.mono dvd_rfl Nat.one_le_two_pow⟩
  | cons a l ih =>
    refine ((elem a).or_one_or_zero.mul ih).mono ?_
    rintro x (hx | ⟨u, hu, rfl⟩)
    · obtain rfl | hx := List.mem_cons.1 hx
      · exact ⟨x, 1, ⟨x, rfl, .inl rfl⟩, .inr ⟨[], l.nil_prefix, rfl⟩, by simp⟩
      · exact ⟨1, x, by simp, .inl hx, by simp⟩
    · obtain rfl | ⟨u, rfl, hu'⟩ := List.prefix_cons_iff.1 hu
      · exact ⟨1, 1, by simp, .inr ⟨[], l.nil_prefix, rfl⟩, by simp⟩
      · exact ⟨a, _, by simp, .inr ⟨u, hu', rfl⟩, by simp⟩

theorem list (l : List R) : HtOn (leafCount l) (· ∈ l) := (list_prefix l).mono fun _ => .inl

/-- The heights of the members of a list add up. -/
theorem bind {α : Type} [Enc α] {S : α → R → Prop} (h : ∀ a, HtOn (leafCount a) (S a)) (l : List α) :
    HtOn (leafCount l) fun x => ∃ a ∈ l, S a x := by
  induction l with
  | nil => exact (one.mono (by simp)).of_le (Nat.zero_le _)
  | cons a l ih => exact ((h a).union ih).mono (by simp)

variable [Enumeration μ] [Enc μ]

theorem values (f : μ → R) : HtOn (leafCount f) fun x => ∃ j, x = f j :=
  ((list (Enumeration.list.map f)).mono fun _ ⟨j, e⟩ => e ▸ List.mem_map_of_mem (Enumeration.complete j)).of_le
    (leafCount_values_le f)

end HtOn

/-- `x / y = D x / (D y)`, where `D` is a common denominator. -/
theorem HtOn.div {D a b : ℕ} (h₀ : 0 < D) (hD : D ≤ 2 ^ a) {y : ℚ} (hy : Tame D (2 ^ b) y) :
    HtOn (a + b) fun q => ∃ x, Tame D (2 ^ b) x ∧ q = x / y := by
  obtain ⟨⟨N, hN⟩, le⟩ := tame_rat.1 hy
  have scale {q : ℚ} (hq : |q| ≤ (2 ^ b : ℕ)) : |D * q| ≤ 2 ^ (a + b) := by
    rw [abs_mul, Nat.abs_cast, pow_add]
    exact mul_le_mul (mod_cast hD) (mod_cast hq) (abs_nonneg _) (by positivity)
  rcases eq_or_ne y 0 with rfl | regular
  · exact ⟨1, one_pos, Nat.one_le_two_pow, fun _ ⟨_, _, e⟩ => e.trans (div_zero _) ▸ .zero⟩
  have hN₀ : N ≠ 0 := fun e => regular (by simpa [e, h₀.ne'] using hN)
  have one_le : (1 : ℚ) ≤ |(N : ℚ)| := mod_cast Int.one_le_abs hN₀
  refine ⟨N.natAbs, by positivity, ?_, ?_⟩
  · zify
    exact_mod_cast hN ▸ scale le
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨⟨z, hz⟩, small⟩ := tame_rat.1 hx
  have cleared : N * (x / y) = D * x := by
    rw [← hN]
    field_simp
  refine tame_rat.2 ⟨⟨N.sign * z, ?_⟩, ?_⟩
  · rw [Int.cast_mul, ← hz, ← cleared, ← mul_assoc, ← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast]
  · refine (le_mul_of_one_le_left (abs_nonneg _) one_le).trans ?_
    rw [← abs_mul, cleared]
    exact_mod_cast scale small

end QL

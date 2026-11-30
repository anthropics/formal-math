/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Real.Basic
import QL.Data.Number.Root

/-! # Exact comparisons of radicals

Norms of rational vectors, covolumes and normalized determinants are numbers `± r^(1/n)` with `r` rational; they and
their products are compared by comparing powers. -/

public section

namespace QL

open Real

/-- `x i · |x i|^k` is a rational number that is computed in polynomial time, together with `k` in unary. -/
@[expose] def PolyRad (Γ : Ctx) (x : Γ.ι → ℝ) : Prop :=
  ∃ (r : Γ.ι → ℚ) (k : Γ.ι → ℕ), (Poly Γ fun i => (r i, UnaryNumber.mk (k i))) ∧ ∀ i, x i * |x i| ^ k i = r i

namespace PolyRad

variable {Γ : Ctx} {x y : Γ.ι → ℝ} {q : Γ.ι → ℚ} {n m : Γ.ι → ℕ} {α : Γ.ι → Type} [∀ i, Enc (α i)]
  {P : ∀ i, α i → Prop} {R : Γ.ι → Prop}

/-! ## Change of the situation -/

theorem le' {Δ : Ctx} {φ : Δ.ι → Γ.ι} (h : PolyRad Γ x) (hφ : Δ.Le Γ φ) : PolyRad Δ fun j => x (φ j) :=
  have ⟨_, _, both, e⟩ := h
  ⟨_, _, both.le hφ, fun _ => e _⟩

local_rules [congr, weaken, weakenSub] PolyRad

/-! ## Rational numbers and products -/

private theorem of_pair (h : Poly Γ fun i => (q i, UnaryNumber.mk (n i - 1))) (h0 : ∀ i, 0 ≤ x i)
    (e : ∀ i, n i ≠ 0 ∧ x i ^ n i = q i) : PolyRad Γ x := by
  refine ⟨_, _, h, fun i => ?_⟩
  rw [abs_of_nonneg (h0 i), ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (e i).1), (e i).2]

/-- A nonnegative number with a rational power. -/
theorem of_pow (hq : Poly Γ q) (hn : PolyU Γ n) (h0 : ∀ i, 0 ≤ x i) (e : ∀ i, n i ≠ 0 ∧ x i ^ n i = q i) :
    PolyRad Γ x := of_pair (hq.mk (hn.un_sub (.const (UnaryNumber.mk 1)))) h0 e

theorem of_sq (hq : Poly Γ q) (h0 : ∀ i, 0 ≤ x i) (e : ∀ i, x i ^ 2 = q i) : PolyRad Γ x :=
  of_pow (n := fun _ => 2) hq (.const _) h0 fun i => ⟨two_ne_zero, e i⟩

@[poly] theorem ratCast (h : Poly Γ q) : PolyRad Γ fun i => q i := ⟨_, fun _ => 0, h.mk (.const _), by simp⟩

@[poly] theorem natCast (h : Poly Γ n) : PolyRad Γ fun i => n i := ratCast h.rat_natCast

@[poly] theorem zero : PolyRad Γ fun _ => 0 := (natCast (.const 0)).congr fun _ => Nat.cast_zero

@[poly] theorem one : PolyRad Γ fun _ => 1 := (natCast (.const 1)).congr fun _ => Nat.cast_one

@[poly] theorem ofNat {c : ℕ} [c.AtLeastTwo] : PolyRad Γ fun _ => ofNat(c) := natCast (.const c)

private theorem poly_raise (hq : Poly Γ q) (hn : PolyU Γ n) : Poly Γ fun i => q i * |q i| ^ n i :=
  hq.rat_mul (hq.rat_abs.rat_pow hn)

/-- Two radicals are written with one exponent. -/
private theorem common (h : PolyRad Γ x) (h' : PolyRad Γ y) : ∃ (r s : Γ.ι → ℚ) (k : Γ.ι → ℕ),
    (Poly Γ fun i => ((r i, s i), UnaryNumber.mk (k i))) ∧ ∀ i, x i * |x i| ^ k i = r i ∧ y i * |y i| ^ k i = s i := by
  obtain ⟨r, k, hr, e⟩ := h
  obtain ⟨s, l, hs, e'⟩ := h'
  refine ⟨fun i => r i * |r i| ^ l i, fun i => s i * |s i| ^ k i, fun i => k i + (k i + 1) * l i,
    ((poly_raise hr.fst hs.snd).mk (poly_raise hs.fst hr.snd)).mk
      (Poly.un_add hr.snd ((Poly.un_add hr.snd (.const (UnaryNumber.mk 1))).un_mul hs.snd)), fun i => ?_⟩
  push_cast
  rw [← mul_abs_pow_raise (e i), ← mul_abs_pow_raise (e' i), show l i + (l i + 1) * k i = k i + (k i + 1) * l i by ring]
  exact ⟨rfl, rfl⟩

@[poly] theorem mul (h : PolyRad Γ x) (h' : PolyRad Γ y) : PolyRad Γ fun i => x i * y i := by
  obtain ⟨r, s, k, all, e⟩ := common h h'
  refine ⟨fun i => r i * s i, k, (all.fst.fst.rat_mul all.fst.snd).mk all.snd, fun i => ?_⟩
  rw [Rat.cast_mul, ← (e i).1, ← (e i).2, abs_mul, mul_pow, mul_mul_mul_comm]

@[poly] theorem inv (h : PolyRad Γ x) : PolyRad Γ fun i => (x i)⁻¹ := by
  obtain ⟨r, k, both, e⟩ := h
  refine ⟨fun i => (r i)⁻¹, k, both.fst.rat_inv.mk both.snd, fun i => ?_⟩
  rw [Rat.cast_inv, ← e i, mul_inv, abs_inv, inv_pow]

@[poly] theorem div (h : PolyRad Γ x) (h' : PolyRad Γ y) : PolyRad Γ fun i => x i / y i :=
  (h.mul h'.inv).congr fun _ => (div_eq_mul_inv ..).symm

@[poly] theorem neg (h : PolyRad Γ x) : PolyRad Γ fun i => -x i := by
  obtain ⟨r, k, both, e⟩ := h
  refine ⟨fun i => -r i, k, both.fst.rat_neg.mk both.snd, fun i => ?_⟩
  rw [Rat.cast_neg, ← e i, abs_neg, neg_mul]

/-! ## Comparisons and case distinctions -/

@[poly] theorem lt (h : PolyRad Γ x) (h' : PolyRad Γ y) : Poly Γ fun i => x i < y i := by
  obtain ⟨r, s, _, all, e⟩ := common h h'
  have test : Poly Γ fun i => r i < s i := have both := all.fst; both.fst.rat_lt both.snd
  refine test.congr_iff fun i => ?_
  rw [← Rat.cast_lt (K := ℝ), ← (e i).1, ← (e i).2]
  exact (strictMono_mul_abs _).lt_iff_lt

@[poly] theorem le (h : PolyRad Γ x) (h' : PolyRad Γ y) : Poly Γ fun i => x i ≤ y i :=
  (h'.lt h).not.congr_iff fun _ => not_lt

@[poly] theorem dite [∀ i, Decidable (R i)] {f : ∀ i, R i → ℝ} {g : ∀ i, ¬R i → ℝ} (h : Poly Γ R)
    (hf : PolyRad (Γ.sub R) fun p => f p.1 p.2) (hg : PolyRad (Γ.sub fun i => ¬R i) fun p => g p.1 p.2) :
    PolyRad Γ fun i => dite (R i) (f i) (g i) := by
  obtain ⟨r, k, hr, e⟩ := hf
  obtain ⟨s, l, hs, e'⟩ := hg
  let data (i) := if h : R i then (r ⟨i, h⟩, UnaryNumber.mk (k ⟨i, h⟩)) else (s ⟨i, h⟩, UnaryNumber.mk (l ⟨i, h⟩))
  refine ⟨fun i => (data i).1, fun i => (data i).2.n, h.dite hr hs, fun i => ?_⟩
  simp only [data]
  split
  exacts [e ⟨_, ‹_›⟩, e' ⟨_, ‹_›⟩]

@[poly] theorem ite [∀ i, Decidable (R i)] (h : Poly Γ R) (hx : PolyRad (Γ.sub R) fun p => x p.1)
    (hy : PolyRad (Γ.sub fun i => ¬R i) fun p => y p.1) : PolyRad Γ fun i => if R i then x i else y i := dite h hx hy

@[poly] theorem max (h : PolyRad Γ x) (h' : PolyRad Γ y) : PolyRad Γ fun i => max (x i) (y i) := by
  obtain ⟨r, s, k, all, e⟩ := common h h'
  refine ⟨fun i => Max.max (r i) (s i), k, (all.fst.fst.rat_max all.fst.snd).mk all.snd,
    fun i => ?_⟩
  rw [Rat.cast_max, ← (e i).1, ← (e i).2]
  exact (strictMono_mul_abs _).monotone.map_max

/-! ## Powers and roots -/

@[poly] theorem pow (h : PolyRad Γ x) (hn : PolyU Γ n) : PolyRad Γ fun i => x i ^ n i := by
  obtain ⟨r, k, both, e⟩ := h
  refine ⟨fun i => r i ^ n i, k, (both.fst.rat_pow hn).mk both.snd, fun i => ?_⟩
  rw [Rat.cast_pow, ← e i, mul_pow, abs_pow, pow_right_comm]

/-- A nonnegative root of a number. -/
theorem root (h : PolyRad Γ x) (hn : PolyU Γ n) (h0 : ∀ i, 0 ≤ y i) (e : ∀ i, n i ≠ 0 ∧ y i ^ n i = x i) :
    PolyRad Γ y := by
  obtain ⟨r, k, both, e'⟩ := h
  refine of_pair (q := r) (n := fun i => n i * (k i + 1)) (both.fst.mk
    ((hn.un_mul (Poly.un_add both.snd (.const (UnaryNumber.mk 1)))).un_sub (.const (UnaryNumber.mk 1))))
      h0 fun i => ?_
  obtain ⟨ne, pow_eq⟩ := e i
  refine ⟨mul_ne_zero ne (Nat.succ_ne_zero _), ?_⟩
  rw [pow_mul, ← e' i, ← pow_eq, abs_of_nonneg (pow_nonneg (h0 i) _), pow_succ']

@[poly] theorem sqrt (h : PolyRad Γ x) : PolyRad Γ fun i => √(x i) :=
  (h.max zero).root (n := fun _ => 2) (.const _) (fun _ => sqrt_nonneg _) fun _ => ⟨two_ne_zero, sq_sqrt'⟩

/-- The `n`-th root of a nonnegative number. -/
@[poly] theorem rpow_inv (h : PolyRad Γ x) (hn : PolyU Γ n) (h0 : ∀ i, 0 ≤ x i) :
    PolyRad Γ fun i => x i ^ (n i : ℝ)⁻¹ := by
  have positive : PolyRad (Γ.sub fun i => ¬n i = 0) fun p => x p.1 ^ (n p.1 : ℝ)⁻¹ :=
    h.weakenSub.root hn.weakenSub (fun p => rpow_nonneg (h0 p.1) _) fun p => ⟨p.2, rpow_inv_natCast_pow (h0 p.1) p.2⟩
  refine (ite (x := fun _ => 1) (y := fun i => x i ^ (n i : ℝ)⁻¹) (hn.toPoly.eq (.const 0)) one positive).congr
    fun i => ?_
  split <;> simp [*]

@[poly] theorem rpow_div (h : PolyRad Γ x) (hm : PolyU Γ m) (hn : PolyU Γ n) (h0 : ∀ i, 0 ≤ x i) :
    PolyRad Γ fun i => x i ^ ((m i : ℝ) / n i) :=
  ((h.rpow_inv hn h0).pow hm).congr fun i => by rw [← rpow_natCast, ← rpow_mul (h0 i), inv_mul_eq_div]

/-! ## Rounding -/

@[poly] theorem natFloor (h : PolyRad Γ x) : Poly Γ fun i => ⌊x i⌋₊ := by
  obtain ⟨r, k, both, e⟩ := h
  have root : Poly Γ fun i => Nat.nthRoot (k i + 1) ⌊r i⌋₊ :=
    Poly.nthRoot (Poly.un_add both.snd (.const (UnaryNumber.mk 1))) both.fst.rat_natFloor
  refine root.congr fun i => ?_
  obtain h0 | h0 := le_total 0 (x i)
  · have pow_eq : x i ^ (k i + 1) = r i := by rw [← e i, abs_of_nonneg h0, pow_succ']
    exact ((Nat.floor_eq_iff h0).2 (Real.nthRoot_natFloor_mem (k i).succ_ne_zero h0 pow_eq)).symm
  · have nonpos : r i ≤ 0 := by exact_mod_cast e i ▸ mul_nonpos_of_nonpos_of_nonneg h0 (pow_nonneg (abs_nonneg _) _)
    simp [Nat.floor_of_nonpos, h0, nonpos]

@[poly] theorem natCeil (h : PolyRad Γ x) : Poly Γ fun i => ⌈x i⌉₊ := by
  have cases : Poly Γ fun i => if (⌊x i⌋₊ : ℝ) < x i then ⌊x i⌋₊ + 1 else ⌊x i⌋₊ :=
    .ite' ((natCast h.natFloor).lt h) h.natFloor.nat_succ h.natFloor
  refine cases.congr fun i => ?_
  split
  · exact ((Nat.ceil_eq_iff (Nat.succ_ne_zero _)).2 ⟨‹_›, mod_cast (Nat.lt_floor_add_one _).le⟩).symm
  · exact (Nat.floor_le_ceil _).antisymm (Nat.ceil_le.2 (not_lt.1 ‹_›))

@[poly] theorem floor (h : PolyRad Γ x) : Poly Γ fun i => ⌊x i⌋ := by
  have cases : Poly Γ fun i => if 0 ≤ x i then (⌊x i⌋₊ : ℤ) else -⌈-x i⌉₊ :=
    .ite' (zero.le h) h.natFloor.int_natCast h.neg.natCeil.int_natCast.int_neg
  refine cases.congr fun i => ?_
  split
  · exact Int.natCast_floor_eq_floor ‹_›
  · rw [Int.natCast_ceil_eq_ceil (by linarith), Int.ceil_neg, neg_neg]

@[poly] theorem clog (hn : Poly Γ n) (h : PolyRad Γ x) : Poly Γ fun i => Int.clog (n i) (x i) :=
  .ite' (one.le h) (hn.nat_clog h.natCeil).int_natCast (hn.nat_log h.inv.natFloor).int_natCast.int_neg

/-- The number of digits is polynomially bounded. -/
@[poly low] theorem log_bd (h : PolyRad Γ x) : PLog Γ fun i => x i := by
  obtain ⟨r, k, both, e⟩ := h
  refine (PLog.ratCast both.fst).of_le fun i => ?_
  have log_eq : Real.log (r i) = (k i + 1 : ℕ) * Real.log (x i) := by
    rw [← e i, ← log_abs, abs_mul, abs_pow, abs_abs, ← pow_succ', log_pow, log_abs]
  rw [log_eq, abs_mul, Nat.abs_cast]
  exact le_mul_of_one_le_left (abs_nonneg _) (by simp)

end PolyRad

end QL

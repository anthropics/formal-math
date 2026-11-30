/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tactic.Small
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Nat.Bitwise
public import Batteries.Data.BitVec.Basic
public import QLStatement.Cited.Text.FIPS204

/-! # High-order and low-order bits and hints (FIPS 204, Section 7.4) -/

public section

namespace QL.DSA

variable {q : ℕ}

/-- HighBits (Algorithm 37). -/
@[expose] def highBits (γ₂ : ℕ) (r : ZMod q) : ℤ := (decompose γ₂ r).1

/-- LowBits (Algorithm 38). -/
@[expose] def lowBits (γ₂ : ℕ) (r : ZMod q) : ℤ := (decompose γ₂ r).2

private theorem modPm_spec (m : ℤ) {α : ℕ} (hα : 0 < α) :
    (α : ℤ) ∣ m - modPm m α ∧ -(α : ℤ) < 2 * modPm m α ∧ 2 * modPm m α ≤ α := by
  have nonneg : 0 ≤ m % α := Int.emod_nonneg m (by omega)
  have lt : m % α < α := Int.emod_lt_of_pos m (by omega)
  unfold modPm
  split_ifs
  · exact ⟨Int.dvd_self_sub_emod, by omega, by omega⟩
  · refine ⟨?_, by omega, by omega⟩
    rw [← sub_add]
    exact dvd_add Int.dvd_self_sub_emod dvd_rfl

private theorem modPm_eq {m e i : ℤ} {α : ℕ} (h : m = α * i + e) (gt : -(α : ℤ) < 2 * e) (le : 2 * e ≤ α) :
    modPm m α = e := by
  obtain ⟨dvd, gt', le'⟩ := modPm_spec m (α := α) (by omega)
  have dvd_sub : (α : ℤ) ∣ e - modPm m α := (dvd_add_right (dvd_mul_right _ i)).1 (by rwa [← add_sub_assoc, ← h])
  have sub_eq : e - modPm m α = 0 := Int.eq_zero_of_abs_lt_dvd dvd_sub (abs_lt.2 ⟨by omega, by omega⟩)
  omega

private theorem cast_eq_of_sub {a b : ℤ} (c : ℤ) (h : b - a = q * c) : (a : ZMod q) = b :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub ..).2 ⟨c, h⟩

theorem cast_modPm [NeZero q] (x : ZMod q) : (modPm x.val q : ZMod q) = x := by
  obtain ⟨c, hc⟩ := (modPm_spec x.val (NeZero.pos q)).1
  simpa using cast_eq_of_sub c hc

/-- `r = r₁ 2^d + r₀` with `|r₀| ≤ 2^(d-1)`. -/
theorem power2Round_spec [NeZero q] (d : ℕ) (r : ZMod q) :
    r = (((power2Round d r).1 * 2 ^ d + (power2Round d r).2 : ℤ) : ZMod q) ∧ 2 * |(power2Round d r).2| ≤ 2 ^ d := by
  obtain ⟨dvd, gt, le⟩ := modPm_spec r.val (Nat.two_pow_pos d)
  push_cast at dvd gt le
  simp only [power2Round]
  constructor
  · rw [Int.ediv_mul_cancel dvd]
    simp
  · cases abs_cases (modPm r.val (2 ^ d)) <;> omega

section Bits

/-- `(i, e)` is a value of Decompose, where `q - 1 = 2 γ m`. -/
@[mk_iff] private structure Valid (γ : ℕ) (m i e : ℤ) : Prop where
  nonneg : 0 ≤ i
  lt : i < m
  le : e ≤ γ
  gt : -(γ : ℤ) < e ∨ i = 0 ∧ e = -γ

variable {γ : ℕ} {m i e : ℤ} (hq : (q : ℤ) = 2 * γ * m + 1)
include hq

/-- Passing to the next multiple of `2 γ`; after the last one comes `q - 1 ≡ -1`. -/
private theorem exists_succ (nonneg : 0 ≤ i) (lt : i < m) (e : ℤ) :
    ∃ f, ((2 * γ * i + e : ℤ) : ZMod q) = (2 * γ * ((i + 1) % m) + f : ℤ) ∧
      (f = e - 2 * γ ∨ (i + 1) % m = 0 ∧ f = e - 2 * γ - 1) := by
  rcases (show i + 1 ≤ m by omega).eq_or_lt with rfl | succ_lt
  · rw [Int.emod_self]
    exact ⟨_, cast_eq_of_sub (-1) (by linear_combination hq), .inr ⟨rfl, rfl⟩⟩
  · rw [Int.emod_eq_of_lt (by omega) succ_lt]
    exact ⟨_, cast_eq_of_sub 0 (by ring), .inl rfl⟩

/-- Passing to the previous multiple of `2 γ`. -/
private theorem exists_pred (nonneg : 0 ≤ i) (lt : i < m) (e : ℤ) :
    ∃ f, ((2 * γ * i + e : ℤ) : ZMod q) = (2 * γ * ((i - 1) % m) + f : ℤ) ∧
      (0 < i ∧ f = e + 2 * γ ∨ i = 0 ∧ f = e + 2 * γ + 1) := by
  rcases nonneg.eq_or_lt with rfl | pos
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    exact ⟨_, cast_eq_of_sub 1 (by linear_combination -hq), .inr ⟨rfl, rfl⟩⟩
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    exact ⟨_, cast_eq_of_sub 0 (by ring), .inl ⟨pos, rfl⟩⟩

variable (hγ : 0 < γ)
include hγ

private theorem decompose_eq (h : Valid γ m i e) : decompose γ ((2 * γ * i + e : ℤ) : ZMod q) = (i, e) := by
  obtain ⟨nonneg, lt, le, gt⟩ := h
  have room : (γ : ℤ) * (i + 1) ≤ γ * m := by gcongr; omega
  have mul_nonneg : (0 : ℤ) ≤ γ * i := by positivity
  have ge : -(γ : ℤ) ≤ e := by omega
  have : NeZero q := ⟨by rintro rfl; push_cast at hq; nlinarith⟩
  by_cases sign : 0 ≤ 2 * γ * i + e
  · have val_eq : (((2 * γ * i + e : ℤ) : ZMod q).val : ℤ) = 2 * γ * i + e := by
      rw [ZMod.val_intCast, Int.emod_eq_of_lt sign (by linarith)]
    have gt : -(γ : ℤ) < e := gt.elim id fun ⟨zero, _⟩ => by subst zero; omega
    have low : modPm (2 * γ * i + e) (2 * γ) = e := modPm_eq (i := i) (by push_cast; rfl) (by omega) (by omega)
    simp only [decompose, val_eq, low, add_sub_cancel_right]
    rw [ite_eq_right (by linarith), Int.mul_ediv_cancel_left _ (by omega)]
  · obtain rfl : i = 0 := by
      by_contra ne
      have : (γ : ℤ) * 1 ≤ γ * i := by gcongr; omega
      linarith
    have val_eq : (((2 * γ * 0 + e : ℤ) : ZMod q).val : ℤ) = 2 * γ * m + (e + 1) := by
      rw [ZMod.val_intCast, ← Int.add_emod_right, Int.emod_eq_of_lt (by linarith) (by omega)]
      omega
    have low : modPm (2 * γ * m + (e + 1)) (2 * γ) = e + 1 :=
      modPm_eq (i := m) (by push_cast; rfl) (by omega) (by omega)
    simp only [decompose, val_eq, low, add_sub_cancel_right]
    rw [ite_eq_left (by omega)]

private theorem highBits_eq (h : Valid γ m i e) : highBits γ ((2 * γ * i + e : ℤ) : ZMod q) = i := by
  rw [highBits, decompose_eq hq hγ h]

private theorem useHint_eq (h : Valid γ m i e) (b : Bool) : useHint γ b ((2 * γ * i + e : ℤ) : ZMod q) =
    if b then if 0 < e then (i + 1) % m else (i - 1) % m else i := by
  have count : ((q : ℤ) - 1) / (2 * γ) = m := by rw [hq, add_sub_cancel_right, Int.mul_ediv_cancel_left _ (by omega)]
  simp only [useHint, count, decompose_eq hq hγ h]
  grind

variable (hm : 0 < m)
include hm

private theorem exists_valid (r : ZMod q) : ∃ i e, Valid γ m i e ∧ r = ((2 * γ * i + e : ℤ) : ZMod q) := by
  have mul_pos : (0 : ℤ) < γ * m := by positivity
  have : NeZero q := ⟨by rintro rfl; push_cast at hq; linarith⟩
  obtain ⟨⟨i, hi⟩, gt, le⟩ := modPm_spec r.val (α := 2 * γ) (by omega)
  generalize modPm r.val (2 * γ) = e at *
  push_cast at hi gt le
  have val_lt : (r.val : ℤ) < q := by exact_mod_cast r.val_lt
  have eq : r = ((2 * γ * i + e : ℤ) : ZMod q) := by rw [← hi]; simp
  have nonneg : 0 ≤ i := by nlinarith
  have le_m : i ≤ m := by nlinarith
  rcases le_m.eq_or_lt with rfl | lt
  · exact ⟨0, e - 1, ⟨le_rfl, hm, by omega, by omega⟩, eq.trans (cast_eq_of_sub (-1) (by linear_combination hq))⟩
  · exact ⟨i, e, ⟨nonneg, lt, by omega, by omega⟩, eq⟩

/-- A small change of a number with small low bits does not alter the high bits. -/
theorem highBits_add {r : ZMod q} {s β : ℤ} (hs : |s| ≤ β) (hr : |lowBits γ r| < γ - β) :
    highBits γ (r + (s : ZMod q)) = highBits γ r := by
  obtain ⟨i, e, h, rfl⟩ := exists_valid hq hγ hm r
  rw [lowBits, decompose_eq hq hγ h, abs_lt] at hr
  rw [abs_le] at hs
  rw [← Int.cast_add, add_assoc, highBits_eq hq hγ h, highBits_eq hq hγ ⟨h.nonneg, h.lt, by omega, by omega⟩]

/-- A change by less than `γ` keeps the high bits or moves them one step in the direction of the low bits. -/
private theorem highBits_add_cases (h : Valid γ m i e) {z : ℤ} (hz : |z| < γ) :
    highBits γ ((2 * γ * i + (e + z) : ℤ) : ZMod q) = i ∨
      highBits γ ((2 * γ * i + (e + z) : ℤ) : ZMod q) = if 0 < e then (i + 1) % m else (i - 1) % m := by
  by_cases stays : Valid γ m i (e + z)
  · exact .inl (highBits_eq hq hγ stays)
  rw [valid_iff] at h stays
  rw [abs_lt] at hz
  right
  split_ifs
  · obtain ⟨f, eq, hf⟩ := exists_succ hq h.1 h.2.1 (e + z)
    exact eq ▸ highBits_eq hq hγ ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm, by omega, by omega⟩
  · obtain ⟨f, eq, hf⟩ := exists_pred hq h.1 h.2.1 (e + z)
    exact eq ▸ highBits_eq hq hγ ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm, by omega, by omega⟩

/-- The hint gives the high bits of `r + z`. -/
theorem useHint_makeHint (r : ZMod q) {z : ℤ} (hz : |z| < γ) :
    useHint γ (makeHint γ (z : ZMod q) r) r = highBits γ (r + (z : ZMod q)) := by
  obtain ⟨i, e, h, rfl⟩ := exists_valid hq hγ hm r
  have moves := highBits_add_cases hq hγ hm h hz
  rw [useHint_eq hq hγ h, makeHint, decompose_eq hq hγ h, ← Int.cast_add, add_assoc, ← highBits]
  grind

end Bits

end QL.DSA

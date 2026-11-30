/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Shape
public import QL.Tactic.Num.Sign

/-! Shapes (Definition 15.10, first item) and the numbers t_g, τ, δ₀ of Section 14.1. Rows and columns are numbered from
0. -/

public section

open Finset

namespace QL

namespace Shape

variable {δ : ℕ}

@[simp] theorem coe_mk (f : Fin δ → ℕ) (h) : ⇑(⟨f, h⟩ : Shape δ) = f := rfl

@[simp] theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → Shape δ) :
    ⇑(∑ i ∈ s, f i) = ∑ i ∈ s, ⇑(f i) :=
  map_sum (⟨⟨DFunLike.coe, coe_zero⟩, coe_add⟩ : Shape δ →+ (Fin δ → ℕ)) f s

@[simp] theorem cols_add (ν ν' : Shape δ) : (ν + ν').cols = ν.cols + ν'.cols := row_add _ _ 0

@[simp] theorem cols_sum {ι : Type*} (s : Finset ι) (f : ι → Shape δ) :
    (∑ i ∈ s, f i).cols = ∑ i ∈ s, (f i).cols := row_sum s f 0

theorem row_eq_zero_of_le {ν : Shape δ} {a b : ℕ} (h : ν.row a = 0) (hab : a ≤ b) : ν.row b = 0 :=
  Nat.le_zero.1 ((ν.row_antitone hab).trans_eq h)

theorem cols_pos {ν : Shape δ} : 0 < ν.cols ↔ ν ≠ 0 := by rw [Nat.pos_iff_ne_zero, Ne, cols_eq_zero]

theorem smul_ω_ne_zero {i g : ℕ} (hi : 0 < i) (h0 : 0 < g) (hg : g ≤ δ) : i • ω δ g ≠ 0 :=
  cols_pos.1 (by simpa [cols_ω h0 hg])

@[simp] theorem mult_at_zero (ν : Shape δ) : ν.mult 0 = 0 := by simp [mult]

theorem mult_of_lt (ν : Shape δ) {g : ℕ} (h : δ < g) : ν.mult g = 0 := by
  simp [mult, ν.row_of_le (show δ ≤ g - 1 by omega)]

theorem row_succ_add_mult (ν : Shape δ) (a : ℕ) : ν.row (a + 1) + ν.mult (a + 1) = ν.row a := by
  have := ν.row_antitone (Nat.le_add_right a 1)
  simp [mult]
  omega

theorem row_eq_sum_mult (ν : Shape δ) (a : ℕ) : ν.row a = ∑ g ∈ Ioc a δ, ν.mult g := by
  rcases le_or_gt δ a with h | h
  · simp [ν.row_of_le h, Ioc_eq_empty_of_le h]
  · induction h.le using Nat.decreasingInduction with
    | self => simp [ν.row_of_le le_rfl]
    | of_succ a ha ih =>
      rw [← ν.row_succ_add_mult a, ← insert_Ioc_add_one_left_eq_Ioc ha, sum_insert (by simp), add_comm]
      rcases (show a + 1 = δ ∨ a + 1 < δ by omega) with h | h
      · simp [h, ν.row_of_le le_rfl]
      · rw [ih h]

/-- PAPER. P01 Definition 15.10, first item: ν = Σ_g a_g ω_g. -/
theorem sum_mult_smul_ω (ν : Shape δ) : ∑ g ∈ Icc 1 δ, ν.mult g • ω δ g = ν := by
  refine ext_row fun a _ => ?_
  rw [row_sum, ν.row_eq_sum_mult, ← sum_filter_add_sum_filter_not (Icc 1 δ) (a < ·)]
  have : (Icc 1 δ).filter (a < ·) = Ioc a δ := by
    ext
    simp
    omega
  rw [this, sum_eq_zero (s := filter _ _), add_zero]
  · exact sum_congr rfl fun g hg => by simp [row_ω (mem_Ioc.1 hg).2, (mem_Ioc.1 hg).1]
  · intro g hg
    simp only [mem_filter, mem_Icc] at hg
    simp [row_ω hg.1.2, hg.2]

@[simp] theorem reduced_apply (ν : Shape δ) (a : Fin δ) : ν.reduced a = ν a - ν.mult δ := rfl

theorem mult_top (ν : Shape δ) : ν.mult δ = ν.row (δ - 1) := by simp [mult, ν.row_of_le le_rfl]

theorem reduced_add (ν : Shape δ) : ν.reduced + ν.mult δ • ω δ δ = ν := by
  ext a
  have := ν.row_antitone (show (a : ℕ) ≤ δ - 1 by omega)
  rw [← mult_top, row_coe] at this
  simp [this]

/-- PAPER. P01 Definition 15.10, first item: ν_1 = Σ_g a_g. -/
theorem cols_eq_sum_mult (ν : Shape δ) : ν.cols = ∑ g ∈ Icc 1 δ, ν.mult g := ν.row_eq_sum_mult 0

theorem mult_le_cols (ν : Shape δ) (g : ℕ) : ν.mult g ≤ ν.cols :=
  (Nat.sub_le _ _).trans (ν.row_le_cols _)

@[simp] theorem size_smul (k : ℕ) (ν : Shape δ) : (k • ν).size = k * ν.size := by simp [size, mul_sum]

end Shape

section numbers
variable {δ g : ℕ}

@[simp] theorem tg_zero : tg δ 0 = 0 := by simp [tg]
@[simp] theorem tg_self : tg δ δ = 0 := by simp [tg]

theorem four_mul_tau_le : 4 * tau δ ≤ δ ^ 2 := Nat.mul_div_le _ _

theorem two_mul_delta0_le : 2 * delta0 δ ≤ δ := Nat.mul_div_le _ _

theorem tg_le_tau : tg δ g ≤ tau δ := by
  rw [tau, Nat.le_div_iff_mul_le (by norm_num), tg]
  rcases le_total g δ with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    zify
    nlinarith [sq_nonneg ((g : ℤ) - k)]
  · simp [Nat.sub_eq_zero_of_le h]

theorem four_mul_tg_le : 4 * tg δ g ≤ δ ^ 2 := (Nat.mul_le_mul_left 4 tg_le_tau).trans four_mul_tau_le

theorem le_tg (hg : g < δ) : g ≤ tg δ g := Nat.le_mul_of_pos_right _ (by omega)

theorem pred_le_tg (h0 : 0 < g) (hg : g < δ) : δ - 1 ≤ tg δ g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hg
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_lt h0
  rw [tg, show 0 + g + 1 + k + 1 - (0 + g + 1) = k + 1 by omega, Nat.add_sub_cancel]; nlinarith

@[sign] theorem tg_pos (h0 : 0 < g) (hg : g < δ) : 0 < tg δ g := h0.trans_le (le_tg hg)

theorem min_le_tg (hg : g < δ) : min g (δ - g) ≤ tg δ g := (min_le_left _ _).trans (le_tg hg)

theorem min_le_delta0 : min g (δ - g) ≤ delta0 δ := by unfold delta0; omega

theorem tau_pos (h : 2 ≤ δ) : 0 < tau δ := (tg_pos one_pos h).trans_le tg_le_tau

@[sign] theorem delta0_pos (h : 2 ≤ δ) : 0 < delta0 δ := by unfold delta0; omega

/-- PAPER. P01 (after Definition 16.3): t_{g-c} + t_{g+c} = 2 t_g - 2 c² for c ≤ min{g, δ - g}. -/
theorem tg_pair {c : ℕ} (hc : c ≤ g) (h : g + c ≤ δ) :
    tg δ (g - c) + tg δ (g + c) + 2 * c ^ 2 = 2 * tg δ g := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [tg, Nat.add_sub_cancel_left]
  rw [show c + g + c + k - g = 2 * c + k by omega, show c + g + c + k - (c + g) = c + k by omega]; ring

end numbers

end QL

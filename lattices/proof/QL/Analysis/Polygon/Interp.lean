/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Polygon.Concave
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice

/-! # Linear interpolation of functions on `{0, …, n}` -/

public section

namespace QL

open Set

/-- The line through the points `(j, p j)` and `(j + 1, p (j + 1))`. -/
@[expose] def secant (p : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ := p j + (p (j + 1) - p j) * (x - j)

/-- The extension of `p` by linear interpolation. -/
@[expose] noncomputable def interp (p : ℕ → ℝ) (x : ℝ) : ℝ := secant p ⌊x⌋₊ x

/-- The region below the graph of `q` over `[0, n]`. -/
abbrev under (n : ℕ) (q : ℝ → ℝ) : Set (ℝ × ℝ) := {z | z.1 ∈ Icc (0 : ℝ) n ∧ z.2 ≤ q z.1}

variable {n j g : ℕ} {p : ℕ → ℝ} {x : ℝ}

@[simp] theorem interp_nat (p : ℕ → ℝ) (g : ℕ) : interp p g = p g := by simp [interp, secant]

theorem interp_eq_secant (h₁ : (j : ℝ) ≤ x) (h₂ : x ≤ j + 1) : interp p x = secant p j x := by
  rcases h₂.eq_or_lt with rfl | h₂
  · rw [← Nat.cast_succ, interp_nat]; simp [secant]
  · rw [interp, (Nat.floor_eq_iff ((Nat.cast_nonneg j).trans h₁)).2 ⟨h₁, h₂⟩]

theorem natCast_mem_Icc (hg : g ≤ n) : (g : ℝ) ∈ Icc (0 : ℝ) n := ⟨by positivity, Nat.cast_le.2 hg⟩

/-- A point of `[0, n]` lies between two consecutive integers. -/
theorem exists_mem_step (hn : n ≠ 0) (hx : x ∈ Icc 0 (n : ℝ)) : ∃ j < n, (j : ℝ) ≤ x ∧ x ≤ j + 1 := by
  rcases hx.2.eq_or_lt with rfl | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact ⟨m, m.lt_succ_self, by simp, by simp⟩
  · exact ⟨⌊x⌋₊, (Nat.floor_lt hx.1).2 h, Nat.floor_le hx.1, (Nat.lt_floor_add_one x).le⟩

theorem graph_interp (h₁ : (j : ℝ) ≤ x) (h₂ : x ≤ j + 1) :
    (j + 1 - x) • ((j : ℝ), p j) + (x - j) • (((j + 1 : ℕ) : ℝ), p (j + 1)) = (x, interp p x) := by
  rw [interp_eq_secant h₁ h₂, secant]
  ext <;> simp <;> ring

/-- A convex set that holds the points `(g, p g)` holds the graph of the interpolation. -/
theorem graph_interp_mem {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) (h : ∀ g ≤ n, ((g : ℝ), p g) ∈ C)
    (hx : x ∈ Icc 0 (n : ℝ)) : (x, interp p x) ∈ C := by
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl : x = (0 : ℕ) := by simpa using hx
    exact interp_nat p 0 ▸ h 0 le_rfl
  obtain ⟨j, hj, h₁, h₂⟩ := exists_mem_step hn hx
  exact graph_interp h₁ h₂ ▸ hC (h j hj.le) (h _ hj) (sub_nonneg.2 h₂) (sub_nonneg.2 h₁) (by ring)

namespace ConcaveUpTo

variable (hp : ConcaveUpTo n p)
include hp

theorem le_secant (hj : j < n) (hg : g ≤ n) : p g ≤ secant p j g := by
  rw [secant]
  rcases le_total g j with h | h
  · linarith [hp.le_left (h.trans j.le_succ) hj]
  · linarith [hp.le_right h hg]

theorem interp_le_secant (hj : j < n) (hx : x ∈ Icc 0 (n : ℝ)) : interp p x ≤ secant p j x := by
  obtain ⟨i, hi, h₁, h₂⟩ := exists_mem_step (by omega) hx
  have at_left := hp.le_secant hj hi.le
  have at_right := hp.le_secant hj (show i + 1 ≤ n from hi)
  rw [interp_eq_secant h₁ h₂]
  simp only [secant] at *; push_cast at at_right
  nlinarith [mul_le_mul_of_nonneg_left at_left (sub_nonneg.2 h₂), mul_le_mul_of_nonneg_left at_right (sub_nonneg.2 h₁)]

theorem concaveOn_interp : ConcaveOn ℝ (Icc 0 (n : ℝ)) (interp p) := by
  refine ⟨convex_Icc .., fun x hx y hy a b ha hb hab => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl : x = y := by simp at hx hy; rw [hx, hy]
    rw [← add_smul, ← add_smul, hab, one_smul, one_smul]
  obtain ⟨j, hj, h₁, h₂⟩ := exists_mem_step hn (convex_Icc _ _ hx hy ha hb hab)
  rw [interp_eq_secant h₁ h₂]
  calc a * interp p x + b * interp p y ≤ a * secant p j x + b * secant p j y := by
        gcongr
        exacts [hp.interp_le_secant hj hx, hp.interp_le_secant hj hy]
    _ = secant p j (a • x + b • y) := by
        simp only [secant, smul_eq_mul]
        linear_combination (p j - (p (j + 1) - p j) * j) * hab

theorem min_le (hg : g ≤ n) : min (p 0) (p n) ≤ p g := by
  simpa only [interp_nat] using hp.concaveOn_interp.min_le_of_mem_Icc (natCast_mem_Icc n.zero_le)
    (natCast_mem_Icc le_rfl) (z := (g : ℝ)) (by simpa using hg)

end ConcaveUpTo

end QL

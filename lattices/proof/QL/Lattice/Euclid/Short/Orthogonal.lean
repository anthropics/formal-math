/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Short.Minima

/-! # Short vectors of the sum of a lattice and pairwise orthogonal vectors -/

public section

namespace QL.Euclid

open Submodule
open scoped InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {M : Submodule ℤ F} {s : Set F}

/-- A vector of `M ⊔ ℤ s` outside `M` is at least as long as some member of `s`, if these are orthogonal to `M` and to
each other. -/
theorem exists_norm_le_of_notMem (pair : s.Pairwise (⟪·, ·⟫_ℝ = 0)) (orth : ∀ g ∈ s, ∀ y ∈ M, ⟪g, y⟫_ℝ = 0)
    {x : F} (hx : x ∈ M ⊔ span ℤ s) (out : x ∉ M) : ∃ g ∈ s, ‖g‖ ≤ ‖x‖ := by
  obtain ⟨y, hy, w, hw, rfl⟩ := mem_sup.1 hx
  have multiple (g) (hg : g ∈ s) : ⟪g, w⟫_ℝ ∈ ℤ ∙ ‖g‖ ^ 2 := by
    refine span_le (p := comap ((innerₗ F g).restrictScalars ℤ) (ℤ ∙ ‖g‖ ^ 2)) |>.2 (fun g' hg' => ?_) hw
    obtain rfl | ne := eq_or_ne g g'
    exacts [by simp, by simp [pair hg hg' ne]]
  obtain ⟨g, hg, ne⟩ : ∃ g ∈ s, ⟪g, w⟫_ℝ ≠ 0 := by
    by_contra! zero
    have self : ⟪w, w⟫_ℝ = 0 := span_le (p := (LinearMap.ker (innerₗ F w)).restrictScalars ℤ) |>.2
      (fun g hg => (real_inner_comm ..).trans (zero g hg)) hw
    exact out (by simpa [inner_self_eq_zero.1 self] using hy)
  obtain ⟨z, hz⟩ := mem_span_singleton.1 (multiple g hg)
  have one_le : (1 : ℝ) ≤ |(z : ℝ)| := mod_cast Int.one_le_abs fun zero => ne (by simp [← hz, zero])
  have pos : 0 < ‖g‖ := norm_pos_iff.2 fun zero => ne (by simp [zero])
  refine ⟨g, hg, le_of_mul_le_mul_left ?_ pos⟩
  calc ‖g‖ * ‖g‖ ≤ |(z : ℝ)| * ‖g‖ ^ 2 := by nlinarith
    _ = |⟪g, y + w⟫_ℝ| := by simp [inner_add_right, orth g hg y hy, ← hz, abs_mul]
    _ ≤ ‖g‖ * ‖y + w‖ := abs_real_inner_le_norm ..

/-- If the members of `s` are longer than `γ ‖y‖`, then a `γ`-short vector of `M ⊔ ℤ s` is one of `M`. -/
theorem mem_of_norm_le_mul_lam [FiniteDimensional ℝ F] (pair : s.Pairwise (⟪·, ·⟫_ℝ = 0))
    (orth : ∀ g ∈ s, ∀ y ∈ M, ⟪g, y⟫_ℝ = 0) (lat : IsDiscreteLattice (M ⊔ span ℤ s)) {γ : ℝ} (hγ : 0 ≤ γ) {x y : F}
    (hy : y ∈ M) (ne : y ≠ 0) (long : ∀ g ∈ s, γ * ‖y‖ < ‖g‖) (hx : x ∈ M ⊔ span ℤ s)
    (short : ‖x‖ ≤ γ * successiveMinimum (M ⊔ span ℤ s) 1) :
    x ∈ M ∧ ‖x‖ ≤ γ * successiveMinimum M 1 := by
  have rank : 1 ≤ latticeRank M := (lat.mono le_sup_left).one_le_rk_iff.2 fun zero => ne (zero.le hy)
  replace short := short.trans (mul_le_mul_of_nonneg_left (lam_anti lat le_sup_left rank) hγ)
  refine ⟨by_contra fun out => ?_, short⟩
  obtain ⟨g, hg, le⟩ := exists_norm_le_of_notMem pair orth hx out
  exact (long g hg).not_ge (le.trans (short.trans (mul_le_mul_of_nonneg_left (lam_one_le hy ne) hγ)))

end QL.Euclid

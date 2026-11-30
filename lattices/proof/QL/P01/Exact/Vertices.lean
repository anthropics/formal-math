/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Slope.PolygonOf

/-! # Rank and degree: vertices of the polygon of a finite set

The parts of Theorem 24.5 and Proposition 24.1 that speak of ranks and degrees only. -/

public section

namespace QL

namespace Degree

variable {α : Type} [Lattice α] [BoundedOrder α] {D : Degree α} {a b w : α}

/-! ## Vertices -/

variable (D) {𝒲 : Finset α}

/-- In a set that contains all terms, the terms are the members whose points are vertices. -/
theorem isTerm_iff_onVertex (h : ∀ w, D.IsTerm w → w ∈ 𝒲) : D.IsTerm w ↔ D.OnVertex 𝒲 w := by
  have same g (hg : g ≤ D.rk ⊤) : D.polygonOf 𝒲 g = D.polygon g := D.majorant_eq_polygon h hg
  rw [isTerm_iff_isVertex, OnVertex, isVertex_congr same (D.rk_le_top w), same _ (D.rk_le_top w)]

/-- The vertices are found by the signs of sums of at most three degrees, with integer coefficients of absolute value at
most the rank (proof of Proposition 24.1). -/
theorem onVertex_iff (h₀ : ⊥ ∈ 𝒲) (h₁ : ⊤ ∈ 𝒲) (hw : w ∈ 𝒲) : D.OnVertex 𝒲 w ↔
    (∀ x ∈ 𝒲, D.rk x = D.rk w → D.deg x ≤ D.deg w) ∧ ∀ x ∈ 𝒲, ∀ y ∈ 𝒲, D.rk x < D.rk w → D.rk w < D.rk y →
      ((D.rk y : ℝ) - D.rk w) * D.deg x + ((D.rk w : ℝ) - D.rk x) * D.deg y < ((D.rk y : ℝ) - D.rk x) * D.deg w := by
  simpa only [Set.forall_mem_image] using! (D.isPlot_of h₀ h₁).isVertex_iff (p := D.point w) ⟨w, hw, rfl⟩

/-- Between consecutive vertices the polygon is linear (proof of Proposition 24.1). -/
theorem polygonOf_eq_of_onVertex (h₀ : ⊥ ∈ 𝒲) (h₁ : ⊤ ∈ 𝒲) (ha : D.OnVertex 𝒲 a) (hb : D.OnVertex 𝒲 b)
    (hc : ∀ x ∈ 𝒲, D.OnVertex 𝒲 x → D.rk x ≤ D.rk a ∨ D.rk b ≤ D.rk x) {g : ℕ} (hg : D.rk a ≤ g) (hg' : g ≤ D.rk b) :
    ((D.rk b : ℝ) - D.rk a) * D.polygonOf 𝒲 g = ((D.rk b : ℝ) - g) * D.deg a + ((g : ℝ) - D.rk a) * D.deg b := by
  rw [ha.2, hb.2]
  refine (D.concave_polygonOf h₀ h₁).chord_eq hg hg' (D.rk_le_top b) fun c left right vertex => ?_
  obtain ⟨x, hx, same⟩ := (D.isPlot_of h₀ h₁).mem_of_isVertex (right.le.trans (D.rk_le_top b)) vertex
  obtain ⟨rfl, on⟩ := Prod.mk.inj same
  exact (hc x hx ⟨vertex, on⟩).elim left.not_ge right.not_ge

end Degree

end QL

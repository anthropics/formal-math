/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Slope.Polygon

/-! # The polygons `p_𝒲` of finite sets of saturated submodules (P01 Definition 10.12, Lemma 10.13) -/

public section

namespace QL.Degree

variable {α α' : Type} [Lattice α] [BoundedOrder α] [Lattice α'] [BoundedOrder α'] (D : Degree α) {w : α} {g : ℕ}
  {𝒲 𝒲' : Finset α}

/-- The point of `w` is a vertex of the upper boundary of the convex hull of the points of `𝒲`. -/
@[expose] def OnVertex (𝒲 : Finset α) (w : α) : Prop :=
  IsVertex (D.rk ⊤) (D.polygonOf 𝒲) (D.rk w) ∧ D.deg w = D.polygonOf 𝒲 (D.rk w)

theorem Emb.polygonOf_eq {D : Degree α} {D' : Degree α'} (e : Iso D' D) (𝒲 : Finset α') :
    D'.polygonOf 𝒲 = D.polygonOf (𝒲.map e.toEmb.toEmbedding) := by
  rw [polygonOf, polygonOf, e.point_eq, Set.image_comp, Finset.coe_map]; rfl

section
variable (h₀ : ⊥ ∈ 𝒲) (h₁ : ⊤ ∈ 𝒲)
include h₀ h₁

theorem isPlot_of : IsPlot (D.rk ⊤) (D.point '' 𝒲) := D.isPlot_image h₀ h₁

theorem concave_polygonOf : ConcaveUpTo (D.rk ⊤) (D.polygonOf 𝒲) := (D.isPlot_of h₀ h₁).concave

theorem deg_le_polygonOf (hw : w ∈ 𝒲) : D.deg w ≤ D.polygonOf 𝒲 (D.rk w) :=
  (D.isPlot_of h₀ h₁).le_majorant ⟨w, hw, rfl⟩

theorem polygonOf_le {u : ℕ → ℝ} (hu : ConcaveUpTo (D.rk ⊤) u) (h : ∀ w ∈ 𝒲, D.deg w ≤ u (D.rk w))
    (hg : g ≤ D.rk ⊤) : D.polygonOf 𝒲 g ≤ u g :=
  (D.isPlot_of h₀ h₁).majorant_le hu (by rintro _ ⟨w, hw, rfl⟩; exact h w hw) hg

theorem polygonOf_zero : D.polygonOf 𝒲 0 = 0 := D.majorant_zero h₀ h₁

theorem polygonOf_top : D.polygonOf 𝒲 (D.rk ⊤) = D.deg ⊤ := D.majorant_top h₀ h₁

theorem polygonOf_le_polygon (hg : g ≤ D.rk ⊤) : D.polygonOf 𝒲 g ≤ D.polygon g :=
  D.polygonOf_le h₀ h₁ D.concave_polygon (fun w _ => D.deg_le_polygon w) hg

theorem polygonOf_mono (h : 𝒲 ⊆ 𝒲') (hg : g ≤ D.rk ⊤) : D.polygonOf 𝒲 g ≤ D.polygonOf 𝒲' g :=
  D.polygonOf_le h₀ h₁ (D.concave_polygonOf (h h₀) (h h₁)) (fun _ hw => D.deg_le_polygonOf (h h₀) (h h₁) (h hw)) hg

theorem polygonOf_of_isTerm (hw : w ∈ 𝒲) (ht : D.IsTerm w) : D.polygonOf 𝒲 (D.rk w) = D.deg w :=
  ((D.polygonOf_le_polygon h₀ h₁ (D.rk_le_top w)).trans ht.polygon_rk.le).antisymm (D.deg_le_polygonOf h₀ h₁ hw)

/-- The remark after P01 Definition 10.12: for a set of terms, `p_𝒲` interpolates linearly between consecutive
members. -/
theorem polygonOf_eq_of_isTerm (ht : ∀ w ∈ 𝒲, D.IsTerm w) {a b : α} (ha : a ∈ 𝒲) (hb : b ∈ 𝒲)
    (hab : a < b) (hc : ∀ c ∈ 𝒲, a < c → b ≤ c) (hg : D.rk a ≤ g) (hg' : g ≤ D.rk b) :
    D.polygonOf 𝒲 g = D.deg a + ((g : ℝ) - D.rk a) * D.slope a b := by
  have chord := (D.concave_polygonOf h₀ h₁).chord_eq hg hg' (D.rk_le_top b) fun k left right vertex => by
    obtain ⟨c, mem, same⟩ := (D.isPlot_of h₀ h₁).mem_of_isVertex (right.le.trans (D.rk_le_top b)) vertex
    obtain rfl : D.rk c = k := congrArg Prod.fst same
    have lt : a < c := lt_of_le_not_ge (((ht a ha).le_total (ht c mem)).resolve_right fun le =>
      left.not_ge (D.rk_mono le)) fun le => left.not_ge (D.rk_mono le)
    exact right.not_ge (D.rk_mono (hc c mem lt))
  rw [D.polygonOf_of_isTerm h₀ h₁ ha (ht a ha), D.polygonOf_of_isTerm h₀ h₁ hb (ht b hb)] at chord
  refine mul_left_cancel₀ (D.rk_sub_pos hab).ne' ?_
  linear_combination chord - ((g : ℝ) - D.rk a) * D.slope_mul hab

/-- P01 Lemma 10.13 -/
theorem mem_of_polygon_le {η : ℝ} (_hη : 0 ≤ η) (hp : ∀ g ≤ D.rk ⊤, D.polygon g ≤ D.polygonOf 𝒲 g + η)
    (ht : D.IsTerm w) (hb : w ≠ ⊥) (hw : w ≠ ⊤) (hgap : 2 * η < D.succSlope (D.rk w) - D.succSlope (D.rk w + 1)) :
    w ∈ 𝒲 := by
  have rk_pos : 0 < D.rk w := Nat.pos_of_ne_zero fun e => hb (D.eq_bot_of_rk e)
  have rk_lt : D.rk w < D.rk ⊤ := D.rk_strictMono hw.lt_top
  have neighbors_lt : D.polygon (D.rk w - 1) + D.polygon (D.rk w + 1) < 2 * D.polygonOf 𝒲 (D.rk w) :=
    calc D.polygon (D.rk w - 1) + D.polygon (D.rk w + 1) < 2 * D.polygon (D.rk w) - 2 * η := by
          simp only [succSlope, Nat.add_sub_cancel] at hgap
          linarith
      _ ≤ 2 * D.polygonOf 𝒲 (D.rk w) := by linarith [hp _ rk_lt.le]
  have vertex : D.polygonOf 𝒲 (D.rk w - 1) + D.polygonOf 𝒲 (D.rk w + 1) < 2 * D.polygonOf 𝒲 (D.rk w) :=
    (add_le_add (D.polygonOf_le_polygon h₀ h₁ (by omega)) (D.polygonOf_le_polygon h₀ h₁ rk_lt)).trans_lt neighbors_lt
  obtain ⟨x, hx, e⟩ := (D.isPlot_of h₀ h₁).mem_of_isVertex rk_lt.le (.inr (.inr vertex))
  obtain ⟨same_rk, deg_eq : D.deg x = D.polygonOf 𝒲 _⟩ := Prod.mk.inj e
  have criterion := D.isTerm_of_concave (w := x) (same_rk ▸ rk_pos) (same_rk ▸ rk_lt) D.concave_polygon
    (fun _ => D.dmax_le_polygon) (by rwa [same_rk, deg_eq])
  exact criterion.1.eq_of_rk_eq ht same_rk ▸ hx

end

theorem polygonOf_pair [DecidableEq α] (hg : g ≤ D.rk ⊤) : D.polygonOf {⊥, ⊤} g = g * D.mu := by
  rcases (bot_le : (⊥ : α) ≤ ⊤).eq_or_lt with e | h
  · obtain rfl : g = 0 := by rw [← e, D.rk_bot] at hg; omega
    rw [D.polygonOf_zero (by simp) (by simp)]; simp
  rw [D.polygonOf_eq_of_isTerm (by simp) (by simp) (by simp [D.isTerm_bot, D.isTerm_top]) (by simp) (by simp) h
    (by simp) (by simp [D.rk_bot]) hg]
  simp [D.rk_bot, D.deg_bot, mu]

end QL.Degree

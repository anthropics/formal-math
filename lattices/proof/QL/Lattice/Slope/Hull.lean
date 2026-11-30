/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Slope.Polygon
public import QL.Analysis.Polygon.Hull

/-! # The upper boundary of the convex hull of the points `(rk W, deg W)` (P01 Corollary 10.8, Definition 10.9) -/

public section

namespace QL.Degree

open Set

variable {α : Type} [Lattice α] [BoundedOrder α] (D : Degree α) {S : Set α} {w : α} {x : ℝ} {g : ℕ}

/-- The point `(rk W, deg W)` of `ℝ²`. -/
@[expose] def pointR (w : α) : ℝ × ℝ := (D.rk w, D.deg w)

/-- The canonical polygon `p_M : [0, r] → ℝ` (P01 Definition 10.9). -/
@[expose] noncomputable def polygonR : ℝ → ℝ := upperBoundary (range D.pointR)

private theorem image_pointR (S : Set α) : D.pointR '' S = Prod.map (↑) id '' (D.point '' S) := image_comp
    (Prod.map Nat.cast id : _ → ℝ × ℝ) D.point S

private theorem range_pointR : range D.pointR = Prod.map (↑) id '' range D.point := range_comp
    (Prod.map Nat.cast id : _ → ℝ × ℝ) D.point

theorem isGreatest_upperBoundary (h₀ : ⊥ ∈ S) (h₁ : ⊤ ∈ S) (hx : x ∈ Icc (0 : ℝ) (D.rk ⊤)) :
    IsGreatest {y | (x, y) ∈ convexHull ℝ (D.pointR '' S)} (upperBoundary (D.pointR '' S) x) :=
  (D.isPlot_image h₀ h₁).isGreatest_upperBoundary (D.image_pointR S) hx

theorem isGreatest_polygonR (hx : x ∈ Icc (0 : ℝ) (D.rk ⊤)) :
    IsGreatest {y | (x, y) ∈ convexHull ℝ (range D.pointR)} (D.polygonR x) :=
  D.isPlot.isGreatest_upperBoundary D.range_pointR hx

/-- On the integers `polygonR` is `polygon`. -/
theorem polygonR_natCast (g : ℕ) : D.polygonR g = D.polygon g := congrArg (upperBoundary · _) D.range_pointR

/-- The boundary of the hull interpolates the polygon on `{0, …, r}`. -/
theorem polygonR_eq_interp (hx : x ∈ Icc (0 : ℝ) (D.rk ⊤)) : D.polygonR x = interp D.polygon x :=
  D.isPlot.upperBoundary_eq_interp D.range_pointR hx

theorem polygonR_le {u : ℝ → ℝ} (hu : ConcaveOn ℝ (Icc (0 : ℝ) (D.rk ⊤)) u)
    (h : ∀ w, D.deg w ≤ u (D.rk w)) (hx : x ∈ Icc (0 : ℝ) (D.rk ⊤)) : D.polygonR x ≤ u x :=
  (convexHull_min (by rintro _ ⟨w, rfl⟩; exact ⟨natCast_mem_Icc (D.rk_le_top w), h w⟩) hu.convex_hypograph
    (D.isGreatest_polygonR hx).1).2

/-- P01 Definition 10.9: `p_M` is the least concave function on `[0, r]` with `p_M(g) ≥ d_M(g)` at the integers. -/
theorem isLeast_polygonR :
    ConcaveOn ℝ (Icc (0 : ℝ) (D.rk ⊤)) D.polygonR ∧ (∀ g ≤ D.rk ⊤, D.dmax g ≤ D.polygonR g) ∧
      ∀ u : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) (D.rk ⊤)) u → (∀ g ≤ D.rk ⊤, D.dmax g ≤ u g) →
      ∀ x ∈ Icc (0 : ℝ) (D.rk ⊤), D.polygonR x ≤ u x :=
  ⟨D.isPlot.concaveOn_upperBoundary D.range_pointR, fun g hg => D.polygonR_natCast g ▸ D.dmax_le_polygon hg,
    fun _ hu h _ => D.polygonR_le hu fun w => (D.deg_le_dmax w).trans (h _ (D.rk_le_top w))⟩

/-- The boundary is the polygon if all points lie below the majorant of the points of `S`. -/
private theorem upperBoundary_eq_of_deg_le (h₀ : ⊥ ∈ S) (h₁ : ⊤ ∈ S)
    (h : ∀ w, D.deg w ≤ majorant (D.point '' S) (D.rk w)) :
    EqOn (upperBoundary (D.pointR '' S)) D.polygonR (Icc (0 : ℝ) (D.rk ⊤)) := fun _ hx =>
  le_antisymm ((D.isGreatest_polygonR hx).2
    (convexHull_mono (image_subset_range ..) (D.isGreatest_upperBoundary h₀ h₁ hx).1))
    (D.polygonR_le ((D.isPlot_image h₀ h₁).concaveOn_upperBoundary (D.image_pointR S)) (D.image_pointR S ▸ h) hx)

/-- Proof of (Characterization) of P01 Corollary 10.8, vertices: by (Finiteness) the boundary is that of the convex hull
of finitely many points. The proof uses this as `IsPlot.mem_of_isVertex`: the vertices are points of members. -/
theorem exists_finite_upperBoundary_eq :
    ∃ S : Set α, S.Finite ∧ ⊥ ∈ S ∧ ⊤ ∈ S ∧ EqOn (upperBoundary (D.pointR '' S)) D.polygonR (Icc (0 : ℝ) (D.rk ⊤)) := by
  have h₀ : ⊥ ∈ {w | min (D.deg ⊥) (D.deg ⊤) ≤ D.deg w} := min_le_left (D.deg ⊥) _
  have h₁ : ⊤ ∈ {w | min (D.deg ⊥) (D.deg ⊤) ≤ D.deg w} := min_le_right _ (D.deg ⊤)
  have plot := D.isPlot_image h₀ h₁
  refine ⟨_, D.finite_le _, h₀, h₁, D.upperBoundary_eq_of_deg_le h₀ h₁ fun w => ?_⟩
  rcases le_total (min (D.deg ⊥) (D.deg ⊤)) (D.deg w) with h | h
  · exact plot.le_majorant ⟨w, h, rfl⟩
  · refine h.trans ((min_le_min ?_ ?_).trans (plot.concave.min_le (D.rk_le_top w)))
    · exact D.rk_bot ▸ plot.le_majorant ⟨⊥, h₀, rfl⟩
    · exact plot.le_majorant ⟨⊤, h₁, rfl⟩

variable {D} in
theorem Semistable.polygonR_eq (h : D.Semistable) (hx : x ∈ Icc (0 : ℝ) (D.rk ⊤)) : D.polygonR x = x * D.mu := by
  obtain ⟨j, hj, lower, upper⟩ := exists_mem_step (D.rk_strictMono h.1).ne_zero hx
  rw [D.polygonR_eq_interp hx, interp_eq_secant lower upper, secant, h.polygon_eq hj.le, h.polygon_eq hj]
  push_cast
  ring

section

variable {P : Set (ℝ × ℝ)} (points : range D.pointR ⊆ P)
  (below : ∀ p ∈ P, p.1 ∈ Icc (0 : ℝ) (D.rk ⊤) ∧ p.2 ≤ D.polygonR p.1)
include points below

private theorem isGreatest_of_below (hx : x ∈ Icc (0 : ℝ) (D.rk ⊤)) :
    IsGreatest {y | (x, y) ∈ convexHull ℝ P} (D.polygonR x) :=
  ⟨convexHull_mono points (D.isGreatest_polygonR hx).1,
    fun _ hy => (convexHull_min below D.isLeast_polygonR.1.convex_hypograph hy).2⟩

/-- Further points on or below the polygon do not change the boundary. -/
theorem upperBoundary_eq : EqOn (upperBoundary P) D.polygonR (Icc (0 : ℝ) (D.rk ⊤)) := fun _ hx =>
  (D.isGreatest_of_below points below hx).csSup_eq

private theorem underHull_eq_of_below : underHull P = {p | p.1 ∈ Icc (0 : ℝ) (D.rk ⊤) ∧ p.2 ≤ D.polygonR p.1} :=
  Set.ext fun _ => ⟨fun ⟨_, hy, le⟩ =>
    (convexHull_min below D.isLeast_polygonR.1.convex_hypograph hy).imp_right le.trans,
    fun ⟨hx, le⟩ => ⟨_, (D.isGreatest_of_below points below hx).1, le⟩⟩

end

/-- … nor its vertices. -/
theorem upperVertices_eq {P : Set (ℝ × ℝ)} (points : range D.pointR ⊆ P)
    (below : ∀ p ∈ P, p.1 ∈ Icc (0 : ℝ) (D.rk ⊤) ∧ p.2 ≤ D.polygonR p.1) :
    upperVertices P = upperVertices (range D.pointR) := by
  rw [upperVertices, D.underHull_eq_of_below points below, upperVertices, D.isPlot.underHull_eq D.range_pointR]
  rfl

/-- The vertices of the boundary are those of the polygon on `{0, …, r}`. -/
theorem mem_upperVertices_iff {p : ℝ × ℝ} :
    p ∈ upperVertices (range D.pointR) ↔ ∃ g ≤ D.rk ⊤, IsVertex (D.rk ⊤) D.polygon g ∧ p = ((g : ℝ), D.polygon g) :=
  D.isPlot.mem_upperVertices_iff D.range_pointR

/-- (Characterization) of P01 Corollary 10.8, second assertion, for the hull in `ℝ²`: a saturated submodule is a term if
and only if its point is a vertex … -/
theorem isTerm_iff_mem_upperVertices : D.IsTerm w ↔ D.pointR w ∈ upperVertices (range D.pointR) := by
  simp only [isTerm_iff_isVertex, mem_upperVertices_iff, pointR, Prod.mk.injEq, Nat.cast_inj]
  exact ⟨fun h => ⟨_, D.rk_le_top w, h.1, rfl, h.2⟩, fun ⟨_, _, h, e, h'⟩ => e ▸ ⟨h, h'⟩⟩

/-- … and the points of the terms are all the vertices. -/
theorem upperVertices_range : upperVertices (range D.pointR) = D.pointR '' {w | D.IsTerm w} := by
  refine Subset.antisymm (fun p hp => ?_) (image_subset_iff.2 fun _ => D.isTerm_iff_mem_upperVertices.1)
  obtain ⟨g, hg, hv, rfl⟩ := D.mem_upperVertices_iff.1 hp
  obtain ⟨w, hw, rfl⟩ := D.exists_isTerm_of_isVertex hg hv
  exact ⟨w, hw, by rw [hw.polygon_rk, pointR]⟩

/-- A set that contains all terms has the same upper boundary. -/
theorem upperBoundary_image_eq (h : ∀ w, D.IsTerm w → w ∈ S) :
    EqOn (upperBoundary (D.pointR '' S)) D.polygonR (Icc (0 : ℝ) (D.rk ⊤)) :=
  D.upperBoundary_eq_of_deg_le (h _ D.isTerm_bot) (h _ D.isTerm_top) fun w =>
    (D.deg_le_polygon w).trans_eq (D.majorant_eq_polygon h (D.rk_le_top w)).symm

end QL.Degree

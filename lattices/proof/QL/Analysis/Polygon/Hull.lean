/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Polygon.Majorant
public import QL.Analysis.Polygon.Vertices

/-! # The upper boundary of the convex hull of a plot (P01 Corollary 10.8, Definition 10.9) -/

public section

namespace QL.IsPlot

open Set

variable {r g : ℕ} {P : Set (ℕ × ℝ)} {Q : Set (ℝ × ℝ)} {x : ℝ} (h : IsPlot r P) (hQ : Q = Prod.map (↑) id '' P)
include h hQ

/-- The points of the majorant lie in the hull: its vertices are points of the plot, the others lie on chords. -/
private theorem majorant_mem (hg : g ≤ r) : ((g : ℝ), majorant P g) ∈ convexHull ℝ Q := by
  have vertex_mem (a) (ha : a ≤ r) (va : IsVertex r (majorant P) a) : ((a : ℝ), majorant P a) ∈ convexHull ℝ Q :=
    subset_convexHull _ _ (hQ ▸ ⟨_, h.mem_of_isVertex ha va, rfl⟩)
  obtain ⟨a, b, ha, hb, hr, va, vb, -, e⟩ := h.concave.exists_chord hg
  rcases (ha.trans hb).eq_or_lt with rfl | hab
  · exact le_antisymm ha hb ▸ vertex_mem a hr va
  have left : (0 : ℝ) ≤ (g : ℝ) - a := sub_nonneg.2 (by exact_mod_cast ha)
  have right : (0 : ℝ) ≤ (b : ℝ) - g := sub_nonneg.2 (by exact_mod_cast hb)
  have width : (0 : ℝ) < (b : ℝ) - a := sub_pos.2 (by exact_mod_cast hab)
  convert convex_convexHull ℝ Q (vertex_mem a (by omega) va) (vertex_mem b hr vb) (div_nonneg right width.le)
    (div_nonneg left width.le) (by field_simp; ring) using 1
  ext <;> simp <;> field_simp
  · ring
  · linarith

private theorem isGreatest_interp (hx : x ∈ Icc (0 : ℝ) r) :
    IsGreatest {y | (x, y) ∈ convexHull ℝ Q} (interp (majorant P) x) :=
  ⟨graph_interp_mem (convex_convexHull ℝ Q) (fun _ => h.majorant_mem hQ) hx,
    fun _ hy => (h.hull_subset h.concave (fun _ => h.le_majorant) (hQ ▸ hy)).2⟩

/-- The upper boundary of the hull interpolates the majorant. -/
theorem upperBoundary_eq_interp (hx : x ∈ Icc (0 : ℝ) r) : upperBoundary Q x = interp (majorant P) x :=
  (h.isGreatest_interp hQ hx).csSup_eq

theorem isGreatest_upperBoundary (hx : x ∈ Icc (0 : ℝ) r) :
    IsGreatest {y | (x, y) ∈ convexHull ℝ Q} (upperBoundary Q x) :=
  h.upperBoundary_eq_interp hQ hx ▸ h.isGreatest_interp hQ hx

theorem concaveOn_upperBoundary : ConcaveOn ℝ (Icc (0 : ℝ) r) (upperBoundary Q) :=
  h.concave.concaveOn_interp.congr fun _ hx => (h.upperBoundary_eq_interp hQ hx).symm

theorem underHull_eq : underHull Q = under r (upperBoundary Q) :=
  Set.ext fun _ => ⟨fun ⟨_, hy, le⟩ =>
    have mem := (h.hull_subset h.concave (fun _ => h.le_majorant) (hQ ▸ hy :)).1
    ⟨mem, le.trans ((h.isGreatest_upperBoundary hQ mem).2 hy)⟩,
    fun ⟨mem, le⟩ => ⟨_, (h.isGreatest_upperBoundary hQ mem).1, le⟩⟩

/-- The extreme points of the region under the hull are the vertices of the majorant. -/
theorem mem_upperVertices_iff {p : ℝ × ℝ} :
    p ∈ upperVertices Q ↔ ∃ g ≤ r, IsVertex r (majorant P) g ∧ p = ((g : ℝ), majorant P g) := by
  rw [upperVertices, h.underHull_eq hQ, h.concave.mem_extremePoints_iff fun _ => h.upperBoundary_eq_interp hQ]

end QL.IsPlot

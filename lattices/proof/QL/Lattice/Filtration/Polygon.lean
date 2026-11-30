/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Filtration.Profile

/-! # The canonical polygon of a Euclidean lattice and its vertices -/

public section

namespace QL.Euclid

open Real Set

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L W : Submodule ℤ F} {Y : ℕ → Submodule ℤ F}
  {i j k : ℕ} {x : ℝ}

/-- The point `(rk W, ln det W)` of a sublattice. -/
@[expose] noncomputable def point (W : Submodule ℤ F) : ℝ × ℝ := (latticeRank W, log (covolume W))

/-- The vertices of the graph of the canonical polygon, the end points included. -/
@[expose] def vertices (L : Submodule ℤ F) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) (latticeRank L) ∧ polygon L p.1 ≤ p.2}.extremePoints ℝ

variable [FiniteDimensional ℝ F]

namespace IsDiscreteLattice

variable (h : IsDiscreteLattice L)
include h

theorem convexOn_polygon : ConvexOn ℝ (Icc 0 (latticeRank L : ℝ)) (polygon L) :=
  (degree h).isLeast_polygonR.1.neg.congr fun _ hx => (h.polygon_eq hx).symm

theorem polygon_le (hW : W ≤ L) : polygon L (latticeRank W) ≤ log (covolume W) :=
  (h.polygon_eq (h.rk_mem_Icc hW)).trans_le (neg_le.1 (h.deg_le_polygonR hW))

theorem le_polygon {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc 0 (latticeRank L : ℝ)) f)
    (hle : ∀ W ≤ L, f (latticeRank W) ≤ log (covolume W)) (hx : x ∈ Icc 0 (latticeRank L : ℝ)) : f x ≤ polygon L x := by
  rw [h.polygon_eq hx]
  exact le_neg.1 ((degree h).polygonR_le hf.neg (fun W => neg_le_neg (hle _ W.2.le)) hx)

/-- A line below the points of all sublattices lies below the polygon. -/
theorem line_le_polygon {a b : ℝ} (hle : ∀ W ≤ L, a * latticeRank W + b ≤ log (covolume W))
    (hx : x ∈ Icc 0 (latticeRank L : ℝ)) :
    a * x + b ≤ polygon L x :=
  h.le_polygon (((LinearMap.mul ℝ ℝ a).convexOn (convex_Icc ..)).add_const b) hle hx

/-- A sublattice whose point lies on the polygon is primitive. -/
theorem isSat_of_polygon_eq (hW : W ≤ L) (e : polygon L (latticeRank W) = log (covolume W)) : IsSaturated W L := by
  by_contra hs
  have := h.polygon_le (satOf L W).2.le
  rw [h.rk_satOf hW, e] at this
  exact (h.deg_lt_satOf hW hs).not_ge (neg_le_neg this)

theorem mem_vertices_iff_isVertex {p : ℝ × ℝ} :
    p ∈ vertices L ↔
      ∃ g ≤ latticeRank L, QL.IsVertex (latticeRank L) (degree h).polygon g ∧ p = ((g : ℝ), -(degree h).polygon g) := by
  let f : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ := (LinearEquiv.refl ℝ ℝ).prodCongr (.neg ℝ)
  have reflected : {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) (latticeRank L) ∧ polygon L p.1 ≤ p.2} =
      f '' under (latticeRank L) (degree h).polygonR :=
    f.image_eq_preimage_symm _ ▸ Set.ext fun z => and_congr_right fun hz => h.polygon_eq hz ▸ neg_le
  rw [vertices, reflected, ← image_extremePoints, f.image_eq_preimage_symm, mem_preimage,
    ConcaveUpTo.mem_extremePoints_iff (n := latticeRank L) (degree h).concave_polygon
      fun _ => (degree h).polygonR_eq_interp]
  simp [f, Prod.ext_iff, neg_eq_iff_eq_neg]

/-- The vertices are the end points and the points at which the slope changes. -/
theorem mem_vertices_iff {p : ℝ × ℝ} :
    p ∈ vertices L ↔
      ∃ g ≤ latticeRank L, (g = 0 ∨ g = latticeRank L ∨
        successiveNormalizedDet L g ≠ successiveNormalizedDet L (g + 1)) ∧
      p = ((g : ℝ), polygon L g) := by
  rw [h.mem_vertices_iff_isVertex]
  refine exists_congr fun g => and_congr_right fun hg => and_congr ?_ (by rw [h.polygon_natCast hg])
  rcases g with _ | g
  · simp [QL.IsVertex]
  rcases hg.eq_or_lt with e | lt
  · simp [QL.IsVertex, e]
  have concave := (degree h).concave_polygon g lt
  rw [QL.IsVertex, h.ndj_eq (by omega) hg, h.ndj_eq (j := g + 1 + 1) (by omega) lt, Ne, exp_eq_exp]
  simp only [Degree.succSlope, Nat.add_sub_cancel]
  exact or_congr_right (or_congr_right
    ⟨fun H e => by linarith, fun H => lt_of_le_of_ne (by linarith) fun e => H (by linarith)⟩)

/-- The sublattices whose points are vertices are the terms. -/
theorem point_mem_vertices_iff (hW : W ≤ L) : point W ∈ vertices L ↔ ∃ i ≤ (degree h).len, term h i = W := by
  have key (w : Sat L) : point w.1 ∈ vertices L ↔ (degree h).IsTerm w := by
    rw [h.mem_vertices_iff_isVertex, (degree h).isTerm_iff_isVertex]
    simp only [point, Prod.mk.injEq, Nat.cast_inj]
    refine ⟨?_, fun H => ⟨_, h.rk_mono w.2.le, H.1, rfl, neg_eq_iff_eq_neg.1 H.2⟩⟩
    rintro ⟨_, -, hv, rfl, e⟩
    exact ⟨hv, neg_eq_iff_eq_neg.2 e⟩
  constructor
  · intro H
    have hs : IsSaturated W L := by
      obtain ⟨g, -, -, e⟩ := h.mem_vertices_iff.1 H
      exact h.isSat_of_polygon_eq hW (by rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2])
    obtain ⟨i, hi, e⟩ := (degree h).isTerm_iff.1 ((key ⟨W, hs⟩).1 H)
    exact ⟨i, hi, (congrArg Subtype.val e).symm⟩
  · rintro ⟨i, -, rfl⟩
    exact (key _).2 ((degree h).isTerm_term i)

/-- Every vertex is the point of exactly one sublattice. -/
theorem existsUnique_point_eq {p : ℝ × ℝ} (hp : p ∈ vertices L) : ∃! W, W ≤ L ∧ point W = p := by
  obtain ⟨g, hg, hv, rfl⟩ := h.mem_vertices_iff_isVertex.1 hp
  obtain ⟨w, hw, rfl⟩ := (degree h).exists_isTerm_of_isVertex hg hv
  refine ⟨w.1, ⟨w.2.le, Prod.ext rfl (neg_eq_iff_eq_neg.1 hw.polygon_rk.symm)⟩, fun W ⟨hW, e⟩ => ?_⟩
  obtain ⟨i, -, rfl⟩ := (h.point_mem_vertices_iff hW).1 (e ▸ hp)
  exact congrArg Subtype.val (((degree h).isTerm_term i).eq_of_rk_eq hw (Nat.cast_injective (Prod.mk.inj e).1))

end IsDiscreteLattice

namespace IsCanonical

variable (hY : IsCanonical L Y k) (h : IsDiscreteLattice L)
include hY h

/-- The terms are the sublattices whose points are vertices of the polygon. -/
theorem point_mem_vertices_iff (hW : W ≤ L) : point W ∈ vertices L ↔ ∃ i ≤ k, Y i = W := by
  obtain ⟨rfl, e⟩ := (isCanonical_iff h).1 hY
  exact (h.point_mem_vertices_iff hW).trans (exists_congr fun i => and_congr_right fun hi => by rw [e i hi])

/-- (Characterization) in P01 Corollary 10.8: the points of the terms lie on the polygon. -/
theorem polygon_rk (hi : i ≤ k) : polygon L (latticeRank (Y i)) = log (covolume (Y i)) := by
  obtain ⟨g, -, -, e⟩ := h.mem_vertices_iff.1 ((hY.point_mem_vertices_iff h (hY.isSat i hi).le).2 ⟨i, hi, rfl⟩)
  rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2]

theorem ndj_eq (hi : i < k) (h1 : latticeRank (Y i) < j) (h2 : j ≤ latticeRank (Y (i + 1))) :
    successiveNormalizedDet L j = normalizedDet (quotientLattice (Y i) (Y (i + 1))) := by
  obtain ⟨rfl, e⟩ := (isCanonical_iff h).1 hY
  rw [e i hi.le] at h1 ⊢
  rw [e _ hi] at h2 ⊢
  exact ndj_eq_stepNd h h1 h2

/-- Text after P01 Definition 10.9: if `nd_j ≠ nd_{j+1}`, then `j` is the rank of a term. -/
theorem exists_rk_eq (hj : j < latticeRank L) (hne : successiveNormalizedDet L j ≠ successiveNormalizedDet L (j + 1)) :
    ∃ i < k, latticeRank (Y i) = j := by
  have hv := h.mem_vertices_iff.2 ⟨j, hj.le, .inr (.inr hne), rfl⟩
  obtain ⟨W, ⟨hW, e⟩, -⟩ := h.existsUnique_point_eq hv
  obtain ⟨i, hi, rfl⟩ := (hY.point_mem_vertices_iff h hW).1 (e ▸ hv)
  have r : latticeRank (Y i) = j := Nat.cast_injective (Prod.mk.inj e).1
  exact ⟨i, hi.lt_of_ne fun e => hj.ne' (by rw [← r, e, hY.last]), r⟩

end IsCanonical

/-- The polygon of a semistable lattice is a segment. -/
theorem Semistable.polygon_eq (hs : Semistable L) (h : IsDiscreteLattice L) (hx : x ∈ Icc 0 (latticeRank L : ℝ)) :
    polygon L x = log (normalizedDet L) * x := by
  rw [h.polygon_eq hx, (h.semistable_iff.1 hs).polygonR_eq hx, h.mu_degree, h.nd_eq_exp, log_exp, neg_mul, mul_comm]

theorem Semistable.ndj_eq (hs : Semistable L) (h : IsDiscreteLattice L) (h1 : 1 ≤ j) (hj : j ≤ latticeRank L) :
    successiveNormalizedDet L j = normalizedDet L := by
  have one_le : (1 : ℝ) ≤ j := mod_cast h1
  have le : (j : ℝ) ≤ latticeRank L := mod_cast hj
  rw [successiveNormalizedDet, hs.polygon_eq h ⟨by linarith, le⟩, hs.polygon_eq h ⟨by linarith, by linarith⟩, ← mul_sub,
    sub_sub_cancel, mul_one, exp_log h.nd_pos]

end QL.Euclid

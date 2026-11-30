/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Polygon.Interp

/-! # The least concave majorant, the boundary of the hull, of a set of points over `{0, …, r}` -/

public section

namespace QL

/-- The points of `P` lie over `{0, …, r}`, some over `0` and over `r`, and finitely many above each level. -/
structure IsPlot (r : ℕ) (P : Set (ℕ × ℝ)) : Prop where
  le : ∀ p ∈ P, p.1 ≤ r
  zero : ∃ y, (0, y) ∈ P
  last : ∃ y, (r, y) ∈ P
  finite : ∀ c, {p ∈ P | c ≤ p.2}.Finite

namespace IsPlot

open Set

variable {r g : ℕ} {P Q : Set (ℕ × ℝ)} (h : IsPlot r P)
include h

/-- The hull lies below the interpolation of every concave function above the points. -/
theorem hull_subset {u : ℕ → ℝ} (hu : ConcaveUpTo r u) (hP : ∀ p ∈ P, p.2 ≤ u p.1) :
    convexHull ℝ (Prod.map (↑) id '' P) ⊆ under r (interp u) := by
  refine convexHull_min ?_ hu.concaveOn_interp.convex_hypograph
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨natCast_mem_Icc (h.le p hp), by simpa using hP p hp⟩

private theorem bddAbove (x : ℝ) : BddAbove {y | (x, y) ∈ convexHull ℝ (Prod.map (↑) id '' P : Set (ℝ × ℝ))} := by
  obtain ⟨c, hc⟩ := ((h.finite 0).image Prod.snd).bddAbove
  refine ⟨max c 0, fun y hy => ?_⟩
  simpa [interp, secant] using (h.hull_subset (u := fun _ => max c 0) (fun _ _ => by linarith)
    (fun p hp => (le_total 0 p.2).elim (fun h0 => le_max_of_le_left (hc ⟨p, ⟨hp, h0⟩, rfl⟩)) le_max_of_le_right) hy).2

omit h in
private theorem mem_hull {p : ℕ × ℝ} (hp : p ∈ P) :
    ((p.1 : ℝ), p.2) ∈ convexHull ℝ (Prod.map (↑) id '' P : Set (ℝ × ℝ)) :=
  subset_convexHull ℝ _ (mem_image_of_mem _ hp)

private theorem nonempty (hg : g ≤ r) :
    {y | ((g : ℝ), y) ∈ convexHull ℝ (Prod.map (↑) id '' P : Set (ℝ × ℝ))}.Nonempty := by
  obtain ⟨y, hy⟩ := h.zero
  obtain ⟨z, hz⟩ := h.last
  obtain ⟨a, b, ha, hb, sum, e⟩ : (g : ℝ) ∈ segment ℝ (0 : ℝ) r := Icc_subset_segment (natCast_mem_Icc hg)
  exact ⟨a * y + b * z, by simpa [← e] using convex_convexHull ℝ _ (mem_hull hy) (mem_hull hz) ha hb sum⟩

theorem le_majorant {p : ℕ × ℝ} (hp : p ∈ P) : p.2 ≤ majorant P p.1 :=
  le_csSup (h.bddAbove _) (mem_hull hp)

theorem majorant_le {u : ℕ → ℝ} (hu : ConcaveUpTo r u) (hP : ∀ p ∈ P, p.2 ≤ u p.1) (hg : g ≤ r) :
    majorant P g ≤ u g :=
  csSup_le (h.nonempty hg) fun _ hy => by simpa using (h.hull_subset hu hP hy).2

theorem concave : ConcaveUpTo r (majorant P) := fun g hg => by
  refine le_sub_iff_add_le.1 (csSup_le (h.nonempty (by omega)) fun y hy => le_sub_comm.1 ?_)
  refine csSup_le (h.nonempty hg) fun z hz => ?_
  have mean : (y + z) / 2 ≤ majorant P (g + 1) := le_csSup (h.bddAbove _) <| by
    rw [mem_ofPred_eq]
    convert convex_convexHull ℝ _ hy hz one_half_pos.le one_half_pos.le (add_halves 1) using 1
    ext <;> simp <;> ring
  linarith

/-- A vertex of the majorant is a point of `P` (P01, proof of Corollary 10.8 (Characterization)). -/
theorem mem_of_isVertex (hg : g ≤ r) (hv : IsVertex r (majorant P) g) : (g, majorant P g) ∈ P := by
  by_contra hn
  set m := majorant P
  obtain ⟨y, hy, above_points⟩ : ∃ y < m g, ∀ p ∈ P, p.1 = g → p.2 ≤ y := by
    obtain ⟨y, hy, hs⟩ := (((h.finite (m g - 1)).subset (t := {p ∈ P | m g - 1 ≤ p.2 ∧ p.1 = g})
      fun p hp => ⟨hp.1, hp.2.1⟩).image Prod.snd).insert (m g - 1) |>.exists_maximal (Set.insert_nonempty _ _)
    have le_max := fun z hz => le_of_not_gt fun hlt : y < z => (hs hz hlt.le).not_gt hlt
    refine ⟨y, ?_, fun p hp e => ?_⟩
    · rcases hy with rfl | ⟨p, hp, rfl⟩
      · linarith
      · refine (hp.2.2 ▸ h.le_majorant hp.1).lt_of_ne fun e => hn ?_
        rw [show m g = p.2 from e.symm, ← hp.2.2]; exact hp.1
    · rcases le_total (m g - 1) p.2 with h0 | h0
      · exact le_max _ (Or.inr ⟨p, ⟨hp, h0, e⟩, rfl⟩)
      · exact h0.trans (le_max _ (Or.inl rfl))
  obtain ⟨z, hz, hyz, above_chord⟩ : ∃ z < m g, y ≤ z ∧ (g ≠ 0 → g ≠ r → m (g - 1) + m (g + 1) ≤ 2 * z) := by
    rcases hv with hv | hv | hv
    · exact ⟨y, hy, le_rfl, fun h _ => (h hv).elim⟩
    · exact ⟨y, hy, le_rfl, fun _ h => (h hv).elim⟩
    · exact ⟨max y ((m (g - 1) + m (g + 1)) / 2), max_lt hy (by linarith), le_max_left _ _,
        fun _ _ => by linarith [le_max_right y ((m (g - 1) + m (g + 1)) / 2)]⟩
  have lowered := h.majorant_le (u := Function.update m g z) (fun k hk => ?_) (fun p hp => ?_) hg
  · exact hz.not_ge (by simpa using lowered)
  · have hc := h.concave k hk
    by_cases e : k + 1 = g
    · subst e
      simpa [add_assoc] using above_chord (by omega) (by omega)
    · rw [Function.update_of_ne e]
      have update_le (k) : Function.update m g z k ≤ m k := by
        rcases eq_or_ne k g with rfl | e <;> simp [*, hz.le]
      linarith [update_le k, update_le (k + 2)]
  · rcases eq_or_ne p.1 g with e | e
    · rw [e, Function.update_self]; exact (above_points p hp e).trans hyz
    · rw [Function.update_of_ne e]; exact h.le_majorant hp

/-- A point of `P` is a vertex of the majorant if and only if it lies above the other points over the same abscissa and
strictly above all segments between points. -/
theorem isVertex_iff {p : ℕ × ℝ} (hp : p ∈ P) : IsVertex r (majorant P) p.1 ∧ p.2 = majorant P p.1 ↔
    (∀ q ∈ P, q.1 = p.1 → q.2 ≤ p.2) ∧ ∀ a ∈ P, ∀ b ∈ P, a.1 < p.1 → p.1 < b.1 →
      ((b.1 : ℝ) - p.1) * a.2 + ((p.1 : ℝ) - a.1) * b.2 < ((b.1 : ℝ) - a.1) * p.2 := by
  constructor
  · rintro ⟨hv, on⟩
    refine ⟨fun q hq same => on ▸ same ▸ h.le_majorant hq, fun a ha b hb left right => ?_⟩
    refine lt_of_le_of_lt ?_ (on ▸ h.concave.chord_lt left right (h.le b hb) hv)
    have left' : (0 : ℝ) ≤ p.1 - a.1 := sub_nonneg.2 (mod_cast left.le)
    have right' : (0 : ℝ) ≤ b.1 - p.1 := sub_nonneg.2 (mod_cast right.le)
    gcongr
    exacts [h.le_majorant ha, h.le_majorant hb]
  · rintro ⟨highest, above⟩
    have hv : IsVertex r (majorant P) p.1 := by
      by_contra hv
      obtain ⟨a, b, ha, hb, hr, va, vb, -, chord⟩ := h.concave.exists_chord (h.le p hp)
      have lt := above _ (h.mem_of_isVertex (ha.trans (h.le p hp)) va) _ (h.mem_of_isVertex hr vb)
        (ha.lt_of_ne fun e => hv (e ▸ va)) (hb.lt_of_ne fun e => hv (e ▸ vb))
      rw [← chord] at lt
      exact lt.not_ge (mul_le_mul_of_nonneg_left (h.le_majorant hp) (sub_nonneg.2 (mod_cast ha.trans hb)))
    exact ⟨hv, (h.le_majorant hp).antisymm (highest _ (h.mem_of_isVertex (h.le p hp) hv) rfl)⟩

/-- Two plots have the same majorant if the smaller one holds the vertices of the larger one. -/
theorem majorant_eq_of_subset (h' : IsPlot r Q) (hQ : Q ⊆ P)
    (hv : ∀ g ≤ r, IsVertex r (majorant P) g → (g, majorant P g) ∈ Q) (hg : g ≤ r) :
    majorant Q g = majorant P g := by
  refine le_antisymm (h'.majorant_le h.concave (fun p hp => h.le_majorant (hQ hp)) hg) ?_
  obtain ⟨a, b, ha, hb, hr, va, vb, -, chord⟩ := h.concave.exists_chord hg
  have at_left : majorant P a ≤ majorant Q a := h'.le_majorant (hv a (by omega) va)
  have at_right : majorant P b ≤ majorant Q b := h'.le_majorant (hv b hr vb)
  rcases (ha.trans hb).eq_or_lt with rfl | hab
  · rwa [le_antisymm hb ha]
  have left : (0 : ℝ) ≤ (g : ℝ) - a := sub_nonneg.2 (by exact_mod_cast ha)
  have right : (0 : ℝ) ≤ (b : ℝ) - g := sub_nonneg.2 (by exact_mod_cast hb)
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (b : ℝ) - a from sub_pos.2 (by exact_mod_cast hab))
  linarith [h'.concave.chord_le ha hb hr, mul_le_mul_of_nonneg_left at_left right,
    mul_le_mul_of_nonneg_left at_right left]

end IsPlot

end QL

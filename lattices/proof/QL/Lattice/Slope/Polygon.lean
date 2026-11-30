/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Slope.Canonical
public import QL.Analysis.Polygon.Majorant
import QL.Comb.Sequence

/-! # The canonical polygon (P01 Definition 10.9, Lemma 10.11)

Polygons are functions on `{0, …, r}`; the polygon on `[0, r]` of the paper is linear between integers. -/

public section

namespace QL.Degree

variable {α α' : Type} [Lattice α] [BoundedOrder α] [Lattice α'] [BoundedOrder α'] (D : Degree α) {w : α}
  {g i j : ℕ}

/-- `d_M(g)`: the supremum of the degrees of the saturated submodules of rank `g` (P01 Definition 10.4). -/
@[expose] noncomputable def dmax (g : ℕ) : ℝ := sSup (D.deg '' {w | D.rk w = g})

/-- The successive slopes `μ_j(M) = p_M(j) - p_M(j - 1)`, `1 ≤ j ≤ r` (P01 Definition 10.9). -/
@[expose] noncomputable def succSlope (j : ℕ) : ℝ := D.polygon j - D.polygon (j - 1)

theorem isPlot_image {S : Set α} (h₀ : ⊥ ∈ S) (h₁ : ⊤ ∈ S) : IsPlot (D.rk ⊤) (D.point '' S) where
  le := by rintro _ ⟨w, -, rfl⟩; exact D.rk_le_top w
  zero := ⟨D.deg ⊥, ⊥, h₀, by rw [point, D.rk_bot]⟩
  last := ⟨_, ⊤, h₁, rfl⟩
  finite c := ((D.finite_le c).image D.point).subset (by rintro _ ⟨⟨w, -, rfl⟩, h⟩; exact ⟨w, h, rfl⟩)

theorem majorant_zero {S : Set α} (h₀ : ⊥ ∈ S) (h₁ : ⊤ ∈ S) : majorant (D.point '' S) 0 = 0 := by
  obtain ⟨w, -, e⟩ := (D.isPlot_image h₀ h₁).mem_of_isVertex (Nat.zero_le _) (.inl rfl)
  rw [← (Prod.mk.inj e).2, D.eq_bot_of_rk (Prod.mk.inj e).1, D.deg_bot]

theorem majorant_top {S : Set α} (h₀ : ⊥ ∈ S) (h₁ : ⊤ ∈ S) :
    majorant (D.point '' S) (D.rk ⊤) = D.deg ⊤ := by
  obtain ⟨w, -, e⟩ := (D.isPlot_image h₀ h₁).mem_of_isVertex le_rfl (.inr (.inl rfl))
  rw [← (Prod.mk.inj e).2, D.eq_top_of_rk (Prod.mk.inj e).1.ge]

theorem isPlot : IsPlot (D.rk ⊤) (Set.range D.point) := Set.image_univ ▸ D.isPlot_image trivial trivial

private theorem exists_max (w : α) : ∃ x, D.rk x = D.rk w ∧ ∀ y, D.rk y = D.rk w → D.deg y ≤ D.deg x := by
  simpa using D.exists_max_sub 0 (S := {x | D.rk x = D.rk w}) ⟨w, rfl⟩

theorem deg_le_dmax (w : α) : D.deg w ≤ D.dmax (D.rk w) := by
  obtain ⟨x, -, h⟩ := D.exists_max w
  exact le_csSup ⟨D.deg x, by rintro _ ⟨y, hy, rfl⟩; exact h y hy⟩ ⟨w, rfl, rfl⟩

/-- (Finiteness) of P01 Lemma 10.5: the suprema `d_M(g)` are attained. -/
theorem exists_deg_eq_dmax (hg : g ≤ D.rk ⊤) : ∃ w, D.rk w = g ∧ D.deg w = D.dmax g := by
  obtain ⟨w, rfl⟩ := D.exists_rk g hg
  obtain ⟨x, hx, h⟩ := D.exists_max w
  exact ⟨x, hx, (hx ▸ D.deg_le_dmax x).antisymm
    (csSup_le ⟨_, w, rfl, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact h y hy))⟩

theorem concave_polygon : ConcaveUpTo (D.rk ⊤) D.polygon := D.isPlot.concave

theorem deg_le_polygon (w : α) : D.deg w ≤ D.polygon (D.rk w) := D.isPlot.le_majorant ⟨w, rfl⟩

theorem dmax_le_polygon (hg : g ≤ D.rk ⊤) : D.dmax g ≤ D.polygon g := by
  obtain ⟨w, rfl, e⟩ := D.exists_deg_eq_dmax hg
  exact e ▸ D.deg_le_polygon w

/-- `p_M` is the least concave majorant of `d_M`. -/
theorem polygon_le {u : ℕ → ℝ} (hu : ConcaveUpTo (D.rk ⊤) u) (h : ∀ w, D.deg w ≤ u (D.rk w)) (hg : g ≤ D.rk ⊤) :
    D.polygon g ≤ u g := D.isPlot.majorant_le hu (by rintro _ ⟨w, rfl⟩; exact h w) hg

theorem polygon_zero : D.polygon 0 = 0 := by
  rw [polygon, ← Set.image_univ]; exact D.majorant_zero trivial trivial

theorem polygon_top : D.polygon (D.rk ⊤) = D.deg ⊤ := by
  rw [polygon, ← Set.image_univ]; exact D.majorant_top trivial trivial

/-- The line of slope `t` through the point of `M^{≥ t}` lies above the polygon. -/
theorem polygon_le_line (t : ℝ) (hg : g ≤ D.rk ⊤) :
    D.polygon g ≤ D.deg (D.ge t) + t * ((g : ℝ) - D.rk (D.ge t)) := by
  have le_line := D.polygon_le (.affine _ (D.deg (D.ge t) - t * D.rk (D.ge t)) t)
    (fun w => by linarith [D.deg_sub_le_ge t w]) hg
  linarith

variable {D} in
theorem IsTerm.polygon_rk (h : D.IsTerm w) : D.polygon (D.rk w) = D.deg w := by
  obtain ⟨t, rfl⟩ := h
  exact le_antisymm (by simpa using D.polygon_le_line t (D.rk_le_top (D.ge t))) (D.deg_le_polygon _)

/-- A concave function above the points of `a` and `b` lies above the segment between them. -/
private theorem le_of_chord {a b : α} {u : ℕ → ℝ} (hu : ConcaveUpTo (D.rk ⊤) u) (hab : a < b)
    (ha : D.deg a ≤ u (D.rk a)) (hb : D.deg b ≤ u (D.rk b)) (hg : D.rk a ≤ g) (hg' : g ≤ D.rk b) :
    D.deg a + ((g : ℝ) - D.rk a) * D.slope a b ≤ u g := by
  have left : (0 : ℝ) ≤ (g : ℝ) - D.rk a := sub_nonneg.2 (by exact_mod_cast hg)
  have right : (0 : ℝ) ≤ (D.rk b : ℝ) - g := sub_nonneg.2 (by exact_mod_cast hg')
  have slope := D.slope_mul hab
  refine le_of_mul_le_mul_left ?_ (D.rk_sub_pos hab)
  have chord := hu.chord_le hg hg' (D.rk_le_top b)
  have scaled := congrArg (((g : ℝ) - D.rk a) * ·) slope
  nlinarith [mul_le_mul_of_nonneg_left ha right, mul_le_mul_of_nonneg_left hb left]

private theorem lt_len (h : D.rk (D.term i) < D.rk (D.term (i + 1))) : i < D.len := by
  by_contra hi
  rw [D.term_eq_top_iff.2 (not_lt.1 hi)] at h
  exact h.not_ge (D.rk_le_top _)

/-- The polygon is linear of slope `μ_(i+1)` between the ranks of `M_i` and `M_{i+1}`. -/
theorem polygon_eq_of_term (hi : i < D.len) (h : D.rk (D.term i) ≤ g)
    (h' : g ≤ D.rk (D.term (i + 1))) :
    D.polygon g = D.deg (D.term i) + ((g : ℝ) - D.rk (D.term i)) * D.muTerm (i + 1) := by
  have hlt := D.term_lt_term i.lt_succ_self hi
  refine le_antisymm ?_ (D.le_of_chord D.concave_polygon hlt (D.deg_le_polygon _) (D.deg_le_polygon _) h h')
  have le_line := D.polygon_le_line (D.muTerm (i + 1)) (h'.trans (D.rk_le_top _))
  have slope : D.muTerm (i + 1) * ((D.rk (D.term (i + 1)) : ℝ) - D.rk (D.term i)) =
      D.deg (D.term (i + 1)) - D.deg (D.term i) := D.slope_mul hlt
  rw [D.ge_muTerm (i := i + 1) i.succ_pos hi] at le_line
  linarith

variable {D} in
/-- The polygon of a semistable lattice is a segment. -/
theorem Semistable.polygon_eq (h : D.Semistable) (hg : g ≤ D.rk ⊤) : D.polygon g = g * D.mu := by
  have len_eq := D.len_eq_one_iff.2 h
  have term_eq : D.term 1 = ⊤ := len_eq ▸ D.term_len
  rw [D.polygon_eq_of_term (i := 0) (by omega) (by simp [D.rk_bot]) (by rwa [term_eq])]
  simp [muTerm, term_eq, mu, D.rk_bot, D.deg_bot]

/-- The remark after P01 Definition 10.9: `μ_j = μ_(i)` for `rk M_{i-1} < j ≤ rk M_i`. -/
theorem succSlope_eq_muTerm (h : D.rk (D.term i) < j) (h' : j ≤ D.rk (D.term (i + 1))) :
    D.succSlope j = D.muTerm (i + 1) := by
  have hi := D.lt_len (h.trans_le h')
  rw [succSlope, D.polygon_eq_of_term hi h.le h', D.polygon_eq_of_term hi (g := j - 1) (by omega) (by omega),
    Nat.cast_sub (by omega)]
  push_cast; ring

theorem exists_term_of_le (hj : 1 ≤ j) (h : j ≤ D.rk ⊤) :
    ∃ i < D.len, D.rk (D.term i) < j ∧ j ≤ D.rk (D.term (i + 1)) := by
  simp only [← not_le (a := j)]
  refine Nat.exists_lt_not_and_succ (p := fun i => j ≤ D.rk (D.term i)) ?_ (by rwa [D.term_len])
  rw [D.term_zero, D.rk_bot]
  omega

/-- Proof of (Characterization), vertices: by P01 Theorem 10.7 (b) the point of `M^{≥ t}` is the right endpoint of the
intersection of the boundary with the supporting line of slope `t`, hence a vertex. -/
private theorem isVertex_ge (t : ℝ) : IsVertex (D.rk ⊤) D.polygon (D.rk (D.ge t)) := by
  let P (k : ℕ) : Prop := D.polygon k = D.deg (D.ge t) + t * ((k : ℝ) - D.rk (D.ge t))
  have hF : P (D.rk (D.ge t)) := (IsTerm.polygon_rk ⟨t, rfl⟩).trans (by simp)
  have g_le := Nat.findGreatest_le (P := P) (D.rk ⊤)
  have on_line : P _ := Nat.findGreatest_spec (D.rk_le_top _) hF
  have le_g := Nat.le_findGreatest (D.rk_le_top _) hF
  have rightmost (k : ℕ) : _ → k ≤ D.rk ⊤ → ¬P k := Nat.findGreatest_is_greatest (P := P)
  generalize Nat.findGreatest P (D.rk ⊤) = g at g_le on_line le_g rightmost
  have hv : IsVertex (D.rk ⊤) D.polygon g := by
    rcases g with _ | g
    · exact .inl rfl
    refine .inr (g_le.eq_or_lt.imp_right fun h => ?_)
    have left := D.polygon_le_line t (g := g) (by omega)
    have right := (D.polygon_le_line t h).lt_of_ne (rightmost _ (Nat.lt_succ_self _) h)
    simp only [P] at on_line
    push_cast at right on_line
    rw [Nat.add_sub_cancel]
    linarith
  obtain ⟨w, e⟩ := D.isPlot.mem_of_isVertex g_le hv
  obtain ⟨rfl, deg_eq : D.deg w = D.polygon _⟩ := Prod.mk.inj e
  have le_ge : w ≤ D.ge t := D.le_ge_of_deg_sub_eq (by simp only [P] at on_line; linarith)
  exact le_antisymm (D.rk_mono le_ge) le_g ▸ hv

/-- Proof of (Characterization), vertices: a saturated submodule `W` whose point is a vertex is contained in `M^{≥ t}`
and has the same point, hence the same rank. -/
private theorem isTerm_of_isVertex (hv : IsVertex (D.rk ⊤) D.polygon (D.rk w))
    (e : D.deg w = D.polygon (D.rk w)) :
    D.IsTerm w := by
  obtain ⟨t, ht⟩ := D.concave_polygon.exists_slope (D.rk_le_top w) hv
  have same_rk : D.rk (D.ge t) = D.rk w := by_contra fun ne => by
    linarith [ht _ (D.rk_le_top _) ne, D.deg_le_polygon (D.ge t), D.deg_sub_le_ge t w]
  refine ⟨t, D.eq_of_le_of_rk_eq (D.le_ge_of_deg_sub_eq ?_) same_rk.symm⟩
  linarith [same_rk ▸ D.deg_le_polygon (D.ge t), congrArg (fun k : ℕ => t * k) same_rk]

/-- (Characterization) of P01 Corollary 10.8, second assertion: every vertex is the point of a term. -/
theorem exists_isTerm_of_isVertex (hg : g ≤ D.rk ⊤) (hv : IsVertex (D.rk ⊤) D.polygon g) :
    ∃ w, D.IsTerm w ∧ D.rk w = g := by
  obtain ⟨w, e⟩ := D.isPlot.mem_of_isVertex hg hv
  obtain ⟨rfl, e₂⟩ := Prod.mk.inj e
  exact ⟨w, D.isTerm_of_isVertex hv e₂, rfl⟩

/-- (Characterization) of P01 Corollary 10.8, second assertion: the terms are the saturated submodules whose points are
vertices. -/
theorem isTerm_iff_isVertex :
    D.IsTerm w ↔ IsVertex (D.rk ⊤) D.polygon (D.rk w) ∧ D.deg w = D.polygon (D.rk w) :=
  ⟨fun h => ⟨let ⟨t, e⟩ := h; e ▸ D.isVertex_ge t, h.polygon_rk.symm⟩, fun h => D.isTerm_of_isVertex h.1 h.2⟩

/-- A set that contains all terms has the canonical polygon as its polygon. -/
theorem majorant_eq_polygon {S : Set α} (h : ∀ w, D.IsTerm w → w ∈ S) (hg : g ≤ D.rk ⊤) :
    majorant (D.point '' S) g = D.polygon g := by
  refine D.isPlot.majorant_eq_of_subset (D.isPlot_image (h _ D.isTerm_bot) (h _ D.isTerm_top))
    (Set.image_subset_range _ _) (fun j hj hv => ?_) hg
  obtain ⟨x, hx, rfl⟩ := D.exists_isTerm_of_isVertex hj hv
  exact ⟨x, h x hx, Prod.ext rfl hx.polygon_rk.symm⟩

theorem succSlope_anti (hi : 1 ≤ i) (h : i ≤ j) (hj : j ≤ D.rk ⊤) : D.succSlope j ≤ D.succSlope i := by
  have diff_le := D.concave_polygon.diff_le (a := i - 1) (b := j - 1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel hi, Nat.sub_add_cancel (hi.trans h)] at diff_le

theorem succSlope_one (h : 1 ≤ D.rk ⊤) : (D.succSlope 1 : EReal) = D.muMax := by
  obtain ⟨i, hi, h₁, h₂⟩ := D.exists_term_of_le le_rfl h
  rw [D.succSlope_eq_muTerm h₁ h₂, ← D.muMaxOn_term hi, D.eq_bot_of_rk (Nat.lt_one_iff.1 h₁), muMax]

theorem succSlope_last (h : 1 ≤ D.rk ⊤) : (D.succSlope (D.rk ⊤) : EReal) = D.muMin := by
  obtain ⟨i, hi, h₁, h₂⟩ := D.exists_term_of_le h le_rfl
  rw [D.succSlope_eq_muTerm h₁ h₂, ← D.muMinOn_term hi, D.eq_top_of_rk h₂, muMin]

theorem polygon_one (h : 1 ≤ D.rk ⊤) : (D.polygon 1 : EReal) = D.muMax := by
  rw [← D.succSlope_one h, succSlope, D.polygon_zero, sub_zero]

theorem polygon_eq_sum (g : ℕ) : D.polygon g = ∑ j ∈ Finset.Icc 1 g, D.succSlope j := by
  induction g with
  | zero => simp [D.polygon_zero]
  | succ g ih => rw [Finset.sum_Icc_succ_top (by omega), ← ih]; simp [succSlope]

theorem le_rk_ge_iff {t : ℝ} (hj : 1 ≤ j) (h : j ≤ D.rk ⊤) :
    j ≤ D.rk (D.ge t) ↔ t ≤ D.succSlope j := by
  obtain ⟨i, hi, h₁, h₂⟩ := D.exists_term_of_le hj h
  rw [D.succSlope_eq_muTerm h₁ h₂]
  refine ⟨fun h => not_lt.1 fun h' => ?_, fun h => h₂.trans (D.rk_mono (D.le_ge ?_))⟩
  · have rk_le := D.rk_mono (D.ge_le (t := t) (w := D.term i) (by rw [D.muMaxOn_term hi]; exact_mod_cast h'))
    omega
  · rw [D.muMinOn_term hi]; exact_mod_cast h

/-- `μ_j(M^∨) = -μ_(r+1-j)(M)`: by P01 Corollary 10.8 (c) the terms of the dual are the `M_i^⊥`, the successive
quotients the `Q_i^∨`. -/
theorem succSlope_dual (hj : 1 ≤ j) (h : j ≤ D.rk ⊤) :
    D.dual.succSlope j = -D.succSlope (D.rk ⊤ + 1 - j) := by
  obtain ⟨i, hi, h₁, h₂⟩ := D.exists_term_of_le (j := D.rk ⊤ + 1 - j) (by omega) (by omega)
  have lower := D.term_dual (i := D.len - (i + 1)) (Nat.sub_le _ _)
  have upper := D.term_dual (i := D.len - (i + 1) + 1) (by omega)
  rw [Nat.sub_sub_self hi] at lower
  rw [show D.len - (D.len - (i + 1) + 1) = i by omega] at upper
  have rk_le := D.rk_le_top (D.term (i + 1))
  rw [D.succSlope_eq_muTerm h₁ h₂, D.dual.succSlope_eq_muTerm (i := D.len - (i + 1))
      (by rw [lower]; change D.rk ⊤ - D.rk (D.term (i + 1)) < j; omega)
      (by rw [upper]; change j ≤ D.rk ⊤ - D.rk (D.term i); omega),
    muTerm, muTerm, Nat.add_sub_cancel, Nat.add_sub_cancel, lower, upper, slope_dual]

theorem Emb.polygon_eq {D : Degree α} {D' : Degree α'} (e : Iso D' D) : D'.polygon = D.polygon := by
  rw [polygon, polygon, e.point_eq, Set.range_comp, e.range_eq, Set.Icc_bot_top, Set.image_univ]

theorem Emb.succSlope_eq {D : Degree α} {D' : Degree α'} (e : Iso D' D) : D'.succSlope = D.succSlope := by
  ext j; rw [succSlope, succSlope, e.polygon_eq]

/-- P01 Lemma 10.11 -/
theorem isTerm_of_concave (h₀ : 0 < D.rk w) (h₁ : D.rk w < D.rk ⊤) {u : ℕ → ℝ} (hu : ConcaveUpTo (D.rk ⊤) u)
    (hd : ∀ g ≤ D.rk ⊤, D.dmax g ≤ u g) (hw : u (D.rk w - 1) + u (D.rk w + 1) < 2 * D.deg w) :
    D.IsTerm w ∧ w ≠ ⊥ ∧ w ≠ ⊤ := by
  refine ⟨?_, fun e => by simp [e, D.rk_bot] at h₀, fun e => by simp [e] at h₁⟩
  have deg_le : ∀ x, D.deg x ≤ u (D.rk x) := fun x => (D.deg_le_dmax x).trans (hd _ (D.rk_le_top x))
  have polygon_le : ∀ g ≤ D.rk ⊤, D.polygon g ≤ u g := fun g hg => D.polygon_le hu deg_le hg
  have neighbors_lt : D.polygon (D.rk w - 1) + D.polygon (D.rk w + 1) < 2 * D.deg w :=
    (add_le_add (polygon_le _ (by omega)) (polygon_le _ h₁)).trans_lt hw
  have le_polygon : 2 * D.deg w ≤ 2 * D.polygon (D.rk w) := by linarith [D.deg_le_polygon w]
  obtain ⟨x, hx, e⟩ := D.exists_isTerm_of_isVertex h₁.le (.inr (.inr (neighbors_lt.trans_le le_polygon)))
  by_contra hn
  have rk_inf_lt : D.rk (w ⊓ x) < D.rk w := D.rk_strictMono (inf_le_left.lt_of_ne fun e' =>
    hn (D.eq_of_le_of_rk_eq (inf_eq_left.1 e') e.symm ▸ hx))
  have modular := D.rk_modular w x
  refine neighbors_lt.not_ge ?_
  calc 2 * D.deg w ≤ D.deg w + D.deg x := by linarith [D.deg_le_polygon w, e ▸ hx.polygon_rk]
    _ ≤ D.polygon (D.rk (w ⊓ x)) + D.polygon (D.rk (w ⊔ x)) :=
      (D.supermodular w x).trans (add_le_add (D.deg_le_polygon _) (D.deg_le_polygon _))
    _ ≤ D.polygon (D.rk w - 1) + D.polygon (D.rk w + 1) :=
      D.concave_polygon.outer_le_inner (by omega) (by omega) (by omega) (D.rk_le_top _)

end QL.Degree

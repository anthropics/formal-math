/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Claims.Lattices.Examples
public import QLStatement.Base.Lattice.Hull
import QL.P01.Decode.Lattice.VJ
import QL.P01.Lemmas.Rational

/-! # Points of sublattices and points near a target: Definitions 9.3 and 11.1, Figure 10.1, Section 11.4 -/

public section

namespace QL.Text

open Real Euclid Matrix
open scoped InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X W W' Λ : Submodule ℤ F}

/-! ## Definitions 9.3 and 11.1 -/

/-- PAPER. Definition 9.3, fourth item: `nd_max X` is the maximum of `nd (X / W)` over the primitive sublattices
`W ≠ X`. -/
theorem isGreatest_ndMax (h : IsDiscreteLattice X) (h0 : X ≠ ⊥) :
    IsGreatest {l | ∃ W, IsSaturated W X ∧ W ≠ X ∧ l = normalizedDet (quotientLattice W X)} (determinantSmoothing X) :=
  have ⟨W, _, attained⟩ := (isModLat_neg h rfl).exists_ndMax_eq h0
  ⟨⟨W, attained⟩, fun _ ⟨_, sat, ne, e⟩ =>
    e.le.trans (((sat.isLat_along h).nd_le_ndMax (mt sat.along_eq_bot_iff.1 ne)).trans (sat.ndMax_along_le h))⟩

/-- PAPER. Definition 11.1: `nd_min(0) = ∞` and `nd_max(0) = 0`. -/
theorem extremes_bot :
    extendedMinNormalizedDet (⊥ : Submodule ℤ F) = ⊤ ∧ determinantSmoothing (⊥ : Submodule ℤ F) = 0 :=
  ⟨ndMin_bot, ndMax_bot⟩

/-! ## Figure 10.1 -/

/-- The change of the base of the logarithm. -/
private noncomputable def baseTwo : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
  (LinearEquiv.refl ℝ ℝ).prodCongr (.smulOfNeZero ℝ ℝ (log 2)⁻¹ (by positivity))

omit [FiniteDimensional ℝ F] in
private theorem plotted_eq (W : Submodule ℤ F) : plotted W = baseTwo (plotPoint W) :=
  Prod.ext rfl (by simp [plotted, plotPoint, baseTwo, logb, div_eq_inv_mul])

private theorem upperVertices_baseTwo (P : Set (ℝ × ℝ)) :
    upperVertices (baseTwo '' P) = baseTwo '' upperVertices P := by
  have hull : convexHull ℝ (baseTwo '' P) = baseTwo '' convexHull ℝ P := (baseTwo.toLinearMap.image_convexHull P).symm
  have pos : 0 < (log 2)⁻¹ := by positivity
  rw [upperVertices, upperVertices, image_extremePoints, underHull, hull]
  refine congrArg _ (Set.ext fun p => ⟨?_, ?_⟩)
  · obtain ⟨p, rfl⟩ := baseTwo.surjective p
    rintro ⟨_, ⟨⟨x, y⟩, mem, ⟨⟩⟩, le⟩
    exact ⟨p, ⟨y, mem, le_of_mul_le_mul_left le pos⟩, rfl⟩
  · rintro ⟨p, ⟨y, mem, le⟩, rfl⟩
    exact ⟨_, ⟨_, mem, rfl⟩, mul_le_mul_of_nonneg_left le pos.le⟩

section Figure

variable {e : Fin 4 → F}

section
variable (he : Pairwise fun i j => ⟪e i, e j⟫_ℝ = 0) (hn : ∀ i, ‖e i‖ = ![1 / 4, 1, 1, 2] i)
include he hn

private theorem plotted_spanOn (s : Finset (Fin 4)) :
    plotted (spanOn e s) = (((s.card : ℤ) : ℝ), ((∑ i ∈ s, ![2, 0, 0, -1] i : ℤ) : ℝ)) := by
  have pos (i) : 0 < ‖e i‖ := by
    rw [hn]
    fin_cases i <;> simp
  have height (i) : -logb 2 ‖e i‖ = (![2, 0, 0, -1] i : ℤ) := by
    have four : logb 2 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, logb_pow, logb_self_eq_one one_lt_two]
      norm_num
    rw [hn]
    fin_cases i <;> simp [four]
  obtain ⟨rank, det⟩ := rk_covol_spanOn he (fun i => norm_pos_iff.1 (pos i)) s
  rw [plotted, rank, det, logb_prod _ _ fun i _ => (pos i).ne', ← Finset.sum_neg_distrib]
  simp [height]

private theorem plotted_orthChain (i : Fin 4) : plotted (orthChain e i) = ![(0, 0), (1, 2), (3, 2), (4, 1)] i := by
  have chain_eq : orthChain e i = spanOn e (![∅, {0}, {0, 1, 2}, .univ] i : Finset (Fin 4)) := by
    fin_cases i <;> simp [orthChain, spanOn, Set.image_insert_eq, Submodule.span_insert, sup_assoc]
  rw [chain_eq, plotted_spanOn he hn]
  fin_cases i <;> simp [Fin.sum_univ_four]

private theorem isLat_orth : IsDiscreteLattice (Submodule.span ℤ (Set.range e)) :=
  isLat_span (linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => norm_ne_zero_iff.1 (by
    rw [hn]
    fin_cases i <;> simp)) he)

end

/-- PAPER. Figure 10.1, left: the points of the sublattices spanned by subsets of the basis. -/
theorem plotted_subsets (he : Pairwise fun i j => ⟪e i, e j⟫_ℝ = 0) (hn : ∀ i, ‖e i‖ = ![1 / 4, 1, 1, 2] i) :
    {p | ∃ s : Finset (Fin 4), plotted (.span ℤ (e '' s)) = p} =
    {(0, 0), (1, 2), (3, 2), (4, 1), (1, 0), (1, -1), (2, 2), (2, 1), (2, 0), (2, -1), (3, 1), (3, -1)} := by
  have listed : Finset.univ.image (fun s : Finset (Fin 4) => ((s.card : ℤ), (∑ i ∈ s, ![2, 0, 0, -1] i : ℤ))) =
      {(0, 0), (1, 2), (3, 2), (4, 1), (1, 0), (1, -1), (2, 2), (2, 1), (2, 0), (2, -1), (3, 1), (3, -1)} := by decide
  have := congrArg (fun t : Finset (ℤ × ℤ) => (fun p : ℤ × ℤ => ((p.1 : ℝ), (p.2 : ℝ))) '' t) listed
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp] at this
  simp only [plotted_spanOn he hn]
  refine this.trans ?_
  simp [Set.image_insert_eq]

/-- PAPER. Figure 10.1, left: the vertices of the upper boundary are the points of the terms. -/
theorem plotted_vertices (he : Pairwise fun i j => ⟪e i, e j⟫_ℝ = 0) (hn : ∀ i, ‖e i‖ = ![1 / 4, 1, 1, 2] i) :
    upperVertices (plotted '' {W | W ≤ Submodule.span ℤ (Set.range e)}) = {(0, 0), (1, 2), (3, 2), (4, 1)} ∧
      ∀ i : Fin 4, plotted (orthChain e i) = ![(0, 0), (1, 2), (3, 2), (4, 1)] i := by
  have lat := isLat_orth he hn
  obtain ⟨len, terms⟩ := (isCanonical_iff lat).1 (orthogonal_basis he hn).1
  have vertices_eq : upperVertices (plot (Submodule.span ℤ (Set.range e))) =
      .range fun i : Fin 4 => plotPoint (orthChain e i) := by
    rw [lat.upperVertices_plot, (degree lat).upperVertices_range]
    refine Set.ext fun p => ⟨fun ⟨W, term, point⟩ => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := (degree lat).isTerm_iff.1 term
      exact ⟨⟨i, by omega⟩, (congrArg plotPoint (terms i (by omega))).trans point⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, (degree lat).isTerm_term i, congrArg plotPoint (terms i (by omega)).symm⟩
  refine ⟨?_, plotted_orthChain he hn⟩
  rw [funext plotted_eq, ← Set.image_image, ← plot, upperVertices_baseTwo, vertices_eq, ← Set.range_comp]
  simp only [Function.comp_def, ← plotted_eq, plotted_orthChain he hn]
  simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, Set.union_empty]

/-- PAPER. Figure 10.1, left: the lines of slope `1` through `(1, 2)` and of slope `0` through `(1, 2)` and `(3, 2)` are
supporting lines: the points of all sublattices lie on or below them. -/
theorem plotted_le (he : Pairwise fun i j => ⟪e i, e j⟫_ℝ = 0) (hn : ∀ i, ‖e i‖ = ![1 / 4, 1, 1, 2] i)
    (hW : W ≤ Submodule.span ℤ (Set.range e)) : (plotted W).2 ≤ (plotted W).1 + 1 ∧ (plotted W).2 ≤ 2 := by
  have lat := isLat_orth he hn
  obtain ⟨len, terms⟩ := (isCanonical_iff lat).1 (orthogonal_basis he hn).1
  have step (i : Fin 3) : stepNd lat (i + 1) = ![1 / 4, 1, 2] i := by
    rw [← ((orthogonal_basis he hn).2.2 i).2.2, terms i (by omega), terms (i + 1) (by omega)]
    rfl
  have support (i : Fin 2) {l : ℝ} (hl : 0 < l) (le : ![1 / 4, 1] i ≤ l) (lt : l < ![1, 2] i) :
      (plotted W).2 + (plotted W).1 * logb 2 l ≤
        (plotted (orthChain e (i + 1))).2 + (plotted (orthChain e (i + 1))).1 * logb 2 l := by
    have below_eq : below lat l = orthChain e (i + 1) := by
      rw [terms (i + 1) (by omega)]
      refine (below_eq_term_iff lat hl (by omega)).2 ⟨.inr ?_, .inr ?_⟩
      · exact (step i.castSucc).trans_le (by fin_cases i <;> exact le)
      · exact lt.trans_eq ((by fin_cases i <;> rfl : _ = _).trans (step i.succ).symm)
    have extremal := pow_div_covol_le lat hl hW
    have pos := (lat.mono hW).covol_pos
    have pos' := (isLat_below lat l).covol_pos
    rw [← logb_le_logb one_lt_two (by positivity) (by positivity), logb_div (by positivity) pos.ne',
      logb_div (by positivity) pos'.ne', logb_pow, logb_pow, below_eq] at extremal
    simp only [plotted]
    linarith
  have one := support 0 (l := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
  have zero := support 1 (l := 1) one_pos (by norm_num) (by norm_num)
  rw [show orthChain e ((0 : Fin 2) + 1) = orthChain e (1 : Fin 4) from rfl, plotted_orthChain he hn] at one
  rw [show orthChain e ((1 : Fin 2) + 1) = orthChain e (2 : Fin 4) from rfl, plotted_orthChain he hn] at zero
  simp at one zero
  exact ⟨by linarith, zero⟩

end Figure

/-! ## The beginning of Section 11.4 -/

/-- PAPER. Section 11.4, first paragraph: for given `ϱ`, the number `λ^(J+1) / w`, where `λ = (ϱ² + w²)^(1/2)`, attains
its minimum `(v_J ϱ)^J` at `w = ϱ / √J`. -/
theorem isLeast_pow_div {J : ℕ} {ϱ : ℝ} (hJ : 1 ≤ J) (hϱ : 0 < ϱ) :
    IsLeast ((fun w => √(ϱ ^ 2 + w ^ 2) ^ (J + 1) / w) '' Set.Ioi 0) ((decodingRatio J * ϱ) ^ J) ∧
      √(ϱ ^ 2 + (ϱ / √J) ^ 2) ^ (J + 1) / (ϱ / √J) = (decodingRatio J * ϱ) ^ J := by
  have J_pos : (0 : ℝ) < J := mod_cast hJ
  have scale {w : ℝ} (hw : 0 < w) :
      √(ϱ ^ 2 + w ^ 2) ^ (J + 1) / w = (1 + (w / ϱ) ^ 2) ^ (((J : ℝ) + 1) / 2) / (w / ϱ) * ϱ ^ J := by
    rw [show ϱ ^ 2 + w ^ 2 = ϱ ^ 2 * (1 + (w / ϱ) ^ 2) by field_simp, sqrt_mul (sq_nonneg _), sqrt_sq hϱ.le, mul_pow,
      sqrt_eq_rpow, ← rpow_natCast (_ ^ (1 / 2 : ℝ)), ← rpow_mul (by positivity),
      show 1 / 2 * ((J + 1 : ℕ) : ℝ) = (J + 1) / 2 by push_cast; ring]
    field
  have attained : √(ϱ ^ 2 + (ϱ / √J) ^ 2) ^ (J + 1) / (ϱ / √J) = (decodingRatio J * ϱ) ^ J := by
    rw [scale (by positivity), mul_pow, vJ_pow_eq hJ (by positivity)]
    field_simp
    rw [sq_sqrt J_pos.le]
  refine ⟨⟨⟨ϱ / √J, (by positivity : 0 < ϱ / √J), attained⟩, ?_⟩, attained⟩
  rintro _ ⟨w, hw, rfl⟩
  simp only [scale hw, mul_pow]
  gcongr
  exact (isLeast_vJ_pow hJ).2 ⟨w / ϱ, div_pos hw hϱ, rfl⟩

section Embedding

variable {n k h J : ℕ} [NeZero n] {ζ : F ≃ₗᵢ[ℝ] F} {t : F} {ϱ w l : ℝ}

/-- PAPER. Section 11.4, first paragraph: for an embedding factor `w` and `λ = (ϱ² + w²)^(1/2)` the points within
distance `ϱ` correspond to vectors of `Z = X^{≤ λ}`, and they lie in a coset of `D = Z ∩ Λ`. -/
theorem near_subset_coset {n : ℕ} [NeZero n] (hΛ : IsModLat n k Λ ζ) (ht : t ∈ linearSpan Λ) (hw : 0 < w)
    {Z : Submodule ℤ (EmbSpace F n)} (hZ : IsBelow (kannan n Λ ζ t w) √(ϱ ^ 2 + w ^ 2) Z) :
    (∀ x ∈ Λ, ‖t - x‖ ≤ ϱ → embVec w (t - x) (ringOne n) ∈ Z) ∧
      ∀ x ∈ Λ, ‖t - x‖ ≤ ϱ → ∀ y ∈ Λ, ‖t - y‖ ≤ ϱ → x - y ∈ Λ ⊓ Z.comap ((embInl n).restrictScalars ℤ) := by
  have eq_below := (eq_below_iff (hΛ.isLat_kannan ht hw) (by positivity)).2 hZ
  have mem (x) (hx : x ∈ near Λ t ϱ) : embVec w (t - x) (ringOne n) ∈ Z := by
    refine eq_below ▸ mem_below _ (by positivity) ((stage_zero hΛ ht hw ϱ).mem x hx) ?_
    rw [norm_embVec_one]
    gcongr
    exact hx.2
  refine ⟨fun x hx hx' => mem x ⟨hx, hx'⟩, fun x hx hx' y hy hy' => ⟨sub_mem hx hy, ?_⟩⟩
  have := sub_mem (mem y ⟨hy, hy'⟩) (mem x ⟨hx, hx'⟩)
  rwa [embVec_sub, sub_self, ← embInl_apply, sub_sub_sub_cancel_left] at this

/-- (11.3) for `Z = (X^(h))^{≤ λ}` and `D = Z ∩ Λ ≠ 0`; if `Z ⊆ Λ`, then `nd D ≤ λ` and `w ≤ λ`. -/
private theorem capture_below (hΛ : IsModLat n k Λ ζ) (ht : t ∈ linearSpan Λ) (hw : 0 < w) (w_le : w ≤ l)
    (hh : 2 ^ h ∣ n)
    (lX : IsDiscreteLattice (tower n Λ ζ t w h)) {j : ℕ} (ne : meet Λ (below lX l) ≠ ⊥)
    (hj : ¬below lX l ≤ linearImage (embInl n) Λ → latticeRank (meet Λ (below lX l)) = j * (n / 2 ^ h)) :
    normalizedDet (meet Λ (below lX l)) ^ j * w ≤ l ^ (j + 1) := by
  have hl := hw.trans_le w_le
  have ⟨hZ, saturated⟩ := (hΛ.isModLat_tower ht hw hh).isSubmod_below l
  have hc := covol_below_le lX hl
  have lD : IsDiscreteLattice (meet Λ (below lX l)) := hΛ.isLat.mono meet_le
  by_cases inside : below lX l ≤ linearImage (embInl n) Λ
  · obtain ⟨rank, det⟩ := hΛ.isLat.rk_covol_meet (Z := below lX l)
    rw [inf_of_le_left inside] at rank det
    have nd_le : normalizedDet (meet Λ (below lX l)) ≤ l := (lD.nd_le_iff ne hl.le).2 (by rwa [rank, det])
    rw [pow_succ]
    gcongr
  · exact hΛ.capture_tower ht hw hh hl hZ saturated inside hc (hj inside)

/-- PAPER. Section 11.4, first paragraph: if `D` has rank `J`, then `nd(D)^J ≤ λ^(J+1) / w` by (11.3). -/
theorem nd_meet_pow_le {n : ℕ} [NeZero n] (hΛ : IsModLat n k Λ ζ) (ht : t ∈ linearSpan Λ) (hw : 0 < w) (hJ : 1 ≤ J)
    {Z : Submodule ℤ (EmbSpace F n)} (hZ : IsBelow (kannan n Λ ζ t w) √(ϱ ^ 2 + w ^ 2) Z) :
    let D := Λ ⊓ Z.comap ((embInl n).restrictScalars ℤ)
    latticeRank D = J * n → normalizedDet D ^ J ≤ √(ϱ ^ 2 + w ^ 2) ^ (J + 1) / w := by
  rw [← tower_zero (hΛ.pow_apply_sp ht) hw.ne'] at hZ
  have lX := (hΛ.isModLat_tower ht hw (h := 0) (one_dvd n)).isLat
  rw [(eq_below_iff lX (by positivity)).2 hZ]
  refine fun rank => (le_div_iff₀ hw).2 (capture_below hΛ ht hw (le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg ϱ)))
    (one_dvd n) lX (fun zero => ?_) fun _ => rank.trans (by simp))
  exact (Nat.mul_pos hJ hΛ.pos).ne' (rank.symm.trans ((congrArg latticeRank zero).trans latticeRank_bot))

section
variable (hΛ : IsModLat n k Λ ζ) (ht : t ∈ linearSpan Λ) (hr : Radii J ϱ w l)
  (hmin : .ofReal (decodingRatio J * ϱ) < extendedMinNormalizedDet Λ)
include hΛ ht hr hmin

omit [NeZero n] ht in
/-- A sublattice `D` of `Λ` with `nd(D)^j ≤ λ^(j+1) / w` for some `j ≥ J` is zero, by Lemma 11.12 (c). -/
private theorem eq_bot_of_capture {D : Submodule ℤ F} (hD : D ≤ Λ) {j : ℕ} (hj : J ≤ j)
    (capture : normalizedDet D ^ j * w ≤ l ^ (j + 1)) : D = ⊥ := by
  by_contra h0
  have lt : decodingRatio J * ϱ < normalizedDet D :=
    (ENNReal.ofReal_lt_ofReal_iff (hΛ.isLat.mono hD).nd_pos).1 (hmin.trans_le (ndMin_le hD h0))
  refine (le_of_mul_le_mul_right (capture.trans (hr.pow_le hj)) hr.w_pos).not_gt ?_
  exact pow_lt_pow_left₀ lt (mul_pos (vJ_pos hr.one_le) hr.pos).le (by have := hr.one_le; omega)

/-- The argument of Section 11.4 for `X^(h)`: if `v_J ϱ < nd_min Λ`, then `D` has rank less than `J` over `R_h`. -/
private theorem rk_meet_below_le (hh : 2 ^ h ∣ n) (lX : IsDiscreteLattice (tower n Λ ζ t w h)) :
    latticeRank (meet Λ (below lX l)) ≤ (J - 1) * (n / 2 ^ h) := by
  have hw := hr.w_pos
  have w_le : w ≤ l := by
    refine le_of_sq_le_sq ?_ hr.l_pos.le
    rw [hr.w_sq, hr.l_sq, mul_add, mul_one, mul_one_div]
    exact le_add_of_nonneg_left (sq_nonneg ϱ)
  have lD : IsDiscreteLattice (meet Λ (below lX l)) := hΛ.isLat.mono meet_le
  by_contra! large
  have ne : meet Λ (below lX l) ≠ ⊥ := lD.rk_eq_zero_iff.not.1 (by omega)
  by_cases inside : below lX l ≤ linearImage (embInl n) Λ
  · exact ne (eq_bot_of_capture hΛ hr hmin meet_le le_rfl (capture_below hΛ ht hw w_le hh lX ne (absurd inside)))
  · obtain ⟨⟨j, hj⟩, -⟩ := hΛ.covol_meet_mul_le ht hw hh ((hΛ.isModLat_tower ht hw hh).isSubmod_below l).1 inside
    replace hj := hj.trans (mul_comm ..)
    have hJ : J - 1 < j := lt_of_mul_lt_mul_right (hj ▸ large) (Nat.zero_le _)
    exact ne (eq_bot_of_capture hΛ hr hmin meet_le (by omega) (capture_below hΛ ht hw w_le hh lX ne fun _ => hj))

end

/-- PAPER. Section 11.4, first and second paragraph: for `w = ϱ / √J` and `v_J ϱ < nd_min Λ` the rank of
`D = X^{≤ λ} ∩ Λ` is less than `J`; its rank over `ℤ` is at most `(J - 1) n`. -/
theorem rk_meet_kannan_le {n : ℕ} [NeZero n] (hΛ : IsModLat n k Λ ζ) (ht : t ∈ linearSpan Λ) (hJ : 1 ≤ J) (hϱ : 0 < ϱ)
    (hmin : .ofReal (decodingRatio J * ϱ) < extendedMinNormalizedDet Λ) {Z : Submodule ℤ (EmbSpace F n)}
    (hZ : IsBelow (kannan n Λ ζ t (ϱ / √J)) (ϱ * √(1 + 1 / J)) Z) :
    let D := Λ ⊓ Z.comap ((embInl n).restrictScalars ℤ)
    latticeRank D / n < J ∧ latticeRank D ≤ (J - 1) * n := by
  have hr : Radii J ϱ _ _ := ⟨hJ, hϱ, rfl, rfl⟩
  rw [← tower_zero (hΛ.pow_apply_sp ht) hr.w_pos.ne'] at hZ
  have lX := (hΛ.isModLat_tower ht hr.w_pos (h := 0) (one_dvd n)).isLat
  have le : latticeRank (meet Λ Z) ≤ (J - 1) * n := by
    rw [(eq_below_iff lX hr.l_pos).2 hZ]
    exact (rk_meet_below_le hΛ ht hr hmin (one_dvd n) lX).trans_eq (by simp)
  exact ⟨(Nat.div_le_of_le_mul (le.trans_eq (mul_comm ..))).trans_lt (by omega), le⟩

/-- PAPER. Section 11.4, second paragraph: for the embedding lattice over `ℤ` the bound is `J - 1`. -/
theorem rk_meet_last_le (hΛ : IsModLat (2 ^ h) k Λ ζ) (ht : t ∈ linearSpan Λ) (hJ : 1 ≤ J) (hϱ : 0 < ϱ)
    (hmin : .ofReal (decodingRatio J * ϱ) < extendedMinNormalizedDet Λ) {Z : Submodule ℤ (EmbSpace F (2 ^ h))}
    (hZ : IsBelow (tower (2 ^ h) Λ ζ t (ϱ / √J) h) (ϱ * √(1 + 1 / J)) Z) :
    latticeRank (Λ ⊓ Z.comap ((embInl (2 ^ h)).restrictScalars ℤ)) ≤ J - 1 := by
  have hr : Radii J ϱ _ _ := ⟨hJ, hϱ, rfl, rfl⟩
  have lX := (hΛ.isModLat_tower ht hr.w_pos dvd_rfl).isLat
  rw [(eq_below_iff lX hr.l_pos).2 hZ]
  exact (rk_meet_below_le hΛ ht hr hmin dvd_rfl lX).trans_eq (by rw [Nat.div_self hΛ.pos, mul_one])

end Embedding

end QL.Text

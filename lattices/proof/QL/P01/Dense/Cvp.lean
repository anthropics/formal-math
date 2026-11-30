/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Dense.Sivp
import QL.Text.Alg.Hosted.Shown
import QL.Poly.Tactic.Reuse.Keep
import QL.Poly.Tactic.Enc.Derive
import QL.Algo.Lattice.Given.Sizes
import QL.P01.Decode.Radius
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.P01.Decode.Lattice.VJ
import QL.P01.Data.Input.Euclid

/-! # Approximate CVP (Theorem B (c)), over the algorithms of Corollary 9.9 and Theorem B (d) -/

public section

namespace QL

open Alg Euclid Matrix Module
open scoped ENNReal

section
variable {r : ℕ} (n : ℕ) (q : Given r) (t : Fin r → ℚ)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The assertions of Theorem B (c) on the point `y` and the number `𝖫`. -/
structure IsCvp {Λ : Submodule ℤ F} (h : IsDiscreteLattice Λ) (t y : F) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  le_dist : L ≤ Metric.infDist t Λ
  dist_le : Metric.infDist t Λ ≤ ‖t - y‖
  ratio : ‖t - y‖ ≤ √(1 + 4 * Phi (latticeRank Λ) ^ 2) * L
  cover : ‖t - y‖ ≤ √(1 / 4 + Phi (latticeRank Λ) ^ 2) * successiveNormalizedDet Λ (latticeRank Λ)
  closest : Metric.infDist t Λ ≤ 0.49 * successiveNormalizedDet Λ 1 → ∀ x ∈ Λ, x ≠ y → ‖t - y‖ < ‖t - x‖

/-- What Steps 1 and 2 establish: `ϱ j` are the radii and `i` is the index `i_*`. -/
structure CvpSteps {Λ : Submodule ℤ F} (h : IsDiscreteLattice Λ) (t y : F) (L : ℝ) (ϱ : ℕ → ℝ) (i : ℕ) : Prop where
  radius : ∀ j < (degree h).len,
    stepNd h (j + 1) / √(kappa (latticeRank Λ)) / 2 ≤ ϱ j ∧ ϱ j < stepNd h (j + 1) / 2
  le : i ≤ (degree h).len
  mem : y ∈ Λ
  far : ∀ j < i, ∀ x ∈ Λ, ϱ j < ‖(linearSpan (term h j))ᗮ.starProjection (t - x)‖
  near : i < (degree h).len → ‖(linearSpan (term h i))ᗮ.starProjection (t - y)‖ ≤ ϱ i ∧ ∀ x ∈ Λ,
    (linearSpan (term h i))ᗮ.starProjection x ≠ (linearSpan (term h i))ᗮ.starProjection y →
      ϱ i < ‖(linearSpan (term h i))ᗮ.starProjection (t - x)‖
  eq : L = max (if i = 0 then 0 else ϱ (i - 1)) ‖(linearSpan (term h i))ᗮ.starProjection (t - y)‖

namespace CvpSteps

variable {Λ : Submodule ℤ F} {h : IsDiscreteLattice Λ} {t y : F} {L : ℝ} {ϱ : ℕ → ℝ} {i : ℕ} (H : CvpSteps h t y L ϱ i)
include H

/-- Only the image of `y` in `M / M_(i_*)` matters. -/
private theorem congr {y' : F} (hy : y' ∈ Λ)
    (e : (linearSpan (term h i))ᗮ.starProjection y' = (linearSpan (term h i))ᗮ.starProjection y) :
    CvpSteps h t y' L ϱ i :=
  ⟨H.radius, H.le, hy, H.far, by simpa only [map_sub, e] using H.near, by simpa only [map_sub, e] using H.eq⟩

omit H [FiniteDimensional ℝ F] in
/-- Step 1: distances do not increase under the projection to `M / M_i`. -/
private theorem norm_image_le (V : Submodule ℝ F) [V.HasOrthogonalProjection] (x : F) :
    ‖V.starProjection (t - x)‖ ≤ dist t x := dist_eq_norm t x ▸ V.norm_starProjection_apply_le _

/-- Step 2, first item: the list for `j < i_*` is empty, so that `dist(t, M)` is at least `ϱ_j`. -/
theorem radius_le {j : ℕ} (hj : j < i) : ϱ j ≤ Metric.infDist t Λ :=
  (Metric.le_infDist ⟨0, Λ.zero_mem⟩).2 fun x hx => (H.far j hj x hx).le.trans (norm_image_le _ x)

/-- Step 1: the element `p` of the list for `i_* < s` is the point of `M / M_(i_*)` closest to `t_(i_*)`. -/
theorem norm_image_min (hi : i < (degree h).len) {x : F} (hx : x ∈ Λ) :
    ‖(linearSpan (term h i))ᗮ.starProjection (t - y)‖ ≤ ‖(linearSpan (term h i))ᗮ.starProjection (t - x)‖ := by
  obtain ⟨within, beyond⟩ := H.near hi
  by_cases same : (linearSpan (term h i))ᗮ.starProjection x = (linearSpan (term h i))ᗮ.starProjection y
  · simp only [map_sub, same, le_refl]
  · exact within.trans (beyond x hx same).le

/-- Step 4: `‖t_(i_*) - p‖ ≤ ϱ_(i_*) < ½ nd_r(M)` if `i_* < s`. -/
theorem norm_image_lt (hi : i < (degree h).len) :
    ‖(linearSpan (term h i))ᗮ.starProjection (t - y)‖ ≤ ϱ i ∧ ϱ i < successiveNormalizedDet Λ (latticeRank Λ) / 2 :=
  ⟨(H.near hi).1, by linarith [(H.radius i hi).2, stepNd_le_ndj_last h i.succ_pos hi]⟩

/-- Step 4: `α_(i_*)/κ_r ≤ α_(i_*) κ_r^(-1/2) ≤ 2 ϱ_(i_* - 1)`, for `i_* = j + 1`. -/
theorem stepNd_div_le {j : ℕ} (hj : j < i) :
    stepNd h (j + 1) / kappa (latticeRank Λ) ≤ stepNd h (j + 1) / √(kappa (latticeRank Λ)) ∧
      stepNd h (j + 1) / √(kappa (latticeRank Λ)) ≤ 2 * ϱ j := by
  have one_le := one_le_kappa (latticeRank Λ)
  have root_le : √(kappa (latticeRank Λ) : ℝ) ≤ kappa (latticeRank Λ) :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact ⟨by gcongr, by linarith [(H.radius j (hj.trans_le H.le)).1]⟩

variable (ht : t ∈ linearSpan Λ)
include ht

/-- Step 4: `‖t_(i_*) - p‖ = 0` if `i_* = s`. -/
theorem image_eq_zero (hi : i = (degree h).len) : (linearSpan (term h i))ᗮ.starProjection (t - y) = 0 :=
  Submodule.starProjection_orthogonal_apply_eq_zero (by simpa [term, hi] using sub_mem ht (Submodule.subset_span H.mem))

/-- Step 2, second item: `‖t_(i_*) - p‖ ≤ dist(t, M)`. -/
theorem norm_image_le_infDist : ‖(linearSpan (term h i))ᗮ.starProjection (t - y)‖ ≤ Metric.infDist t Λ := by
  obtain last | hi := H.le.eq_or_lt
  · rw [H.image_eq_zero ht last, norm_zero]
    exact Metric.infDist_nonneg
  · exact (Metric.le_infDist ⟨0, Λ.zero_mem⟩).2 fun x hx => (H.norm_image_min hi hx).trans (norm_image_le _ x)

/-- Step 2: `𝖫 ≤ dist(t, M)`. -/
theorem le_infDist : 0 ≤ L ∧ L ≤ Metric.infDist t Λ := by
  refine H.eq ▸ ⟨le_max_of_le_right (norm_nonneg _), max_le ?_ (H.norm_image_le_infDist ht)⟩
  split
  exacts [Metric.infDist_nonneg, H.radius_le (by omega)]

variable (h0 : Λ ≠ ⊥)
include h0

/-- Step 2 for `i_* = 0`: `𝖫 = ‖t - p‖ = dist(t, M)`, and `‖t - p‖ ≤ ϱ₀ < ½ nd_r(M)`. -/
theorem of_zero (hi : i = 0) : L = ‖t - y‖ ∧ ‖t - y‖ = Metric.infDist t Λ ∧ ‖t - y‖ ≤ ϱ 0 ∧
    ϱ 0 < successiveNormalizedDet Λ (latticeRank Λ) / 2 := by
  subst hi
  have image : (linearSpan (term h 0))ᗮ.starProjection (t - y) = t - y := by
    simp [term, linearSpan, Submodule.starProjection_top]
  refine ⟨by simp [H.eq, image], (image ▸ H.norm_image_le_infDist ht).antisymm ?_,
    image ▸ H.norm_image_lt (h.len_pos h0)⟩
  exact dist_eq_norm t y ▸ Metric.infDist_le_dist_of_mem H.mem

omit ht in
/-- Step 5: if `dist(t, M) ≤ 0.49 nd₁(M)`, which is less than `½ κ_r^(-1/2) α₁ ≤ ϱ₀`, then `i_* = 0`, and `y` is the
point of `M` closest to `t`. -/
theorem closest (near : Metric.infDist t Λ ≤ 0.49 * successiveNormalizedDet Λ 1) : i = 0 ∧ ∀ x ∈ Λ, x ≠ y →
    ‖t - y‖ < ‖t - x‖ := by
  have len_pos := h.len_pos h0
  have first : successiveNormalizedDet Λ 1 = stepNd h (0 + 1) :=
    (ENNReal.ofReal_eq_ofReal_iff (ndj_pos ..).le (stepNd_pos ..).le).1 (by
    rw [h.ndj_one h0, ← ndMin_along_term h len_pos]; simp [term])
  have root_lt : √(kappa (latticeRank Λ) : ℝ) < 1.02 := (Real.sqrt_lt' (by norm_num)).2
    ((kappa_le (Nat.pos_of_ne_zero (h.rk_eq_zero_iff.not.2 h0))).trans_lt (by norm_num))
  have room : 0.49 * successiveNormalizedDet Λ 1 < stepNd h (0 + 1) / √(kappa (latticeRank Λ)) / 2 := by
    rw [← first, div_div, lt_div_iff₀ (by positivity)]
    nlinarith [ndj_pos Λ 1]
  have dist_lt : Metric.infDist t Λ < ϱ 0 :=
    calc Metric.infDist t Λ ≤ 0.49 * successiveNormalizedDet Λ 1 := near
      _ < stepNd h (0 + 1) / √(kappa (latticeRank Λ)) / 2 := room
      _ ≤ ϱ 0 := (H.radius 0 len_pos).1
  obtain rfl : i = 0 := Nat.eq_zero_of_not_pos fun hi => (H.radius_le hi).not_gt dist_lt
  have image (x) : (linearSpan (term h 0))ᗮ.starProjection x = x := by
    simp [term, linearSpan, Submodule.starProjection_top]
  obtain ⟨within, beyond⟩ := H.near len_pos
  simp only [image] at within beyond
  exact ⟨rfl, fun x hx ne => within.trans_lt (beyond x hx ne)⟩

omit h0 in
/-- Step 4 for `i_* = j + 1`, the two displays; `c - z` is the projection of `t - y` to `M_(i_*)`. -/
theorem norm_sq_le {j : ℕ} (hi : i = j + 1) (close : ‖(linearSpan (term h i)).starProjection (t - y)‖ ≤
      Phi (latticeRank Λ) * stepNd h i / kappa (latticeRank Λ)) :
    ‖t - y‖ ^ 2 ≤ (1 + 4 * Phi (latticeRank Λ) ^ 2) * L ^ 2 ∧
      ‖t - y‖ ^ 2 ≤ (1 / 4 + Phi (latticeRank Λ) ^ 2) * successiveNormalizedDet Λ (latticeRank Λ) ^ 2 := by
  subst hi
  have split : ‖t - y‖ ^ 2 ≤ ‖(linearSpan (term h (j + 1)))ᗮ.starProjection (t - y)‖ ^ 2 +
      (Phi (latticeRank Λ) * (stepNd h (j + 1) / kappa (latticeRank Λ))) ^ 2 := by
    rw [(linearSpan (term h (j + 1))).norm_sq_eq_add_norm_sq_starProjection (t - y), add_comm, ← mul_div_assoc]
    gcongr
  have image_le : ‖(linearSpan (term h (j + 1)))ᗮ.starProjection (t - y)‖ ≤ L := H.eq ▸ le_max_right ..
  have radius_le : ϱ j ≤ L := H.eq ▸ le_max_left ..
  obtain ⟨le_root, root_le⟩ := H.stepNd_div_le j.lt_succ_self
  have image_le_half :
      ‖(linearSpan (term h (j + 1)))ᗮ.starProjection (t - y)‖ ≤ successiveNormalizedDet Λ (latticeRank Λ) / 2 := by
    obtain last | hi := H.le.eq_or_lt
    · rw [H.image_eq_zero ht last, norm_zero]
      positivity
    · exact (H.norm_image_lt hi).1.trans (H.norm_image_lt hi).2.le
  have step_le : stepNd h (j + 1) ≤ successiveNormalizedDet Λ (latticeRank Λ) := stepNd_le_ndj_last h j.succ_pos H.le
  constructor
  · calc _ ≤ L ^ 2 + (Phi (latticeRank Λ) * (2 * L)) ^ 2 := split.trans (by gcongr; linarith)
      _ = _ := by ring
  · calc _ ≤ (successiveNormalizedDet Λ (latticeRank Λ) / 2) ^ 2 +
      (Phi (latticeRank Λ) * successiveNormalizedDet Λ (latticeRank Λ)) ^ 2 := by
          refine split.trans ?_
          gcongr
          exact (div_le_self (stepNd_pos ..).le (one_le_kappa _)).trans step_le
      _ = _ := by ring

/-- The assertions of Theorem B (c), from Steps 2, 4 and 5. -/
theorem isCvp (close : 0 < i → ‖(linearSpan (term h i)).starProjection (t - y)‖ ≤
    Phi (latticeRank Λ) * stepNd h i / kappa (latticeRank Λ)) : IsCvp h t y L := by
  obtain ⟨nonneg, le_dist⟩ := H.le_infDist ht
  have root {a c : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (sq_le : ‖t - y‖ ^ 2 ≤ a * c ^ 2) : ‖t - y‖ ≤ √a * c := by
    rw [← Real.sqrt_sq hc, ← Real.sqrt_mul ha]
    exact Real.le_sqrt_of_sq_le sq_le
  obtain ⟨ratio, cover⟩ : ‖t - y‖ ^ 2 ≤ (1 + 4 * Phi (latticeRank Λ) ^ 2) * L ^ 2 ∧
      ‖t - y‖ ^ 2 ≤ (1 / 4 + Phi (latticeRank Λ) ^ 2) * successiveNormalizedDet Λ (latticeRank Λ) ^ 2 := by
    obtain zero | ⟨j, succ⟩ := i.eq_zero_or_eq_succ_pred.imp_right fun e => (⟨_, e⟩ : ∃ j, i = j + 1)
    · obtain ⟨rfl, -, le_radius, radius_lt⟩ := H.of_zero ht h0 zero
      have half : ‖t - y‖ ^ 2 ≤ (successiveNormalizedDet Λ (latticeRank Λ) / 2) ^ 2 := by
        gcongr
        exact le_radius.trans radius_lt.le
      exact ⟨le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (by positivity)),
        by linarith [sq_nonneg (Phi (latticeRank Λ) * successiveNormalizedDet Λ (latticeRank Λ))]⟩
    · exact H.norm_sq_le ht succ (close (succ ▸ j.succ_pos))
  exact
    { nonneg, le_dist
      dist_le := dist_eq_norm t y ▸ Metric.infDist_le_dist_of_mem H.mem
      ratio := root nonneg (by positivity) ratio
      cover := root (ndj_pos ..).le (by positivity) cover
      closest near := (H.closest h0 near).2 }

end CvpSteps

/-- What the list of `d` tells; `V` is the space of the quotient, `y` the preimage of the element of the list. -/
private structure LevelSpec (V : Submodule ℝ F) (Λ : Submodule ℤ F) (t y : F) (d : Level r) : Prop where
  far : d.list = [] → ∀ x ∈ Λ, √d.R < ‖V.starProjection (t - x)‖
  dist : d.list ≠ [] → ‖V.starProjection (t - y)‖ ^ 2 = quad d.quot.2.G (d.τ - fun j => (d.list.headD 0 j : ℚ))
  near : d.list ≠ [] → ‖V.starProjection (t - y)‖ ≤ √d.R ∧
    ∀ x ∈ Λ, V.starProjection x ≠ V.starProjection y → √d.R < ‖V.starProjection (t - x)‖

private theorem levelBefore_succ {D : List (Level r)} {i : ℕ} (h : i < D.length) :
    levelBefore D (i + 1) = some D[i] := by
  rw [levelBefore, List.take_succ_eq_append_getElem h, List.getLast?_concat]

section
variable [halfGapTask.Method]

/-- `ϱ_i²`, for the pair `p = (M_i, M_(i+1))`. -/
noncomputable abbrev gapSq (p : TermPair r) : ℚ := halfGapTask.run (r, p.det q.G, p.rank)

/-- What Step 1 has for the pair `p`, if the list is `l`. -/
noncomputable abbrev levelOf (p : TermPair r) (l : List (Fin (finrank ℤ (Given.perp p.1)) → ℤ)) : Level r :=
  ⟨q.onTerm p.2, (p.rank, p.det q.G), gapSq q p, q.over p.1, quotCoords (Given.perp p.1) t, l⟩

/-- `d` is the result of Step 1 for the pair `p`. -/
@[expose] def IsLevel (p : TermPair r) (d : Level r) : Prop :=
  ∃ l : List _, (∀ x, x ∈ l ↔ IsNear (q.quot p.1).G (quotCoords (Given.perp p.1) t) (gapSq q p) x) ∧ l.length ≤ 1 ∧
    d = levelOf q t p l

private theorem IsLevel.radius {p d} (h : IsLevel q t p d) : d.R = gapSq q p := by
  obtain ⟨_, -, -, rfl⟩ := h
  rfl

private theorem IsLevel.unique {p d d'} (h : IsLevel q t p d) (h' : IsLevel q t p d') : d = d' := by
  obtain ⟨l, mem, short, rfl⟩ := h
  obtain ⟨l', mem', short', rfl⟩ := h'
  have same : ∀ x, x ∈ l ↔ x ∈ l' := fun x => (mem x).trans (mem' x).symm
  clear mem mem'
  rcases l with _ | ⟨_, _ | _⟩ <;> rcases l' with _ | ⟨_, _ | _⟩ <;> simp_all

/-- If `i_* > 0`, Step 3 reads what Step 1 has for `i_* - 1`. -/
private theorem cases_levelBefore {P : List (TermPair r)} {D} (hD : List.Forall₂ (IsLevel q t) P D) :
    starIdx D = 0 ∧ levelBefore D (starIdx D) = none ∨ ∃ i p l, starIdx D = i + 1 ∧ P[i]? = some p ∧
      levelBefore D (starIdx D) = some (levelOf q t p l) := by
  have le : starIdx D ≤ D.length := D.findIdx_le_length
  generalize starIdx D = i at le
  obtain _ | i := i
  · exact .inl ⟨rfl, rfl⟩
  · obtain ⟨l, -, -, e⟩ := (List.forall₂_iff_get.1 hD).2 i (hD.length_eq ▸ le) le
    exact .inr ⟨i, _, l, rfl, List.getElem?_eq_getElem _, (levelBefore_succ le).trans (congrArg some e)⟩

variable {q t} in
private theorem exists_of_levelBefore {P : List (TermPair r)} {D d} (hD : List.Forall₂ (IsLevel q t) P D)
    (h : levelBefore D (starIdx D) = some d) : ∃ p ∈ P, d.next = q.onTerm p.2 ∧ d.α = (p.rank, p.det q.G) := by
  obtain ⟨-, e⟩ | ⟨_, p, _, -, hp, e⟩ := cases_levelBefore q t hD <;> cases e.symm.trans h
  exact ⟨p, List.mem_of_getElem? hp, rfl, rfl⟩

section
variable {n q} {k : ℕ} {b : Fin r → F} {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} (hq : q.Realizes b Λ ζ)
  (hΛ : IsModLat n k Λ ζ)
include hq hΛ

section
variable {i : ℕ} {p : TermPair r} (hp : (termPairs (filtrationOf q.G))[i]? = some p)
include hp

private theorem gap_spec : stepNd hΛ.isLat (i + 1) / √(kappa r) / 2 ≤ √(gapSq q p) ∧
    √(gapSq q p) < stepNd hΛ.isLat (i + 1) / 2 :=
  have ⟨rank_pos, pow_eq⟩ := (termPair_roles hq hΛ hp).2.1
  have pos := stepNd_pos hΛ.isLat (i + 1)
  Common.Search.Method.spec (A := halfGapTask) (r, p.det q.G, p.rank) ⟨rank_pos.trans ((Nat.sub_le ..).trans
    (finrank_le_dim _)), mod_cast (pow_pos pos _).trans_eq pow_eq, rank_pos⟩ _ pos pow_eq

private theorem gap_pos : 0 < gapSq q p := by
  exact_mod_cast Real.sqrt_pos.1 (lt_of_lt_of_le (by rw [kappa]; positivity) (gap_spec hq hΛ hp).1)

/-- Step 1: Corollary 11.15 applies to `M / M_i`, and `2 ϱ_i < α_(i+1) = nd_min (M / M_i)`. -/
private theorem gap_data :
    ∃ b' w l, DecodeData n (k - finrank ℤ p.1 / n) (q.quot p.1) b' (quotientLattice (term hΛ.isLat i) Λ) ζ 1
    √(gapSq q p) w l (gapSq q p) ∧
      .ofReal (2 * √(gapSq q p)) < extendedMinNormalizedDet (quotientLattice (term hΛ.isLat i) Λ) := by
  obtain ⟨b', -, isModLat, realizes, -⟩ := termPair_quot hq hΛ hp
  refine ⟨b', _, _, realizes.decodeData_sqrt isModLat le_rfl (gap_pos hq hΛ hp), ?_⟩
  rw [(termPair_roles hq hΛ hp).2.2, ENNReal.ofReal_lt_ofReal_iff (stepNd_pos ..)]
  linarith [(gap_spec hq hΛ hp).2]

/-- Step 1: as `2 ϱ_i < nd_min (M / M_i)`, at most one point of `M / M_i` lies within `ϱ_i` of `t_i`. -/
private theorem exists_isLevel : ∃ d, IsLevel q t p d := by
  obtain ⟨b', _, _, H, sparse⟩ := gap_data hq hΛ hp
  let near x := IsNear (q.quot p.1).G (quotCoords (Given.perp p.1) t) (gapSq q p) x
  have unique {x y} (hx : near x) (hy : near y) : x = y := by
    by_contra ne
    have short : ‖latticePoint b' x - latticePoint b' y‖ ≤ 2 * √(gapSq q p) :=
      (norm_sub_le_norm_sub_add_norm_sub _ (rationalPoint b' (quotCoords (Given.perp p.1) t)) _).trans
        (by linarith [H.isNear.1 hx, H.isNear.1 hy,
          norm_sub_rev (latticePoint b' x) (rationalPoint b' (quotCoords (Given.perp p.1) t))])
    exact (sparse.trans_le (ndMin_le_norm (sub_mem (H.latticePoint_mem x) (H.latticePoint_mem y))
      (sub_ne_zero.2 (H.latticePoint_injective.ne ne)))).not_ge (ENNReal.ofReal_le_ofReal short)
  by_cases some_near : ∃ x, near x
  · obtain ⟨x, hx⟩ := some_near
    exact ⟨_, [x], fun y => List.mem_singleton.trans ⟨(· ▸ hx), (unique · hx)⟩, le_rfl, rfl⟩
  · exact ⟨_, [], fun y => iff_of_false List.not_mem_nil fun hy => some_near ⟨y, hy⟩, zero_le_one, rfl⟩

/-- Step 1 asks for the filtration of an embedding lattice, of a rank between `2` and `k + 1`. -/
theorem quotLevel_abides : (quotLevel n q t (q.terms p)).Abides filtAns
    (fun x => x.Valid ∧ x.n = n ∧ 2 ≤ x.k ∧ x.k ≤ k + 1) (IsLevel q t p) := by
  obtain ⟨_, _, _, H, sparse⟩ := gap_data hq hΛ hp
  obtain ⟨_, rank_pos, -⟩ := termPair_quot hq hΛ hp
  refine .step_bind (.step_bind (.step_bind (.step_bind (.bind ⟨bdd_list H sparse, (bdd_asks H).mono ?_⟩ ?_))))
  · exact fun _ ⟨valid, degree, rank⟩ =>
      ⟨valid, degree, rank ▸ Nat.succ_le_succ rank_pos, rank ▸ Nat.succ_le_succ (Nat.sub_le ..)⟩
  · rintro _ ⟨l, rfl, ⟨-, mem⟩, short⟩
    exact .step_bind (.pure ⟨l, fun x => (mem x).trans H.isNear.symm, short, rfl⟩)

private theorem quotLevel_within : (quotLevel n q t (q.terms p)).Asks filtAns (FiltQuery.Within n (k + 1)) :=
  (quotLevel_abides t hq hΛ hp).asks.mono fun _ ⟨valid, degree, lower, upper⟩ => ⟨valid, by omega, degree.le, upper⟩

theorem cvpLevel_asks {S : Interface} {a : AllowedAnswers S} {ok : S.Query → Prop} :
    (cvpLevel n q t (q.terms p)).Asks (tryAns.add a) (Sum.elim (FiltQuery.Within n (k + 1)) ok) :=
  .inl (asks_tried (quotLevel_within t hq hΛ hp))

private theorem quotLevel_wp (T c : ℝ≥0∞) :
    (quotLevel n q t (q.terms p)).wp ((Laws.on filtAns).fn fun _ => T) c 0 ≤ c + T :=
  have ⟨_, _, _, H, _⟩ := gap_data hq hΛ hp
  bdd_wp_le H T c

/-- Step 1: the list is empty, or its element is the point of `M / M_i` within `ϱ_i` of `t_i`. -/
private theorem IsLevel.spec {d} (h : IsLevel q t p d) : LevelSpec (linearSpan (term hΛ.isLat i))ᗮ Λ (rationalPoint b t)
    (latticePoint b (quotLift d.quot.1 (d.list.headD 0))) d := by
  obtain ⟨b', -, -, realizes, image, lift⟩ := termPair_quot hq hΛ hp
  obtain ⟨l, mem, short, rfl⟩ := h
  simp only [realizes.isNear_iff (Real.sqrt_nonneg _) (Real.sq_sqrt (mod_cast (gap_pos hq hΛ hp).le))] at mem
  have coords (x) (hx : x ∈ Λ) : ∃ z, latticePoint b' z = (linearSpan (term hΛ.isLat i))ᗮ.starProjection x :=
    have ⟨z, _, e⟩ := realizes.lat_eq.ge ⟨x, hx, rfl⟩
    ⟨z, e⟩
  obtain _ | ⟨z, _ | _⟩ := l
  · refine ⟨fun _ x hx => ?_, fun nonempty => absurd rfl nonempty, fun nonempty => absurd rfl nonempty⟩
    obtain ⟨z, hz⟩ := coords x hx
    rw [map_sub, ← image, ← hz, ← not_le, ← mem]
    simp
  · refine ⟨nofun, fun _ => ?_, fun _ => ?_⟩ <;> simp only [map_sub, ← image, lift, List.headD_cons]
    · rw [← pt_intCast, ← map_sub, realizes.norm_pt_sq]
      rfl
    · refine ⟨(mem z).1 (by simp), fun x hx other => ?_⟩
      obtain ⟨z, hz⟩ := coords x hx
      rw [← hz, ← not_le, ← mem]
      rintro (_ | ⟨_, ⟨⟩⟩)
      exact other hz.symm
  · simp at short

omit [halfGapTask.Method] in
/-- Step 3: `y = ỹ + z` has the image `p`, and the projection of `t - y` to `M_(i_*)` is `c - z`, which
Corollary 13.2 (b) bounds. -/
private theorem cvpClose_out [denseTask.Method] {y₀ y}
    (h : (cvpClose n q t (fun _ M => closeVector n M) (q.onTerm p.2) (p.rank, p.det q.G) y₀).Out (tryAns.add ⊤)
      (some y)) :
    let V := linearSpan (term hΛ.isLat (i + 1))
    Vᗮ.starProjection (latticePoint b y) = Vᗮ.starProjection (latticePoint b y₀) ∧
      ‖V.starProjection (rationalPoint b t - latticePoint b y)‖ ≤ Phi r * stepNd hΛ.isLat (i + 1) / kappa r := by
  obtain ⟨k', -, H, -, le⟩ := termPair_dense hq hΛ hp
  obtain ⟨_, ⟨_, -, rfl⟩, _, ⟨_, -, rfl⟩, _, ⟨_, -, rfl⟩, _ | z, o, _, -, ⟨⟩⟩ := h
  have mem (u) : latticePoint b (u ᵥ* hnfOf p.2) ∈ linearSpan (term hΛ.isLat (i + 1)) :=
    Submodule.subset_span (latPoint_vecMul (b := b) _ u ▸ H.latticePoint_mem u)
  have close := (closeVector_sure H _ _ (out_tries (out_inr.1 o)) z rfl).trans le
  have fixed (u) : (linearSpan (term hΛ.isLat (i + 1))).starProjection (latticePoint b (u ᵥ* hnfOf p.2)) =
      latticePoint (fun j => latticePoint b (hnfOf p.2 j)) u :=
    (Submodule.starProjection_eq_self_iff.2 (mem u)).trans (latPoint_vecMul ..).symm
  have projection := hq.pt_projRows (W := p.2) (t - ratV y₀)
  rw [map_sub, pt_intCast, (hq.termPairs_spec (hq.map_filtration hΛ.isLat) hp).2.2.1] at projection
  refine ⟨by simp only [map_add, Submodule.starProjection_orthogonal_apply_eq_zero (mem _), add_zero],
    le_trans (le_of_eq (congrArg _ ?_)) close⟩
  rw [map_add, map_add, ← sub_sub, ← sub_sub, map_sub, map_sub, ← projection, fixed, fixed, ← pt_intCast, ← map_sub]
  rfl

end

variable {D : List (Level r)} (hD : List.Forall₂ (IsLevel q t) (termPairs (filtrationOf q.G)) D)

theorem isLevel_of_outs {S : Interface} {ans : AllowedAnswers (trySig ⊞ S)} (filt : ∀ x o, ans (.inl x) o → tryAns x o)
    (h : TermOuts ans q (cvpLevel n q t) D) : List.Forall₂ (IsLevel q t) (termPairs (filtrationOf q.G)) D :=
  List.forall₂_iff_get.2 ((List.forall₂_iff_get.1 h).imp_right fun h i _ _ =>
    sure_tried (quotLevel_abides t hq hΛ (List.getElem?_eq_getElem _)).sure _ ((out_inl.1 (h i _ _)).mono filt) _ rfl)

include hD in
/-- Steps 1 and 2, for the results `D` of Step 1. -/
theorem cvp_levels : ∃ (L : ℝ) (ϱ : ℕ → ℝ), L ^ 2 = boundSq D (starIdx D) ∧
    CvpSteps hΛ.isLat (rationalPoint b t) (latticePoint b (starLift D (starIdx D))) L ϱ (starIdx D) := by
  have len := hD.length_eq.symm.trans (length_termPairs (hq.map_filtration hΛ.isLat))
  have pair (j) (hj : j < D.length) := List.getElem?_eq_getElem (hD.length_eq ▸ hj)
  have level (j) (hj : j < D.length) := (List.forall₂_iff_get.1 hD).2 j (hD.length_eq ▸ hj) hj
  have spec (j) (hj : j < D.length) := IsLevel.spec t hq hΛ (pair j hj) (d := D[j]) (level j hj)
  have star_le : starIdx D ≤ D.length := D.findIdx_le_length
  have nonempty (h : starIdx D < D.length) : D[starIdx D].list ≠ [] := by
    simpa using! List.findIdx_getElem (p := fun d : Level r => !d.list.isEmpty) (w := h)
  have dist : ‖(linearSpan (term hΛ.isLat (starIdx D)))ᗮ.starProjection
    (rationalPoint b t - latticePoint b (starLift D (starIdx D)))‖ ^ 2 =
      starDist D (starIdx D) := by
    rw [starLift, starDist]
    refine star_le.eq_or_lt.elim (fun last => ?_) fun h => List.getElem?_eq_getElem h ▸ (spec _ h).dist (nonempty h)
    rw [List.getElem?_eq_none last.ge,
      Submodule.starProjection_orthogonal_apply_eq_zero (by simpa [term, last, len] using hq.pt_mem t)]
    simp
  refine ⟨_, fun j => √(D[j]?.elim 0 Level.R : ℚ), ?square,
    { radius j hj := ?radius, le := len ▸ star_le, mem := hq.latticePoint_mem _, far j hj := ?far, near h := ?near,
      eq := rfl }⟩
  case square =>
    rw [boundSq]
    clear nonempty
    generalize starIdx D = i at dist star_le
    obtain _ | i := i
    · rw [ite_eq_left rfl, max_eq_right (norm_nonneg _), dist]
      rfl
    · have sq_max (R : ℝ) {d : ℝ} (nonneg : 0 ≤ d) : max √R d ^ 2 = max R (d ^ 2) := by
        rw [← Real.sqrt_sq nonneg, ← Real.sqrt_monotone.map_max, Real.sq_sqrt (le_max_of_le_right (sq_nonneg _)),
          Real.sq_sqrt (sq_nonneg _)]
      rw [ite_eq_right i.succ_ne_zero, sq_max _ (norm_nonneg _), dist, Nat.add_sub_cancel,
        List.getElem?_eq_getElem star_le, levelBefore_succ star_le]
      exact (Rat.cast_max ..).symm
  case radius =>
    rw [hq.rk_eq, List.getElem?_eq_getElem (len ▸ hj), Option.elim_some,
      IsLevel.radius q t (d := D[j]'(len ▸ hj)) (level j (len ▸ hj))]
    exact gap_spec hq hΛ (pair j (len ▸ hj))
  case far =>
    rw [List.getElem?_eq_getElem (hj.trans_le star_le)]
    exact (spec j (hj.trans_le star_le)).far (by simpa using List.not_of_lt_findIdx hj)
  case near =>
    rw [starLift, List.getElem?_eq_getElem (len ▸ h)]
    exact (spec _ (len ▸ h)).near (nonempty (len ▸ h))

/-- The outputs are those of Steps 1 to 3. -/
theorem cvp_steps [denseTask.Method] : (cvp n q t).Sure (tryAns.add ⊤) fun o =>
    ∀ y ∈ o, ∃ (L : ℝ) (ϱ : ℕ → ℝ) (i : ℕ), L ^ 2 = y.2 ∧ CvpSteps hΛ.isLat (rationalPoint b t)
      (latticePoint b y.1) L ϱ i ∧
      (0 < i → ‖(linearSpan (term hΛ.isLat i)).starProjection (rationalPoint b t - latticePoint b y.1)‖ ≤
        Phi r * stepNd hΛ.isLat i / kappa r) := by
  rintro _ o y rfl
  obtain ⟨D, o₂, o⟩ := out_overTerms o
  have levels := isLevel_of_outs t hq hΛ (fun _ _ => id) o₂
  obtain ⟨L, ϱ, sq_eq, steps⟩ := cvp_levels t hq hΛ levels
  obtain ⟨_, ⟨_, -, rfl⟩, _, ⟨_, -, rfl⟩, _, ⟨_, -, rfl⟩, o⟩ := o
  obtain ⟨zero, e⟩ | ⟨i, p, l, succ, hp, e⟩ := cases_levelBefore q t levels <;> rw [e] at o
  · cases o
    exact ⟨L, ϱ, _, sq_eq, steps, fun h => absurd zero h.ne'⟩
  · obtain ⟨z, o', ⟨⟩⟩ := out_andThen.1 o
    obtain ⟨image, close⟩ := cvpClose_out t hq hΛ hp o'
    exact ⟨L, ϱ, _, sq_eq, steps.congr (hq.latticePoint_mem _) (succ ▸ image), fun _ => succ ▸ close⟩

/-- Theorem B (c), the outputs, whatever the samples are. -/
theorem cvp_sure [denseTask.Method] (hk : 1 ≤ k) : (cvp n q t).Sure (tryAns.add ⊤) fun o =>
    ∀ y ∈ o, ∃ L : ℝ, L ^ 2 = y.2 ∧ IsCvp hΛ.isLat (rationalPoint b t) (latticePoint b y.1) L :=
  (cvp_steps t hq hΛ).mono fun _ h y hy =>
    have ⟨L, _, _, sq_eq, steps, close⟩ := h y hy
    ⟨L, sq_eq, steps.isCvp (hq.pt_mem t) (hΛ.ne_bot hk) (hq.rk_eq.symm ▸ close)⟩

private theorem cvpBy_asks (hk : 1 ≤ k) {S : Interface} {close : CloseAlg S} {a : AllowedAnswers S}
    {ok : S.Query → Prop} (h : ∀ (i : ℕ) p c, (termPairs (filtrationOf q.G))[i]? = some p →
      (close _ (q.sub p.2) p.rank (p.det q.G) c).Asks a ok) :
    (cvpBy n q t close).Asks (tryAns.add a) (Sum.elim (FiltQuery.Within n (k + 1)) ok) := by
  refine overTerms_asks hq hΛ hk (fun _ _ hp => ?_) fun D o => ?_
  · exact cvpLevel_asks t hq hΛ hp
  · refine .bind .step ?_
    rintro _ ⟨_, -, rfl⟩
    refine .bind .step fun _ _ => .bind .step fun _ _ => ?_
    obtain ⟨-, e⟩ | ⟨_, _, _, -, hp, e⟩ := cases_levelBefore q t (isLevel_of_outs t hq hΛ (fun _ _ => id) o) <;> rw [e]
    · exact .pure
    · exact .andThen (.step_bind (.step_bind (.step_bind (.bind (.inr (h _ _ _ hp).tries) fun _ _ => .step))))
        fun _ _ => .pure

theorem cvp_asks [denseTask.Method] (hk : 1 ≤ k) : (cvp n q t).Asks (tryAns.add ⊤) (Both.Within n k) :=
  cvpBy_asks t hq hΛ hk fun _ _ c hp =>
    have ⟨_, rank_le, data, bound, _⟩ := termPair_dense hq hΛ hp
    (closeVector_asks data bound c).mono fun _ ⟨valid, degree, rank⟩ => ⟨valid, degree, rank.trans rank_le⟩

/-- Section 13.3, "Terms and quotients", last item, for part (c): the calls are made in ranks at most `k + 1`. -/
theorem cvp_ranks (hk : 1 ≤ k) : (cvpBy n q t (callClose n)).Asks (tryAns.add closeAns)
    (Sum.elim (FiltQuery.Within n (k + 1)) fun x : closeSig.Query => x.1.Within n k) :=
  cvpBy_asks t hq hΛ hk fun _ _ _ hp => .ask (termPair_within hq hΛ hp)

/-- Theorem B (c), the probability of "failure". -/
theorem cvp_prob [denseTask.Method] : (cvp n q t).prob (tryLaws.add dgsLaws) (· = none) ≤ 1 / 2 := by
  have e := (hq.valid hΛ).div_eq
  refine overTerms_prob hq hΛ (fun _ _ hp => ?_) fun D o => ?_
  · exact (wp_inl _).trans_le ((prob_tried (quotLevel_wp t hq hΛ hp)).trans_eq (by rw [e]))
  change prob _ ((levelBefore D (starIdx D)).elim ..) _ ≤ _
  obtain ⟨-, e'⟩ | ⟨_, _, _, -, hp, e'⟩ :=
    cases_levelBefore q t (isLevel_of_outs t hq hΛ (fun _ _ ⟨_, h, h'⟩ => h.1 _ h') o) <;> rw [e']
  · simp
  · obtain ⟨_, -, H, h, -⟩ := termPair_dense hq hΛ hp
    refine (prob_andThen ?_ (by simp)).trans_eq (add_zero _)
    refine (wp_inr _).trans_le (le_trans (prob_mono (E := dgsLaws.fn 0) (t := tries ..) ?_)
      ((prob_tries (closeVector_prob H h _)).trans_eq (by rw [e])))
    simp

/-- Section 13.3, "Terms and quotients", last item, for part (c): at most `k + 1` calls to the algorithm of Corollary
9.9 (an execution counts `T`) and one call to that of Corollary 13.2 (b) (`T'`); each call is executed at most
`⌈lg (2k + 4)⌉` times. A round of a loop counts `c`. -/
theorem cvp_calls (T T' c : ℝ≥0∞) :
    (cvpBy n q t (callClose n)).wp ((Laws.on (tryAns.add closeAns)).fn (Sum.elim (fun _ => T) fun _ => T')) c 0 ≤
      reps k * ((k + 1) * T + T') + ((k + 2) * reps k + 3 * (k + 1)) * c := by
  have rank := (hq.valid hΛ).div_eq
  refine (overTerms_wp hq hΛ (x := c + (reps k * (T + c) + c)) (y := reps k * (T' + c) + c) (fun _ _ hp => ?_)
    fun D _ => ?_).trans_eq (by ring)
  · exact (wp_inl _).trans_le (rank ▸ wp_tried (quotLevel_wp t hq hΛ hp))
  change wp _ _ ((levelBefore D (starIdx D)).elim ..) _ ≤ _
  cases levelBefore D (starIdx D)
  · simp
  · refine le_of_le_of_eq (wp_bind_le (r' := 0) (Laws.good ..) ((wp_inr _).trans_le (rank ▸ wp_tries ?_))
      fun | none, _ | some _, _ => le_rfl) (add_zero _)
    exact (Laws.fn_le_const (x := 0) fun _ _ => le_rfl).trans_eq (add_zero _)

theorem cvp_wp (T : ℕ) : (cvpBy n q t (callClose n)).wp ((Laws.on (tryAns.add closeAns)).fn fun _ => T) 1 0 ≤
    (7 * (k + 1) ^ 2 : ℕ) * (T + 1 : ℕ) := by
  refine (Sum.elim_lam_const_lam_const (T : ℝ≥0∞) ▸ cvp_calls t hq hΛ T T 1).trans ?_
  norm_cast
  grw [reps_le k]
  ring_nf
  omega

/-! ## The number `𝖫`, with a filtration oracle -/

private theorem out_cvpBound {s} (h : (cvpBound n q t).Out filtAns s) :
    ∃ D, List.Forall₂ (IsLevel q t) (termPairs (filtrationOf q.G)) D ∧ s = boundSq D (starIdx D) := by
  obtain ⟨_, rfl, _, formed, D, o, _, ⟨_, -, rfl⟩, _, -, rfl⟩ := h
  obtain rfl := out_formTerms formed
  have each : ∀ x ∈ (termPairs (filtrationOf q.G)).map q.terms,
      (quotLevel n q t x).Sure filtAns (IsLevel q t (x.1.1, x.2.1)) :=
    List.forall_mem_map.2 fun _ hp => (quotLevel_abides t hq hΛ (List.getElem?_of_mem hp).choose_spec).sure
  have levels := List.forall₂_map_left_iff.1 (Sure.mapA each D o)
  exact ⟨D, levels, rfl⟩

/-- Step 1 has a result for each `i < s`. -/
private theorem exists_levels : ∃ D, List.Forall₂ (IsLevel q t) (termPairs (filtrationOf q.G)) D := by
  have each : ∀ p ∈ termPairs (filtrationOf q.G), ∃ d, IsLevel q t p d := fun p hp =>
    have ⟨_, hp⟩ := List.getElem?_of_mem hp
    exists_isLevel t hq hΛ hp
  choose d level using each
  exact ⟨(termPairs (filtrationOf q.G)).pmap d fun _ => id, List.forall₂_iff_get.2
    ⟨by simp, fun i _ _ => by simpa using level _ _⟩⟩

/-- After Example 13.3: the number `𝖫² = s` that the algorithm of Theorem B (c) returns is the output of `cvpBound`, and
`𝖫 ≤ dist(t, M)`. -/
theorem exists_cvpBound [denseTask.Method] : ∃ s : ℚ, √s ≤ Metric.infDist (rationalPoint b t) Λ ∧
    (cvpBound n q t).Sure filtAns (· = s) ∧ (cvp n q t).Sure (tryAns.add ⊤) fun o => ∀ y ∈ o, y.2 = s := by
  have levels_of_out {y} (h : (cvp n q t).Out (tryAns.add ⊤) (some y)) :
      ∃ D, List.Forall₂ (IsLevel q t) (termPairs (filtrationOf q.G)) D ∧ y.2 = boundSq D (starIdx D) := by
    obtain ⟨D, levels, o⟩ := out_overTerms h
    refine ⟨D, isLevel_of_outs t hq hΛ (fun _ _ => id) levels, ?_⟩
    obtain ⟨_, ⟨_, -, rfl⟩, _, ⟨_, -, rfl⟩, _, ⟨_, -, rfl⟩, o⟩ := o
    generalize levelBefore D (starIdx D) = d at o
    cases d
    · cases o; rfl
    · obtain ⟨_, -, ⟨⟩⟩ := out_andThen.1 o; rfl
  obtain ⟨D, hD⟩ := exists_levels t hq hΛ
  have unique {D'} (hD' : List.Forall₂ (IsLevel q t) (termPairs (filtrationOf q.G)) D') : D' = D :=
    List.ext_getElem (hD'.length_eq.symm.trans hD.length_eq) fun i a c =>
      ((List.forall₂_iff_get.1 hD').2 i (hD'.length_eq ▸ a) a).unique q t ((List.forall₂_iff_get.1 hD).2 i _ c)
  obtain ⟨L, _, sq_eq, steps⟩ := cvp_levels t hq hΛ hD
  obtain ⟨nonneg, le_dist⟩ := steps.le_infDist (hq.pt_mem t)
  refine ⟨_, by rwa [← sq_eq, Real.sqrt_sq nonneg], fun s o => ?_, ?_⟩
  · obtain ⟨D', hD', rfl⟩ := out_cvpBound t hq hΛ o
    rw [unique hD']
  · rintro _ o y rfl
    obtain ⟨D', hD', e⟩ := levels_of_out o
    rw [e, unique hD']

theorem cvpBound_asks (hk : 1 ≤ k) : (cvpBound n q t).Asks filtAns (FiltQuery.Within n (k + 1)) := by
  refine .bind (.ask ((hq.valid hΛ).within hk k.le_succ)) ?_
  rintro _ rfl
  refine .bind (.step_bind .pure) fun _ formed => ?_
  obtain rfl := out_formTerms formed
  exact .bind (.mapA (List.forall_mem_map.2 fun _ hp => (List.getElem?_of_mem hp).elim fun _ =>
    quotLevel_within t hq hΛ)) fun _ _ => .bind .step fun _ _ => .step

/-- At most `k + 1` queries. -/
theorem cvpBound_wp (T c : ℝ≥0∞) :
    (cvpBound n q t).wp ((Laws.on filtAns).fn fun _ => T) c 0 ≤ (k + 1) * (T + 2 * c) := by
  refine (Laws.fn_le_const (L := .on filtAns) (p := fun _ => T) (q := ⟨n, r, q⟩) (x := k * (c + T + c) + c)
    fun Y ⟨_, hμ, hY⟩ => ?_).trans (le_self_add.trans_eq (by ring : _ + c = _))
  obtain rfl := hμ _ hY
  change wp _ _ (mapA (List.zip ..) _) _ ≤ _
  rw [q.zip_term]
  refine (wp_mapA (T := c + T) (List.forall_mem_map.2 fun p hp => ?_)).trans
    (by grw [List.length_map, length_termPairs_le hq hΛ])
  exact (List.getElem?_of_mem hp).elim fun _ hp => quotLevel_wp t hq hΛ hp T c

end

/-- The algorithm of Theorem B (c) calls the algorithm of Corollary 13.2 (b). -/
theorem subst_cvp {S : Interface} (stop : ∀ x, Alg S (trySig.Answer x)) (dgs : ∀ x, Alg S (dgsSig.Answer x)) :
    (cvp n q t).subst (either stop dgs) =
      (cvpBy n q t (callClose n)).subst (either stop fun x : closeSig.Query => (DenseQuery.close x).subst dgs) := by
  simp only [cvp, cvpBy, subst_overTerms, cvpLevel, subst_either_inl, cvpEnd, bind_eq, subst, subst_step]
  congr! 12 with _ _ D
  cases levelBefore ..
  · rfl
  · simp only [Option.elim, subst_andThen, cvpClose, bind_eq, subst, subst_step, subst_either_inr, subst_tries]
    rfl

end

derive_enc Level

private derive_poly starIdx levelBefore

/-- The fractional parts of the coordinates of `t - y` have a denominator that does not depend on the point `y`. -/
private theorem den_fract_le {g r m : ℕ} {A : Matrix (Fin g) (Fin r) ℚ} (h : Ht m A) (t : Fin r → ℚ) (y : Fin r → ℤ)
    (j) : (Int.fract ((A *ᵥ (t - fun i => (y i : ℚ))) j)).den ≤ 2 ^ (m + leafCount t) := by
  obtain ⟨d, pos, le, tame⟩ := ht_iff.1 h
  obtain ⟨e, pos', le', tame'⟩ := HtOn.values t
  have entry : Den (d * e) (∑ k, A j k * (t k - y k)) :=
    .sum fun k _ => (tame j k).den.mul ((tame' _ ⟨k, rfl⟩).den.sub (.intCast _))
  exact ((entry.sub (.intCast _)).den_le (by positivity)).trans ((Nat.mul_le_mul le le').trans_eq (pow_add ..).symm)

variable {Γ : Ctx} {r n k : Γ.ι → ℕ} {q : ∀ i, Given (r i)} {t : ∀ i, Fin (r i) → ℚ} {p : ∀ i, TermPair (r i)}

/-- The list is recorded and returned with what has been computed before. -/
private theorem Feas.level {M Q : ∀ i, SubGiven (r i)} {α : Γ.ι → ℕ × ℚ} {R : Γ.ι → ℚ}
    {τ : ∀ i, Fin (finrank ℤ (Q i).1) → ℚ} {u : ∀ i, Alg filtSig (Decoding (finrank ℤ (Q i).1))} (hM : Poly Γ M)
    (hα : Poly Γ α) (hR : Poly Γ R) (hQ : Poly Γ Q) (hτ : Poly Γ τ) (hu : Feas Γ (fun _ => filtAns) u) :
    Feas Γ (fun _ => filtAns) fun i => (u i).bind fun y => (Alg.step [13, 0, 3, 1, 3] (y.elim id fun _ => [])).bind
      fun l => .pure (Level.mk (M i) (α i) (R i) (Q i) (τ i) l) := by poly

/-- Step 3; the coordinates of `c` lie in `[0, 1)`, so that `c` has polynomially many bits. -/
private theorem Feas.cvpClose {y : ∀ i, Fin (r i) → ℤ} (hq : Poly Γ q)
    (hM : Poly Γ fun i => (q i).onTerm (p i).2) (numbers : Poly Γ fun i => ((p i).rank, (p i).det (q i).G))
    (hn : PolyU Γ n) (ht : Poly Γ t) (hy : Poly Γ y) :
    Feas Γ (fun _ => tryAns.add closeAns) fun i => cvpClose (n i) (q i) (t i) (QL.callClose (n i))
      ((q i).onTerm (p i).2) ((p i).rank, (p i).det (q i).G) (y i) := by
  have term : Poly Γ fun i => (p i).2 := hM.sigma_fst
  have lattice : Poly Γ fun i => (q i).sub (p i).2 := hM.sigma_snd
  have coords_mem (x : ℚ) : Int.fract x ∈ Set.Ico 0 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  keep coords := by poly
  have matrix : Poly Γ fun i => ((q i).sub (p i).2).G⁻¹ * ((hnfOf (p i).2).map (Int.cast : ℤ → ℚ) * (q i).G) := by poly
  have center : Poly Γ fun i j => Int.fract ((((q i).sub (p i).2).G⁻¹ *ᵥ
      ((hnfOf (p i).2).map (Int.cast : ℤ → ℚ) * (q i).G) *ᵥ (t i - fun j => (y i j : ℚ))) j) := by
    refine .resize_small (by poly) (.finPi lattice.given_rank.bd (.rat (matrix.leafCount.add ht.leafCount)
      (.const 0))) fun i j => ⟨?_, ?_⟩
    · simpa only [mulVec_mulVec] using den_fract_le (.of_leafCount _) (t i) (y i) j
    · exact (abs_of_nonneg (coords_mem _).1).trans_le (coords_mem _).2.le
  keep point := by poly
  keep center
  refine bind (inr (tries ?_ (callClose hn lattice (hq.given_un_rank numbers.fst) numbers.snd center))) (step _ ?_)
  all_goals poly

section
variable {D : ∀ i, List (Level (r i))} {j : Γ.ι → ℕ} (hD : Poly Γ D) (hj : Poly Γ j)
include hD hj

private theorem Poly.boundSq : Poly Γ fun i => boundSq (D i) (j i) := by
  have dist : Poly Γ fun i => starDist (D i) (j i) := by poly [starDist]
  poly [QL.boundSq]

private theorem Poly.starLift (hr : PolyU Γ r) : Poly Γ fun i => starLift (D i) (j i) := by
  poly [QL.starLift, quotLift]

end

variable (hn : PolyU Γ n) (hq : Poly Γ q) (ht : Poly Γ t) (hv : ∀ i, (q i).Valid (n i) (k i))
include hv

private theorem quot_valid (i) {p} (h : p ∈ termPairs (filtrationOf (q i).G)) :
    ((q i).quot p.1).Valid (n i) (k i - finrank ℤ p.1 / n i) ∧ 0 < gapSq (q i) p := by
  have hM := (hv i).realizes.isModLat (hv i)
  obtain ⟨_, hp⟩ := List.getElem?_of_mem h
  obtain ⟨_, _, _, H, -⟩ := gap_data (hv i).realizes hM hp
  exact ⟨H.valid H.isModLat, gap_pos (hv i).realizes hM hp⟩

include hn hq ht

omit hv in
private theorem Feas.cvpEnd {D : ∀ i, List (Level (r i))} (hD : Poly Γ D)
    (levels : ∀ i, List.Forall₂ (IsLevel (q i) (t i)) (termPairs (filtrationOf (q i).G)) (D i)) :
    Feas Γ (fun _ => tryAns.add closeAns) fun i => cvpEnd (n i) (q i) (t i) (QL.callClose (n i)) (D i) := by
  keep index := by poly
  keep bound := .boundSq hD index
  keep lift := .starLift hD index hq.given_rank
  refine option_elim (by poly) (by poly) (andThen ?_ (by poly))
  choose p member next numbers using fun x : (Γ.ext (fun i => Level (r i))
    fun i d => levelBefore (D i) (starIdx (D i)) = some d).ι => exists_of_levelBefore (levels x.1) x.2.2
  exact (cvpClose hq.weaken ((Level.poly_next .var).congr next) ((Level.poly_α .var).congr numbers) hn.weaken
    ht.weaken lift.weaken).congr fun x => by rw [next, numbers]

private theorem Feas.quotLevel (hp : Poly Γ fun i => (q i).terms (p i))
    (mem : ∀ i, p i ∈ termPairs (filtrationOf (q i).G)) :
    Feas Γ (fun _ => filtAns) fun i => quotLevel (n i) (q i) (t i) ((q i).terms (p i)) := by
  keep quotient : Poly Γ fun i => (q i).over (p i).1 := hq.given_over hp.fst.sigma_fst
  have lattice : Poly Γ fun i => (q i).quot (p i).1 := quotient.sigma_snd
  keep target := quotient.sigma_fst.quotCoords ht
  keep numbers := hq.given_alpha hp
  keep radius : Poly Γ fun i => gapSq (q i) (p i) :=
    .halfGapTask hq.given_rank (hq.given_un_rank numbers.fst) numbers.snd
  exact level hp.snd numbers radius quotient target
    (bdd hn lattice target radius (fun i => (quot_valid hv i (mem i)).1) fun i => (quot_valid hv i (mem i)).2)

private theorem Feas.cvpLevel (hp : Poly Γ fun i => (q i).terms (p i))
    (mem : ∀ i, p i ∈ termPairs (filtrationOf (q i).G)) :
    Feas Γ (fun _ => tryAns.add closeAns) fun i => cvpLevel (n i) (q i) (t i) ((q i).terms (p i)) := by
  have module i := (hv i).realizes.isModLat (hv i)
  choose j place using fun i => List.getElem?_of_mem (mem i)
  exact inl (tried (by poly) (quotLevel hn hq ht hv hp mem)
    (fun i => (quotLevel_abides _ (hv i).realizes (module i) (place i)).asks.mono fun _ => And.left)
    fun i => quotLevel_wp _ (hv i).realizes (module i) (place i))

/-- The first query gives the filtration; then one level for each pair of terms, and the end. -/
theorem Feas.cvpBy : Feas Γ (fun _ => tryAns.add closeAns) fun i => cvpBy (n i) (q i) (t i) (QL.callClose (n i)) := by
  have levels {i N Y P D} (first : (QL.tryFiltration N ⟨n i, r i, q i⟩).inl.Out (tryAns.add closeAns) (some Y))
      (formed : (QL.formTerms (q i) Y).Out (tryAns.add closeAns) P)
      (outs : (Alg.mapTry P (QL.cvpLevel (n i) (q i) (t i))).Out (tryAns.add closeAns) (some D)) :
      List.Forall₂ (IsLevel (q i) (t i)) (termPairs (filtrationOf (q i).G)) D := by
    obtain rfl := out_first (fun _ _ => id) first
    obtain rfl := out_formTerms formed
    exact isLevel_of_outs _ (hv i).realizes ((hv i).realizes.isModLat (hv i)) (fun _ _ => id) (termOuts_of outs)
  refine andThen (inl (tryFiltration (by poly) hn.toPoly hq fun i => (hv i).posDef))
    (bind (formTerms hq.weaken .var) (andThen (mapTry .var ?_) ?_))
  · exact onTerms (fun x => out_first (fun _ _ => id) x.1.1.2.2) (·.1.2.2) (·.2.2) .var
      (cvpLevel hn.weaken⁺ hq.weaken⁺ ht.weaken⁺ fun x => hv x.1.1.1)
  · exact cvpEnd hn.weaken⁺ hq.weaken⁺ ht.weaken.weaken.weaken .var
      fun x => levels x.1.1.2.2 x.1.2.2 x.2.2

/-- The first query gives the filtration; then one level for each pair of terms, and the number. -/
theorem Feas.cvpBound : Feas Γ (fun _ => filtAns) fun i => cvpBound (n i) (q i) (t i) := by
  refine bind (askGiven hn.toPoly hq fun i => (hv i).posDef)
    (bind (formTerms hq.weaken .var)
      (bind (mapA .var ?_) (step_share (by poly) fun index => step _ (.boundSq Poly.var.weaken index))))
  exact onTerms (·.1.1.2.2) (·.1.2.2) (·.2.2) .var (quotLevel hn.weaken⁺ hq.weaken⁺ ht.weaken⁺ fun x => hv x.1.1.1)

end

/-! ## Theorem B (b), (c) for the quantum algorithms: outputs, failure and steps -/

variable {stop : ∀ x : FiltQuery, Alg runSig (trySig.Answer x)} {dgs : ∀ x : DgsQuery, Alg runSig (dgsSig.Answer x)}

section
variable {α : Type} {good : α → Prop} {n k : ℕ}

private theorem both_mono : ∀ q a, (tryAns.add dgsAns) q a → (tryAns.add (⊤ : AllowedAnswers dgsSig)) q a
  | .inl _, _, h => h
  | .inr _, _, _ => trivial

theorem asks_both {t : Alg Both α} (hk : 1 ≤ k) (asks : t.Asks (tryAns.add ⊤) (Both.Within n k)) :
    t.Asks (tryAns.add dgsAns) fun q => Sum.elim (fun x : FiltQuery => x.Valid ∧ 1 ≤ x.k) DgsQuery.Valid q ∧
      Sum.elim (fun x : FiltQuery => budget x.n (max x.k 2)) (fun x : DgsQuery => budget x.n (x.k + 1)) q ≤
        budget n (k + 1) :=
  fun q o => match q, asks q (o.mono both_mono) with
    | .inl _, h => ⟨⟨h.1, h.2.1⟩, budget_mono h.2.2.1 (max_le h.2.2.2 (Nat.succ_le_succ hk))⟩
    | .inr _, h => ⟨h.1, budget_mono h.2.1 (Nat.succ_le_succ h.2.2)⟩

theorem Stops.noError (hs : Stops stop) (hd : Samples dgs) (hk : 1 ≤ k) {t : Alg Both (Option α)}
    (asks : t.Asks (tryAns.add ⊤) (Both.Within n k)) (sure : t.Sure (tryAns.add ⊤) fun o => ∀ y ∈ o, good y)
    (fail : t.prob (tryLaws.add dgsLaws) (· = none) ≤ 1 / 2) : NoError (t.subst (either stop dgs)) good :=
  have valid := (asks_both hk asks).mono fun _ h => h.1
  have serves := hs.serves.add hd
  ⟨serves.sure_subst valid fun y o => sure y (o.mono both_mono), (serves.prob_subst valid _).trans fail⟩

end

section
variable {r n k : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {q : Given r}
  {b : Fin r → F} {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} (hd : Samples dgs) (hq : q.Realizes b Λ ζ)
  (hΛ : IsModLat n k Λ ζ) (hk : 1 ≤ k)
include hd hq hΛ hk

theorem Stops.noError_sivp (hs : Stops stop) :
    NoError ((sivp n q).subst (either stop dgs)) (IsSivp b hΛ.isLat) :=
  hs.noError hd hk (sivp_asks hq hΛ hk) (sivp_sure hq hΛ) (sivp_prob hq hΛ)

theorem Stops.noError_cvp (hs : Stops stop) (t : Fin r → ℚ) : NoError ((cvp n q t).subst (either stop dgs))
    fun y => ∃ L : ℝ, L ^ 2 = y.2 ∧ IsCvp hΛ.isLat (rationalPoint b t) (latticePoint b y.1) L :=
  hs.noError hd hk (cvp_asks t hq hΛ hk) (cvp_sure t hq hΛ hk) (cvp_prob t hq hΛ)

end

/-- The calls in ranks at most `k + 1` are within the bound for `k_* = k + 1`. -/
private theorem within_budget {n k : ℕ} (hk : 1 ≤ k) {Q : Type} (x : Q → DenseQuery) : ∀ y : FiltQuery ⊕ Q,
    Sum.elim (FiltQuery.Within n (k + 1)) (fun y => (x y).Within n k) y →
      Sum.elim (fun y : FiltQuery => y.Valid ∧ 1 ≤ y.k) (fun y => (x y).Valid) y ∧
        Sum.elim (fun y : FiltQuery => budget y.n (max y.k 2)) (fun y => (x y).cost) y ≤ budget n (k + 1)
  | .inl _, ⟨valid, pos, degree, rank⟩ => ⟨⟨valid, pos⟩, budget_mono degree (max_le rank (Nat.succ_le_succ hk))⟩
  | .inr _, ⟨valid, degree, rank⟩ => ⟨valid, budget_mono degree (Nat.succ_le_succ rank)⟩

variable {Γ : Ctx} {r n k : Γ.ι → ℕ} {q : ∀ i, Given (r i)} {t : ∀ i, Fin (r i) → ℚ}
  (hd : Samples dgs) (hn : PolyU Γ n) (hq : Poly Γ q) (hv : ∀ i, (q i).Valid (n i) (k i)) (hk : ∀ i, 1 ≤ k i)
  (hb : PBd Γ fun i => budget (n i) (k i + 1))
include hd hn hq hv hk hb

/-- Theorem B (b), the number of steps, from those in Corollaries 9.9 and 13.2 (a). -/
theorem Stops.prompt_sivp (hs : Stops stop) : Long.Prompt Γ fun i => (sivp (n i) (q i)).subst (either stop dgs) := by
  have module i := (hv i).realizes.isModLat (hv i)
  simp only [subst_sivp]
  exact (hs.serves.add hd.serves_short).prompt_subst (.sivpBy hn hq hv)
    (fun i => (sivp_ranks (hv i).realizes (module i) (hk i)).mono (within_budget (hk i) id)) hb
    ((PBd.const 5).mul (hb.rank_of_budget.pow 2)) fun i => sivp_wp (hv i).realizes (module i)

/-- Theorem B (c), the number of steps, from those in Corollaries 9.9 and 13.2 (b). -/
theorem Stops.prompt_cvp (hs : Stops stop) (ht : Poly Γ t) :
    Long.Prompt Γ fun i => (cvp (n i) (q i) (t i)).subst (either stop dgs) := by
  have module i := (hv i).realizes.isModLat (hv i)
  simp only [subst_cvp]
  exact (hs.serves.add hd.serves_close).prompt_subst (.cvpBy hn hq ht hv)
    (fun i => (cvp_ranks _ (hv i).realizes (module i) (hk i)).mono (within_budget (hk i) Sigma.fst)) hb
    ((PBd.const 7).mul (hb.rank_of_budget.pow 2)) fun i => cvp_wp _ (hv i).realizes (module i)

end QL

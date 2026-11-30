/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Analysis.Measure.BallVolume
import QL.LinAlg.Euclid.Stretch
public import QLStatement.Base.Math.Measure
public import PaperDefs.Common.Lattices
public import QL.LinAlg.Euclid.Norm

/-! # Integer points in a ball and in the intersection of two balls -/

public section

namespace QL

open MeasureTheory Metric
open Euclid (integerPoint)

variable {m Δ : ℕ} {S : Finset (Fin m → ℤ)} {A : Set (EuclideanSpace ℝ (Fin m))}

/-- The half-open cube of side `Δ` about the integer point `x`. -/
private def cube (Δ : ℕ) (x : Fin m → ℤ) : Set (EuclideanSpace ℝ (Fin m)) :=
  WithLp.ofLp ⁻¹' Set.univ.pi fun i => Set.Ico (x i - Δ / 2 : ℝ) (x i + Δ / 2)

private theorem volume_cube (x : Fin m → ℤ) : volume (cube Δ x) = ENNReal.ofReal ((Δ : ℝ) ^ m) := by
  rw [cube, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp [ENNReal.ofReal_pow]

private theorem norm_sub_le_of_mem_cube {x : Fin m → ℤ} {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ cube Δ x) :
    ‖z - integerPoint x‖ ≤ Δ / 2 * √m := by
  have coord_le (i) : |z i - x i| ≤ Δ / 2 := abs_le.2 ⟨by linarith [(hz i trivial).1], by linarith [(hz i trivial).2]⟩
  exact (PiLp.norm_le_sqrt_card_mul (by positivity) coord_le).trans_eq (by rw [Fintype.card_fin, mul_comm])

/-- The cubes of side `Δ` about points of `Δ ℤ^m` are disjoint: if those about the points of `S` lie in `A`, then
`|S| Δ^m ≤ vol A`. -/
theorem card_mul_le_volume (dvd : ∀ x ∈ S, ∀ i, (Δ : ℤ) ∣ x i)
    (subset : ∀ x ∈ S, closedBall (integerPoint x) (Δ / 2 * √m) ⊆ A) :
    ENNReal.ofReal (S.card * (Δ : ℝ) ^ m) ≤ volume A := by
  have disjoint : (S : Set (Fin m → ℤ)).PairwiseDisjoint (cube Δ) := fun x hx x' hx' ne =>
    Set.disjoint_left.2 fun z hz hz' => ne <| funext fun i => by
      have close : |(x i : ℝ) - x' i| < Δ := abs_lt.2
        ⟨by linarith [(hz i trivial).2, (hz' i trivial).1], by linarith [(hz i trivial).1, (hz' i trivial).2]⟩
      exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((dvd x hx i).sub (dvd x' hx' i)) (mod_cast close))
  refine le_trans (le_of_eq ?_) (measure_mono (s := ⋃ x ∈ S, cube Δ x) (Set.iUnion₂_subset fun x hx z hz =>
    subset x hx (mem_closedBall_iff_norm.2 (norm_sub_le_of_mem_cube hz))))
  rw [measure_biUnion_finset disjoint fun x _ =>
    (PiLp.volume_preserving_ofLp (Fin m)).measurable (.univ_pi fun _ => measurableSet_Ico)]
  simp [volume_cube, ENNReal.ofReal_mul]

/-- The cubes of side `Δ` about the points of `Δ ℤ^m` cover the space: if `S` contains the points near `A`, then
`vol A ≤ |S| Δ^m`. -/
theorem volume_le_card_mul (hΔ : 1 ≤ Δ)
    (near : ∀ z ∈ A, ∀ x : Fin m → ℤ, (∀ i, (Δ : ℤ) ∣ x i) → ‖z - integerPoint x‖ ≤ Δ / 2 * √m → x ∈ S) :
    volume A ≤ ENNReal.ofReal (S.card * (Δ : ℝ) ^ m) := by
  have pos : (0 : ℝ) < Δ := mod_cast hΔ
  refine (measure_mono (t := ⋃ x ∈ S, cube Δ x) fun z hz => ?_).trans
    ((measure_biUnion_finset_le ..).trans_eq (by simp [volume_cube, ENNReal.ofReal_mul]))
  have mem : z ∈ cube Δ fun i => Δ * ⌊z i / Δ + 1 / 2⌋ := fun i _ => by
    have lower := mul_le_mul_of_nonneg_left (Int.floor_le (z i / Δ + 1 / 2)) pos.le
    have upper := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (z i / Δ + 1 / 2)) pos
    rw [mul_add, mul_div_cancel₀ _ pos.ne'] at lower upper
    push_cast
    constructor <;> linarith
  exact Set.mem_biUnion (near z hz _ (fun i => dvd_mul_right ..) (norm_sub_le_of_mem_cube mem)) mem

/-- The unit cubes centered at integer points of norm at most `s` lie in a ball of radius `s + √m / 2`. -/
theorem card_le_ballVol {s : ℝ} (hs : 0 ≤ s) (hS : ∀ x ∈ S, ‖integerPoint x‖ ≤ s) :
    S.card ≤ (s + √m / 2) ^ m * ballVol m := by
  have cubes := card_mul_le_volume (Δ := 1) (A := closedBall 0 (s + √m / 2)) (by simp) fun x hx =>
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith [hS x hx])
  simpa [← measureReal_def, volume_real_closedBall _ (show 0 ≤ s + √m / 2 by positivity)] using
    (ENNReal.ofReal_le_iff_le_toReal measure_closedBall_lt_top.ne).1 cubes

open Euclid in
/-- The intersection of two balls contains an ellipsoid with one half-axis `b / 2` and all others `b`. -/
private theorem le_volume_inter (y : EuclideanSpace ℝ (Fin m)) {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (h : b ^ 2 + ‖y‖ ^ 2 / 2 ≤ r ^ 2) : b ^ m * ballVol m / 2 ≤ volume.real (closedBall 0 r ∩ closedBall y r) := by
  let Φ := stretch y (1 / 2)
  have det : 1 / 2 ≤ |Φ.det| := by
    obtain rfl | ne := eq_or_ne y 0
    exacts [by norm_num [Φ], (det_stretch ne _).ge.trans (le_abs_self _)]
  have norm_le (w) (hw : ‖w‖ ≤ b) (σ : ℝ) (hσ : σ ^ 2 = 1 / 4) : ‖σ • y + Φ w‖ ≤ r := by
    set s := inner ℝ y w / ‖y‖ ^ 2 / 2 with hs
    have along : inner ℝ y w = 2 * s * ‖y‖ ^ 2 := by by_cases zero : y = 0 <;> simp [hs, zero, field]
    have split : σ • y + Φ w = (σ - s) • y + w := by rw [stretch_apply, hs]; module
    have factor : (σ - s) ^ 2 + 4 * (σ - s) * s ≤ 1 / 2 := by nlinarith [sq_nonneg (σ - 3 * s)]
    have parallelogram : ‖σ • y + Φ w‖ ^ 2 ≤ ‖w‖ ^ 2 + ‖y‖ ^ 2 / 2 := by
      rw [split, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left, along]
      linarith [mul_le_mul_of_nonneg_right factor (sq_nonneg ‖y‖)]
    refine le_of_sq_le_sq (parallelogram.trans (le_trans ?_ h)) hr
    gcongr
  have subset : (fun z => (1 / 2 : ℝ) • y + z) '' (Φ '' closedBall 0 b) ⊆ closedBall 0 r ∩ closedBall y r := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    refine ⟨mem_closedBall_zero_iff.2 (norm_le w hw _ (by norm_num)), mem_closedBall_iff_norm.2 ?_⟩
    exact (congrArg norm (by module)).trans_le (norm_le w hw (-1 / 2) (by norm_num))
  calc b ^ m * ballVol m / 2 ≤ |Φ.det| * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin m)) b) := by
        rw [volume_real_closedBall _ hb, finrank_euclideanSpace_fin, div_eq_inv_mul, ← one_div]
        gcongr
    _ = volume.real ((fun z => (1 / 2 : ℝ) • y + z) '' (Φ '' closedBall 0 b)) := by
        rw [Set.image_add_left, measureReal_def _ (_ ⁻¹' _), measure_preimage_add, Measure.addHaar_image_linearMap,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), measureReal_def]
    _ ≤ _ := measureReal_mono subset (measure_ne_top_of_subset Set.inter_subset_left measure_closedBall_lt_top.ne)

/-- The integer points within `r + √m / 2` of `0` and of `y`. -/
theorem le_card_inter {y : EuclideanSpace ℝ (Fin m)} {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (h : b ^ 2 + ‖y‖ ^ 2 / 2 ≤ r ^ 2)
    (hS : ∀ x, ‖integerPoint x‖ ≤ r + √m / 2 → ‖integerPoint x - y‖ ≤ r + √m / 2 → x ∈ S) :
    b ^ m * ballVol m / 2 ≤ S.card := by
  have cubes := volume_le_card_mul (Δ := 1) (A := closedBall 0 r ∩ closedBall y r) le_rfl fun z hz x _ close => hS x
    (by linarith [norm_le_insert z (integerPoint x), mem_closedBall_zero_iff.1 hz.1])
    (by linarith [norm_sub_le_norm_sub_add_norm_sub (integerPoint x) z y, norm_sub_rev z (integerPoint x),
      mem_closedBall_iff_norm.1 hz.2])
  exact (le_volume_inter y hr hb h).trans (ENNReal.toReal_le_of_le_ofReal S.card.cast_nonneg (by simpa using cubes))

end QL

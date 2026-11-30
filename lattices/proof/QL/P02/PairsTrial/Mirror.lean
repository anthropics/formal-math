/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Probe.Walk
import QL.Num.Series.Harmonic
import QL.P02.Haar.Compare
import QL.P02.Background.Basic
import QL.Num.Logs.Basic
import QL.Prob.Measure.Bounded
import QL.Lattice.Euclid.Sub.Primitive
import QL.Lattice.Gauss.Tail.Basic

/-! # Paper 2, Section 15: passage to the dual lattice -/

public section

namespace QL.P02.Rand

open Euclid Real Matrix End
open scoped ENNReal Matrix.Norms.L2Operator

variable {n : ℕ} {H A : IMat n} {α : Type}

/-! ## The normalizing constant -/

/-- `λ₁(ℒ^*) ≥ 2^(-n)/S` -/
@[expose] def DualLong (H : IMat n) : Prop := 2⁻¹ ^ n / dilation n ≤ successiveMinimum (dual (latI H)) 1

/-- The nonzero vectors of `Λ^*` have norm at least `2^(-n)/S = 2^(7n)/s₁`. -/
theorem DualLong.le_norm (hH : H.det ≠ 0) (h : DualLong H) {Z : MS n} (hZ : Z ∈ dual (colLat (latI H))) (h0 : Z ≠ 0) :
    2 ^ (7 * n) / (sOne n : ℝ) ≤ ‖Z‖ := by
  have bound : 2 ^ (7 * n) / (sOne n : ℝ) = 2⁻¹ ^ n / dilation n := by logs [sOne_cast n]
  exact bound ▸ le_norm_of_mem_colLat (fun _ hw ne => h.trans (lam_one_le hw ne)) (dual_colLat (full_latI hH) ▸ hZ) h0

/-- `ρ_(1/s₁)(Λ^* ∖ 0) ≤ e^(-4^n)`, by the tail bound at `t = 2^(7n)/n`. -/
theorem DualLong.rhoSet_le (hn : 1 ≤ n) (hH : H.det ≠ 0) (h : DualLong H) :
    gaussianMass (sOne n : ℝ)⁻¹ ((dual (colLat (latI H)) : Set (MS n)) \ {0}) ≤ exp (-4 ^ n) := by
  have large : (2 : ℝ) ^ n ≤ 2 ^ (7 * n) / n := by logs
  refine gaussianMass_le_of_long hn (colLat_full (full_latI hH)).1.isLat_dual (by positivity) large fun Z hZ h0 => ?_
  rw [div_mul_cancel₀ _ (by positivity), ← div_eq_mul_inv]
  exact h.le_norm hH hZ h0

/-- `h(A) = h(Aᵀ)` -/
theorem pairWt_transpose (A : IMat n) : pairWt Aᵀ = pairWt A := by
  rw [pairWt, pairWt, gaussianWeight, gaussianWeight, ← norm_toMS_sub A, toMS, matR, map_intCast_map, ofMat_sub]

theorem pairWt_nonneg (hn : nZero ≤ n) (A : IMat n) : 0 ≤ pairWt A :=
  div_nonneg (by positivity) (mul_pos (mul_pos (Zn_pos n) (cW_pos (one_le_of_large hn))) (by positivity)).le

/-- `ρ_s₁(Λ - S² Id)` and `ρ_s₁(Λ)` lie in `[1 - e^(-4^n), 1 + e^(-4^n)] s₁^(n²)/m^n`. -/
theorem DualLong.rhoCoset_eq (hn : 1 ≤ n) (hH : IsHermiteForm H) (h : DualLong H) (c : MS n) :
    ∃ θ : ℝ, |θ| ≤ exp (-4 ^ n) ∧ rhoCoset (sOne n) (colLat (latI H)) c = (1 + θ) * (sOne n ^ n ^ 2 / H.det ^ n) := by
  have index : (0 : ℝ) < H.det := hH.det_cast_pos
  have main_pos : (0 : ℝ) < sOne n ^ n ^ 2 / H.det ^ n := by positivity
  obtain ⟨lower, upper⟩ :=
    rhoCoset_colLat_mem (full_latI hH.det_ne_zero) (by positivity) (h.rhoSet_le hn hH.det_ne_zero) c
  rw [covol_latI hH.det_ne_zero, abs_of_pos index] at lower upper
  refine ⟨rhoCoset (sOne n) (colLat (latI H)) c / (sOne n ^ n ^ 2 / H.det ^ n) - 1, abs_sub_le_iff.2 ⟨?_, ?_⟩, ?_⟩
  · linarith [(div_le_iff₀' main_pos).2 upper]
  · linarith [(le_div_iff₀' main_pos).2 lower]
  · rw [add_sub_cancel, div_mul_cancel₀ _ main_pos.ne']

private theorem pairLaw_real (x : IMat n × IMat n) :
    (pairLaw n).real x = (WnZ n).real x.1 * (rowsLaw x.1).real x.2 := by
  simp only [pairLaw, PMF.real, PMF.bind_map_prod_apply _ _ x.1 x.2, ENNReal.toReal_mul]

/-- `h(A)` in terms of `𝒟_ℒ(A)`. -/
theorem DualLong.pairWt_eq (hn : nZero ≤ n) (hH : IsHermiteForm H) (h : DualLong H) :
    ∃ θ : ℝ, |θ| ≤ exp (-4 ^ n) ∧ ∀ A, RowsIn (latI H) A →
      pairWt A = (1 + θ) * ((H.det : ℝ)⁻¹ ^ n / (Zn n * cW n)) * (rowsLaw H).real A := by
  obtain ⟨θ, hθ, mass⟩ := h.rhoCoset_eq (one_le_of_large hn) hH (-ofMat ((dilation n ^ 2 : ℝ) • 1))
  have factor_pos : 0 < 1 + θ := by linarith [neg_le_of_abs_le hθ, exp_neg_four_pow_le hn]
  refine ⟨θ, hθ, fun A hA => ?_⟩
  rw [rowsLaw_real hH.det_ne_zero, ite_eq_left hA, mass, pairWt, inv_pow]
  generalize Zn n * cW n = Z at *
  field_simp

/-- PAPER. P02 (15.1), for `ℒ` with the Hermite normal form `H` and the index `m = det H`. -/
theorem pairLaw_eq (hn : nZero ≤ n) (hH : IsHermiteForm H) (long : 2⁻¹ ^ n / dilation n ≤
    successiveMinimum (dual (latI H)) 1) :
    ∃ θ : ℝ, |θ| ≤ exp (-4 ^ n) ∧ ∀ A, RowsIn (latI H) A →
      (pairLaw n).real (H, A) = tent (H.det / dilation n ^ n) / (1 + θ) * pairWt A ∧ pairWt A = pairWt Aᵀ := by
  obtain ⟨θ, hθ, weight⟩ := DualLong.pairWt_eq hn hH long
  have factor_pos : 0 < 1 + θ := by linarith [neg_le_of_abs_le hθ, exp_neg_four_pow_le hn]
  refine ⟨θ, hθ, fun A hA => ⟨?_, (pairWt_transpose A).symm⟩⟩
  rw [pairLaw_real, WnZ_real_of_isHermite (one_le_of_large hn) hH, weight A hA]
  generalize Zn n * cW n = Z at *
  field_simp

section
variable (hn : nZero ≤ n) (hH : IsHermiteForm H) (h : DualLong H)
include hn hH h

/-- The sum of `h(A)` over `A ∈ Λ` is at most `1.01 m^(-n) / (Z_n c_𝒲)`. -/
theorem DualLong.tsum_pairWt_le : ∑' A : {A // RowsIn (latI H) A}, ENNReal.ofReal (pairWt A.1) ≤
    .ofReal (1.01 * (H.det : ℝ)⁻¹ ^ n / (Zn n * cW n)) := by
  obtain ⟨θ, hθ, weight⟩ := h.pairWt_eq hn hH
  have const := cW_pos (one_le_of_large hn)
  have factor_le : 1 + θ ≤ 1.01 := by linarith [le_of_abs_le hθ, exp_neg_four_pow_le hn]
  have term (A : {A // RowsIn (latI H) A}) :
      ENNReal.ofReal (pairWt A.1) ≤ .ofReal (1.01 * (H.det : ℝ)⁻¹ ^ n / (Zn n * cW n)) * rowsLaw H A := by
    rw [weight A A.2, ← ENNReal.ofReal_toReal ((rowsLaw H).apply_ne_top A), ← ENNReal.ofReal_mul (by positivity),
      mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by gcongr) ENNReal.toReal_nonneg)
  have total : ∑' A : {A // RowsIn (latI H) A}, rowsLaw H A ≤ 1 :=
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans_eq (PMF.tsum_coe _)
  grw [ENNReal.tsum_le_tsum term, ENNReal.tsum_mul_left, total, mul_one]

/-- As `t₀ S² = 2^n s₁`, the probability of `χ(A) = 0` under `𝒟_ℒ` is at most `e^(-3^n)`. -/
theorem DualLong.pr_far : (rowsLaw H).prob {A | ¬NearS A} ≤ exp (-3 ^ n) := by
  have large : (1000 : ℝ) ≤ n := large_real hn
  obtain ⟨lattice, rank, -⟩ := colLat_full (full_ratLat (det_ratM_ne hH.det_ne_zero))
  have two : (2 : ℝ) ≤ 2 ^ n / n := by logs
  have tail : tailFn (2 ^ n / n) ^ n ^ 2 ≤ exp (-(2 * 4 ^ n)) := by
    grw [tailFn_le_exp two, ← exp_nat_mul, div_pow, ← four_pow_eq]
    exact le_of_eq (congrArg exp (by push_cast; field_simp))
  have far := gaussianWeight_tail lattice (s := sOne n) (by positivity) rank.le (t := 2 ^ n / n)
    (by linarith [inv_sqrt_two_pi_lt]) (-ofMat ((dilation n ^ 2 : ℝ) • 1))
  grw [Nat.cast_pow, sqrt_sq n.cast_nonneg, div_mul_cancel₀ _ (by linarith), tail] at far
  have masses : gaussianMass (sOne n) (colLat (Common.latticeOf (ratM H)) : Set (MS n)) ≤
      2 * rhoCoset (sOne n) (colLat (Common.latticeOf (ratM H))) (-ofMat ((dilation n ^ 2 : ℝ) • 1)) := by
    obtain ⟨θ, hθ, shifted⟩ := h.rhoCoset_eq (one_le_of_large hn) hH (-ofMat ((dilation n ^ 2 : ℝ) • 1))
    obtain ⟨θ₀, hθ₀, centered⟩ := h.rhoCoset_eq (one_le_of_large hn) hH 0
    have index : (0 : ℝ) < H.det := hH.det_cast_pos
    rw [lat_ratM, shifted, ← rhoCoset_zero, centered, ← mul_assoc]
    gcongr
    linarith [neg_le_of_abs_le hθ, le_of_abs_le hθ₀, exp_neg_four_pow_le hn]
  have rare : (colsLaw (ratM H) (sOne n) ((dilation n ^ 2 : ℝ) • 1)).prob
      {U | 2 ^ n * sOne n ≤ ‖toMS U - ofMat ((dilation n ^ 2 : ℝ) • 1)‖} ≤ 2 * exp (-(2 * 4 ^ n)) := by
    have law := pr_cosetLaw lattice (s := sOne n) (by positivity) (-ofMat ((dilation n ^ 2 : ℝ) • 1))
      {Z | 2 ^ n * sOne n ≤ ‖Z‖}
    rw [← colsLaw_map (det_ratM_ne hH.det_ne_zero) (by positivity), PMF.pr_map] at law
    refine law.trans_le (div_le_of_le_mul₀ (rhoCoset_pos lattice (by positivity) _).le (by positivity) ?_)
    grw [far, masses]
    exact le_of_eq (by ring)
  have error : 2 * exp (-(2 * 4 ^ n)) ≤ exp (-3 ^ n) := by logs [(3 : ℝ) ^ n ≤ 4 ^ n, (1 : ℝ) ≤ 4 ^ n]
  grw [pr_rowsLaw, ← error, ← rare]
  refine PMF.pr_mono _ ?_
  rintro _ ⟨A, hA, rfl⟩
  rw [Set.mem_ofPred_eq, nearS_iff, tZero_mul, not_le, ← norm_ofMat, ← norm_toMS_sub] at hA
  exact hA.le

end

/-! ## A good pair and its image -/

/-- `(ℒ, A) ↦ (A ℒ^*, Aᵀ)` is an involution. -/
theorem flip_flip (hn : 1 ≤ n) (hH : IsHermiteForm H) (hA : A.det ≠ 0) (rows : RowsIn (latI H) A) :
    flip (flip H A) Aᵀ = H := by
  have once : IsFlip H A := flip_spec hH.det_ne_zero hA rows hn
  have twice : IsFlip (flip H A) Aᵀ := flip_spec once.hermite.det_ne_zero (by rwa [det_transpose]) once.rows hn
  exact twice.hermite.unique hH (twice.lat_eq.trans once.img_dual)

theorem dualLong_of_le (hn : nZero ≤ n) (h : √n / (20 * dilation n) ≤ successiveMinimum (dual (latI H)) 1) :
    DualLong H :=
  calc 2⁻¹ ^ n / dilation n ≤ √n / (20 * dilation n) := by logs [large_real hn]
    _ ≤ _ := h

theorem Typical.dualLong (hn : nZero ≤ n) (h : Typical H) : DualLong H :=
  dualLong_of_le hn (le_trans (by gcongr; norm_num) h.le_lam_dual)

/-- `ℒ` is typical and `χ(A) = 1`. -/
structure GoodPair (H A : IMat n) : Prop where
  typical : Typical H
  near : NearS A
  rows : RowsIn (latI H) A

namespace GoodPair

variable (hn : nZero ≤ n) (h : GoodPair H A)
include hn h

theorem isFlip : IsFlip H A := flip_spec h.typical.hnf.det_ne_zero (h.near.det_ne hn) h.rows (one_le_of_large hn)

/-- `λ₁(ℒ'^*) ≥ λ₁(ℒ)/‖A‖ ≥ √n/(20 S)` -/
theorem le_lam_flip : √n / (20 * dilation n) ≤ successiveMinimum (dual (latI (flip H A))) 1 := by
  have S_pos : (0 : ℝ) < dilation n := by positivity
  have full : IsFullRankLattice (dual (latI (flip H A))) := (full_latI (h.isFlip hn).hermite.det_ne_zero).dual
  refine (le_lam_one_iff full.isLattice (full.ne_bot_fin (one_le_of_large hn))).2 fun w hw h0 => ?_
  have mem : lin (realM Aᵀ) w ∈ latI H := (h.isFlip hn).img_dual ▸ ⟨_, hw, rfl⟩
  have unit : IsUnit (realM Aᵀ).det := (det_realM_ne (det_transpose A ▸ (h.near.det_ne hn))).isUnit
  have norm_le : ‖realM Aᵀ‖ ≤ (1 + tZero n) * dilation n ^ 2 :=
    (l2_opNorm_transpose (realM A)).trans_le (h.near.norms hn).norm_le
  have lattice : IsFullRankLattice (latI H) := full_latI h.typical.hnf.det_ne_zero
  have image : successiveMinimum (latI H) 1 ≤ ‖realM Aᵀ‖ * ‖w‖ :=
    (lam_one_le mem ((map_ne_zero_iff _ (lin_injective unit)).2 h0)).trans (norm_lin_le ..)
  have norm_pos : 0 < ‖realM Aᵀ‖ := (pos_iff_pos_of_mul_pos
    ((lam_one_pos lattice.isLattice (lattice.ne_bot_fin (one_le_of_large hn))).trans_le image)).2 (norm_pos_iff.2 h0)
  calc √n / (20 * dilation n) = dilation n * √n / 10 / (2 * dilation n ^ 2) := by field
    _ ≤ successiveMinimum (latI H) 1 / ‖realM Aᵀ‖ := by
        gcongr
        · exact h.typical.le_lam
        · exact norm_le.trans (by gcongr; linarith [tZero_le hn])
    _ ≤ ‖w‖ := div_le_of_le_mul₀ norm_pos.le (norm_nonneg _) (image.trans_eq (mul_comm ..))

/-- `|ω(m'/S^n) - ω(m/S^n)| ≤ 2 n t₀` -/
theorem abs_tent_sub_le : |tent (H.det / dilation n ^ n) - tent ((flip H A).det / dilation n ^ n)| ≤
    2 * n * tZero n := by
  have norms : NearNorms A := h.near.norms hn
  have hA : A.det ≠ 0 := norms.det_ne
  have index : (0 : ℝ) < H.det := h.typical.hnf.det_cast_pos
  have ratio : ((flip H A).det : ℝ) / dilation n ^ n =
      |(A.det : ℝ)| / (dilation n ^ 2) ^ n * (H.det / dilation n ^ n : ℝ)⁻¹ := by
    rw [← (h.isFlip hn).det_mul_det, abs_of_pos index, ← pow_mul,
      mul_comm 2 n, pow_mul]
    field_simp
  have log_le : |logb 2 (|(A.det : ℝ)| / (dilation n ^ 2) ^ n)| ≤ 2 * n * tZero n :=
    abs_logb_le (by positivity) (by linarith [tZero_le hn]) norms.le_det norms.det_le
  grw [abs_sub_comm, ratio, ← tent_inv (H.det / dilation n ^ n), abs_tent_mul_sub_le (by positivity) (by positivity),
    log_le]

/-- `|Q(x) - Q(x^∨)| ≤ 3 n t₀ h(A)` -/
theorem abs_sub_flip_le :
    |(pairLaw n).real (H, A) - (pairLaw n).real (flip H A, Aᵀ)| ≤ 3 * n * tZero n * pairWt A := by
  obtain ⟨θ, hθ, weight⟩ := pairLaw_eq hn h.typical.hnf (h.typical.dualLong hn)
  obtain ⟨θ', hθ', weight'⟩ := pairLaw_eq hn (h.isFlip hn).hermite (dualLong_of_le hn (h.le_lam_flip hn))
  have small : exp (-4 ^ n) ≤ tZero n :=
    tZero_cast n ▸ exp_neg_le_half_pow (by logs [large_real hn])
  have normalized {τ θ : ℝ} (hθ : |θ| ≤ exp (-4 ^ n)) : |tent τ / (1 + θ) - tent τ| ≤ 2 * tZero n := by
    have half : 1 / 2 ≤ 1 + θ := by linarith [neg_le_of_abs_le hθ, exp_neg_four_pow_le hn]
    rw [show tent τ / (1 + θ) - tent τ = -(tent τ * θ / (1 + θ)) by field_simp; ring, abs_neg, abs_div, abs_mul,
      abs_of_nonneg (tent_mem τ).1, abs_of_pos (a := 1 + θ) (by linarith)]
    grw [(tent_mem τ).2, hθ, small, ← half]
    exact le_of_eq (by ring)
  have four : 4 * tZero n ≤ (n : ℝ) * tZero n := by gcongr; linarith [large_real hn]
  rw [(weight A h.rows).1, (weight' _ (h.isFlip hn).rows).1, ← (weight A h.rows).2, ← sub_mul, abs_mul,
    abs_of_nonneg (pairWt_nonneg hn A)]
  refine mul_le_mul_of_nonneg_right ?_ (pairWt_nonneg hn A)
  grw [abs_sub_le _ (tent (H.det / dilation n ^ n)), abs_sub_le (tent _) (tent ((flip H A).det / dilation n ^ n)),
    normalized hθ, h.abs_tent_sub_le hn, abs_sub_comm, normalized hθ']
  linarith

end GoodPair

/-! ## Sums over the good pairs -/

/-- A sum of `1/d` over the integers in an interval `(ξ, 4 ξ)` is at most `1 + ln 4`. -/
private theorem tsum_inv_le {ξ : ℝ} (hξ : 0 < ξ) :
    ∑' d : ℕ, (if (d + 1 : ℝ) ∈ Set.Ioo ξ (4 * ξ) then 1 else 0 : ℝ≥0∞) / (d + 1 : ℕ) ≤ .ofReal (1 + log 4) := by
  set a := ⌊ξ⌋₊
  rw [tsum_eq_sum (s := Finset.Ico a (a + 1 + 3 * (a + 1))) fun d hd => ?_]
  · refine le_trans (b := .ofReal (∑ d ∈ Finset.Ico a (a + 1 + 3 * (a + 1)), 1 / (d + 1 : ℝ)))
      ?_ (ENNReal.ofReal_le_ofReal ?_)
    · rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
      refine Finset.sum_le_sum fun d _ => ?_
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ← Nat.cast_succ, ENNReal.ofReal_natCast]
      gcongr
      split_ifs <;> simp
    · rw [Finset.sum_eq_sum_Ico_succ_bot (a.lt_succ_self.trans_le (Nat.le_add_right ..))]
      have rest := sum_one_div_le_log (c := a + 1) (by positivity) (3 * (a + 1))
      rw [show ((a : ℝ) + 1 + (3 * (a + 1) : ℕ)) / (a + 1) = 4 by push_cast; field_simp; ring] at rest
      refine add_le_add (div_le_one_of_le₀ (by linarith [a.cast_nonneg (α := ℝ)]) (by positivity))
        (le_of_eq_of_le ?_ rest)
      simp [Finset.sum_Ico_eq_sum_range, add_right_comm]
  · rw [ite_eq_right, ENNReal.zero_div]
    rintro ⟨above, below⟩
    have lower : a < d + 1 := (Nat.floor_lt hξ.le).2 (mod_cast above)
    have upper : d + 1 < 4 * (a + 1) := by
      have : (d + 1 : ℝ) < 4 * (a + 1) := by linarith [Nat.lt_floor_add_one ξ]
      exact_mod_cast this
    exact hd (Finset.mem_Ico.2 ⟨by omega, by omega⟩)

/-- The case `ξ = T / (2 D)`. -/
private theorem tsum_inv_le_of_range {T : ℕ} (hT : 0 < T) (D : ℕ) :
    ∑' d : ℕ, (if T < 2 * ((d + 1) * D) ∧ (d + 1) * D < 2 * T then 1 else 0 : ℝ≥0∞) / (d + 1 : ℕ) ≤
      .ofReal (1 + log 4) := by
  obtain rfl | hD := D.eq_zero_or_pos
  · simp
  refine le_trans (ENNReal.tsum_le_tsum fun d => ?_) (tsum_inv_le (ξ := T / (2 * D)) (by positivity))
  gcongr
  split_ifs with range outside
  · rfl
  · have above : (T : ℝ) < 2 * ((d + 1) * D) := mod_cast range.1
    have below : ((d + 1) * D : ℝ) < 2 * T := mod_cast range.2
    refine (outside ⟨(div_lt_iff₀ (by positivity)).2 (by linarith), ?_⟩).elim
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    linarith
  all_goals exact zero_le

/-- The sum of `m^(-n)/Z_n` over sublattices with index `m` in `(S^n/2, 2 S^n)` is at most `1 + ln 4`. -/
theorem tsum_range_le (hn : 1 ≤ n) {X : Set (IMat n)} (hX : ∀ H ∈ X, IsHermiteForm H ∧ InRange H) :
    ∑' H : X, ENNReal.ofReal ((H.1.det : ℝ)⁻¹ ^ n / Zn n) ≤ .ofReal (1 + log 4) := by
  have law := tsum_index hn fun m => if dilation n ^ n < 2 * m ∧ m < 2 * dilation n ^ n then 1 else 0
  rw [← latM_one, tsum_subs (by simp) fun _ m => (m : ENNReal)⁻¹ ^ n *
    if dilation n ^ n < 2 * m ∧ m < 2 * dilation n ^ n then 1 else 0] at law
  refine le_trans ?_ (law.trans_le ?_)
  · rw [← ENNReal.tsum_mul_left]
    refine le_trans (ENNReal.tsum_le_tsum fun H => le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun H : X => (⟨H.1, (hX _ H.2).1⟩ : {H : IMat n // IsHermiteForm H}))
        (fun a b e => Subtype.ext (congrArg (·.1) e)) _)
    obtain ⟨hermite, above, below⟩ := hX _ H.2
    obtain ⟨m, index⟩ := Int.eq_ofNat_of_zero_le hermite.det_pos.le
    have pos : (0 : ℝ) < m := by simpa [index] using hermite.det_pos
    simp only [index, Int.natAbs_natCast] at above below ⊢
    rw [ite_eq_left ⟨mod_cast above, mod_cast below⟩, mul_one, ENNReal.ofReal_div_of_pos (Zn_pos n), Int.cast_natCast,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos pos, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]
  · refine (ENNReal.tsum_le_tsum fun z => mul_le_mul_right (tsum_inv_le_of_range (by positivity) _) _).trans_eq ?_
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The good pairs. -/
private def goodPairs (n : ℕ) : Set (IMat n × IMat n) := {x | GoodPair x.1 x.2}

/-- The sum of `h(A)` over the good pairs is at most `4`. -/
private theorem tsum_pairWt_le (hn : nZero ≤ n) : ∑' x : goodPairs n, ENNReal.ofReal (pairWt x.1.2) ≤ 4 := by
  have inner (H : {H : IMat n | Typical H}) : ∑' A : {A // RowsIn (latI H.1) A}, ENNReal.ofReal (pairWt A.1) ≤
      .ofReal 1.6 * .ofReal ((H.1.det : ℝ)⁻¹ ^ n / Zn n) := by
    have index : (0 : ℝ) < H.1.det := H.2.hnf.det_cast_pos
    grw [(H.2.dualLong hn).tsum_pairWt_le hn H.2.hnf, ← ENNReal.ofReal_mul (by norm_num), ← (cW_mem hn).2.1]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm (Zn n), mul_div_mul_comm]
    gcongr
    norm_num
  let split (x : goodPairs n) : Σ H : {H : IMat n | Typical H}, {A // RowsIn (latI H.1) A} :=
    ⟨⟨x.1.1, x.2.typical⟩, x.1.2, x.2.rows⟩
  have inj : split.Injective := fun a b e => Subtype.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e))
  calc ∑' x : goodPairs n, ENNReal.ofReal (pairWt x.1.2)
      ≤ ∑' x : Σ H : {H : IMat n | Typical H}, {A // RowsIn (latI H.1) A}, .ofReal (pairWt x.2.1) :=
        ENNReal.tsum_comp_le_tsum_of_injective inj fun x => .ofReal (pairWt x.2.1)
    _ ≤ .ofReal 1.6 * ∑' H : {H : IMat n | Typical H}, ENNReal.ofReal ((H.1.det : ℝ)⁻¹ ^ n / Zn n) := by
        grw [ENNReal.tsum_sigma', ENNReal.tsum_le_tsum inner, ENNReal.tsum_mul_left]
    _ ≤ .ofReal 1.6 * .ofReal (1 + log 4) := by grw [tsum_range_le (one_le_of_large hn) fun H h => ⟨h.hnf, h.range⟩]
    _ ≤ 4 := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat]
        exact ENNReal.ofReal_le_ofReal (by interval)

/-! ## A change of variables -/

/-- The last step in the proof of Lemma 15.1 (b). -/
private theorem change {β : Type} (Q : PMF β) {G : Set β} {ι : β → β} (inj : G.InjOn ι) {p : β → ℝ}
    (hp : ∀ y, p y ∈ Set.Icc 0 1) {e : ℝ} (he : 0 ≤ e)
    (le : ∑' x : G, ENNReal.ofReal |Q.real x - Q.real (ι x)| ≤ .ofReal e) :
    Q.expectation p - (1 - Q.prob G) - 2 * e ≤ ∑' x : G, Q.real x * p (ι x) := by
  have inj' : Function.Injective fun x : G => ι x := inj.injective
  have mass : Summable fun x : G => Q.real x := Q.summable_real.subtype G
  have mass' : Summable fun x : G => Q.real (ι x) := Q.summable_real.comp_injective inj'
  have diff : Summable fun x : G => |Q.real x - Q.real (ι x)| := (mass.sub mass').abs
  have mean : Q.HasEx p := by bdd
  have mean' : Summable fun x : G => Q.real (ι x) * p (ι x) := mean.comp_injective inj'
  have moved : Summable fun x : G => Q.real x * p (ι x) := (show Q.HasEx fun x => p (ι x) by bdd).subtype G
  have rest : Q.HasEx fun y => 1 - p y := by bdd
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) diff, ENNReal.ofReal_le_ofReal_iff he] at le
  have swapped : ∑' x : G, Q.real (ι x) * p (ι x) ≤ ∑' x : G, Q.real x * p (ι x) + ∑' x : G,
      |Q.real x - Q.real (ι x)| := by
    rw [← moved.tsum_add diff]
    refine mean'.tsum_le_tsum (fun x => ?_) (moved.add diff)
    grw [← sub_le_iff_le_add', ← sub_mul, le_abs_self (_ - _), (hp _).2, mul_one, abs_sub_comm]
    exact (hp _).1
  have outside : ∑' x : G, Q.real (ι x) * (1 - p (ι x)) ≤ Q.expectation fun y => 1 - p y :=
    (rest.comp_injective inj').tsum_le_tsum_of_inj _ inj'
      (fun y _ => mul_nonneg (Q.real_nonneg y) (sub_nonneg.2 (hp y).2)) (fun _ => le_rfl) rest
  have images : Q.prob G ≤ ∑' x : G, Q.real (ι x) + ∑' x : G, |Q.real x - Q.real (ι x)| := by
    rw [← mass'.tsum_add diff, Q.pr_eq_tsum, ← tsum_subtype]
    exact mass.tsum_le_tsum (fun x => sub_le_iff_le_add'.1 (le_abs_self _)) (mass'.add diff)
  simp only [mul_sub, mul_one, mass'.tsum_sub mean'] at outside
  rw [PMF.HasEx.ex_sub, PMF.ex_const] at outside
  calc Q.expectation p - (1 - Q.prob G) - 2 * e ≤ Q.expectation p - (1 - ∑' x : G, Q.real (ι x)) - e := by linarith
    _ ≤ ∑' x : G, Q.real (ι x) * p (ι x) - e := by linarith
    _ ≤ ∑' x : G, Q.real x * p (ι x) := by linarith

private theorem pairLaw_ex {f : IMat n × IMat n → ℝ} (hf : PMF.Bdd f) :
    (pairLaw n).expectation f = (WnZ n).expectation fun H => (rowsLaw H).expectation fun A => f (H, A) := by
  simp only [pairLaw, hf.hasEx.ex_bind, PMF.ex_map_eq]

/-- The sum of `|Q(x) - Q(x^∨)|` over the good pairs is at most `12 n t₀`. -/
private theorem tsum_abs_sub_le (hn : nZero ≤ n) : ∑' x : goodPairs n,
    ENNReal.ofReal |(pairLaw n).real x - (pairLaw n).real (flip x.1.1 x.1.2, x.1.2ᵀ)| ≤ .ofReal (12 * n * tZero n) := by
  have term (x : goodPairs n) : ENNReal.ofReal |(pairLaw n).real x - (pairLaw n).real (flip x.1.1 x.1.2, x.1.2ᵀ)| ≤
      .ofReal (3 * n * tZero n) * .ofReal (pairWt x.1.2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (x.2.abs_sub_flip_le hn)
  grw [ENNReal.tsum_le_tsum term, ENNReal.tsum_mul_left, tsum_pairWt_le hn, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (congrArg _ (by ring))

/-- `∑ Q(x) ≥ 𝒲_n(𝒯_n) - e^(-3^n)`, the sum over the good pairs. -/
private theorem le_pr_goodPairs (hn : nZero ≤ n) :
    (WnZ n).prob {H | Typical H} - exp (-3 ^ n) ≤ (pairLaw n).prob (goodPairs n) := by
  refine PMF.le_pr_bind _ _ (by positivity) fun H (h : Typical H) => ?_
  grw [PMF.pr_map, ← (h.dualLong hn).pr_far hn h.hnf, ← PMF.pr_compl]
  exact PMF.pr_le_of_support fun A hA near => ⟨h, not_not.1 near, (mem_support_rowsLaw h.hnf.det_ne_zero).1 hA⟩

private theorem numbers_le (hn : nZero ≤ n) :
    2 ^ (-1.2 * n : ℝ) + exp (-3 ^ n) + 2 * (12 * n * tZero n) ≤ (2 : ℝ) ^ (-1.1 * n : ℝ) := by
  grw [tZero_cast, exp_neg_three_pow_le hn]
  logs [large_real hn]

open Classical in
/-- The change of variables, for a function `p` of the Hermite normal forms. -/
private theorem le_tsum_flip (hn : nZero ≤ n) {p : IMat n → ℝ} (hp : ∀ H, p H ∈ Set.Icc 0 1) :
    (WnZ n).expectation p - 2 ^ (-1.1 * n : ℝ) ≤
      ∑' H : {H : IMat n | Typical H},
        (WnZ n).real H * (rowsLaw H).expectation fun A => if NearS A then p (flip H A) else 0 := by
  have bdd : PMF.Bdd p := .of_mem_Icc hp
  have involution : (goodPairs n).InjOn fun x => (flip x.1 x.2, x.2ᵀ) :=
    Set.LeftInvOn.injOn (f₁' := fun x => (flip x.1 x.2, x.2ᵀ)) fun x hx =>
      Prod.ext (flip_flip (one_le_of_large hn) hx.typical.hnf (hx.near.det_ne hn) hx.rows) rfl
  have all : ((pairLaw n).expectation fun y => p y.1) = (WnZ n).expectation p := by
    simp only [pairLaw_ex (bdd.comp _), PMF.ex_const]
  have good : ∑' x : goodPairs n, (pairLaw n).real x * p (flip x.1.1 x.1.2) = ∑' H : {H : IMat n | Typical H},
      (WnZ n).real H * (rowsLaw H).expectation fun A => if NearS A then p (flip H A) else 0 := by
    rw [(pairLaw n).tsum_subtype_mul _ fun x => p (flip x.1 x.2), pairLaw_ex ((bdd.comp _).indicator _),
      (WnZ n).tsum_subtype_mul _ fun H => (rowsLaw H).expectation fun A => if NearS A then p (flip H A) else 0]
    refine PMF.ex_congr fun H _ => ?_
    by_cases h : Typical H
    · rw [Set.indicator_of_mem (s := {H | Typical H}) h]
      refine PMF.ex_congr fun A hA => ?_
      have rows : RowsIn (latI H) A := (mem_support_rowsLaw h.hnf.det_ne_zero).1 hA
      exact if_congr ⟨(·.near), fun near => ⟨h, near, rows⟩⟩ rfl rfl
    · have none (A) : (H, A) ∉ goodPairs n := fun good => h good.typical
      simp [none, h]
  have changed := change (pairLaw n) involution (fun y => hp y.1) (by positivity) (tsum_abs_sub_le hn)
  rw [all, good] at changed
  linarith [numbers_le hn, le_pr_typical hn, le_pr_goodPairs hn]

open Classical in
/-- PAPER. P02 Lemma 15.1 (b); the lattices that `𝒲_n` draws are given by their Hermite normal forms, and `χ(A) = 1` is
`NearS A`. -/
theorem le_tsum_dualImage (hn : nZero ≤ n) {p : Submodule ℤ (Vec (Fin n)) → ℝ}
    (hp : ∀ L : Subs (integerLattice (Fin n)), p L ∈ Set.Icc 0 1) :
    (WnZ n).expectation (fun H' => p (latI H')) - 2 ^ (-1.1 * n : ℝ) ≤ ∑' H : {H : IMat n | Typical H},
      (WnZ n).real H * (rowsLaw H).expectation fun A => if NearS A then p (dualImage A (latI H.1)) else 0 := by
  have mem (H : IMat n) : (if IsHermiteForm H then p (latI H) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    split_ifs with hermite
    · obtain ⟨L, hL⟩ := exists_subs_latI hermite.det_ne_zero
      exact hL ▸ hp L
    · simp
  refine le_of_eq_of_le (congrArg (· - _) (PMF.ex_congr fun H hH => ?_)) ((le_tsum_flip hn mem).trans_eq
    (tsum_congr fun H => congrArg _ (PMF.ex_congr fun A hA => ite_congr rfl (fun near => ?_) fun _ => rfl)))
  · exact (ite_eq_left ((mem_support_WnZ (one_le_of_large hn)).1 hH).1).symm
  · have flips := GoodPair.isFlip hn ⟨H.2, near, (mem_support_rowsLaw H.2.hnf.det_ne_zero).1 hA⟩
    rw [ite_eq_left flips.hermite, flips.lat_eq]

/-- PAPER. P02, after Lemma 15.1: part (b) for the indicator function of a set `𝒳` of sublattices. -/
theorem le_pr_dualImage (hn : nZero ≤ n) (X : Set (Submodule ℤ (Vec (Fin n)))) :
    (WnZ n).prob {H | latI H ∈ X} - 2 ^ (-1.1 * n : ℝ) ≤
      (pairLaw n).prob {x | Typical x.1 ∧ NearS x.2 ∧ dualImage x.2 (latI x.1) ∈ X} := by
  have bound := le_tsum_dualImage hn fun L => X.indicator_one_mem_Icc L.1
  rw [(WnZ n).tsum_subtype_mul _ fun H => (rowsLaw H).expectation fun A =>
    if NearS A then X.indicator 1 (dualImage A (latI H)) else 0] at bound
  refine le_of_eq_of_le (congrArg (· - _) (PMF.ex_indicator_one ..).symm) (bound.trans_eq ?_)
  rw [pairLaw, PMF.pr_bind]
  refine PMF.ex_congr fun H _ => ?_
  rw [PMF.pr_map, ← PMF.ex_indicator_one]
  by_cases h : Typical H
  · rw [Set.indicator_of_mem (s := {H | Typical H}) h]
    exact PMF.ex_congr fun A _ => by by_cases NearS A <;> by_cases dualImage A (latI H) ∈ X <;> simp [*]
  · simp [h]

/-- PAPER. P02 Section 12.2: if `ℒ` is drawn from `𝒲_n` and `A` from `𝒟_ℒ`, the distribution of `A ℒ^*` is close to
`𝒲_n`. -/
theorem tv_dualImage_le (hn : nZero ≤ n) :
    ((WnZ n).map latI).totalVariation ((pairLaw n).map fun x => dualImage x.2 (latI x.1)) ≤ 2 ^ (-1.1 * n : ℝ) :=
  PMF.tv_le_of_pr _ _ fun X => by
    rw [PMF.pr_map, PMF.pr_map]
    exact sub_le_iff_le_add.1 ((le_pr_dualImage hn X).trans (PMF.pr_mono _ fun _ h => h.2.2))

/-- PAPER. P02 Corollary 15.3 (a); `ask` is the oracle `𝒜`, the lattices that `𝒲_n` draws are given by their Hermite
normal forms, and the probabilities are `p(ℒ')` and `p^∨(ℒ)`. -/
theorem le_tsum_mirror (hn : nZero ≤ n) (ask : IMat n → PMF α) (X : Submodule ℤ (Vec (Fin n)) → Set α) :
    (WnZ n).expectation (fun H' => (ask H').prob (X (latI H'))) - 2 ^ (-1.1 * n : ℝ) ≤
      ∑' H : {H : IMat n | Typical H}, (WnZ n).real H *
        (mirror (exact n) ask H).prob {o | ∃ A H' a, o = some (A, H', a) ∧ a ∈ X (dualImage A (latI H.1))} := by
  classical
  let p (L : Submodule ℤ (Vec (Fin n))) : ℝ :=
    if h : ∃ H', IsHermiteForm H' ∧ latI H' = L then (ask h.choose).prob (X L) else 0
  have value {H'} (hermite : IsHermiteForm H') : p (latI H') = (ask H').prob (X (latI H')) := by
    have h : ∃ H'', IsHermiteForm H'' ∧ latI H'' = latI H' := ⟨H', hermite, rfl⟩
    rw [show p (latI H') = _ from dite_eq_left h, h.choose_spec.1.unique hermite h.choose_spec.2]
  have mem (L : Subs (integerLattice (Fin n))) : p L ∈ Set.Icc 0 1 := by
    unfold p
    split_ifs
    exacts [⟨PMF.pr_nonneg .., PMF.pr_le_one ..⟩, ⟨le_rfl, zero_le_one⟩]
  refine le_of_eq_of_le (congrArg (· - _) (PMF.ex_congr fun H hH =>
    (value ((mem_support_WnZ (one_le_of_large hn)).1 hH).1).symm))
    ((le_tsum_dualImage hn mem).trans_eq (tsum_congr fun H => congrArg _ ?_))
  rw [mirror_exact H.2.hnf.det_ne_zero, PMF.pr_bind]
  refine PMF.ex_congr fun A hA => ?_
  split_ifs with near
  · have flips := GoodPair.isFlip hn ⟨H.2, near, (mem_support_rowsLaw H.2.hnf.det_ne_zero).1 hA⟩
    rw [← flips.lat_eq, value flips.hermite, flips.lat_eq, PMF.pr_map]
    congr 1
    ext
    simp
  · exact (PMF.pr_eq_zero fun o ho => by simp [(PMF.mem_support_pure_iff ..).1 ho]).symm

/-- Corollary 15.3 (a) for sets of answers that are read off the basis that the dual oracle hands on. -/
theorem le_tsum_mirror_held (hn : nZero ≤ n) (ask : IMat n → PMF α) (X : IMat n → Set α) :
    (WnZ n).expectation (fun H => (ask H).prob (X H)) - 2 ^ (-1.1 * n : ℝ) ≤ ∑' H : {H : IMat n | Typical H},
      (WnZ n).real H *
      (mirror (exact n) ask H).prob {o | ∃ A H' a, o = some (A, H', a) ∧ a ∈ X H'} := by
  let X' (L : Submodule ℤ (Vec (Fin n))) : Set α := {a | ∃ H', IsHermiteForm H' ∧ latI H' = L ∧ a ∈ X H'}
  have value {H'} (hermite : IsHermiteForm H') : X' (latI H') = X H' :=
    Set.ext fun a => ⟨fun ⟨_, h, same, ha⟩ => h.unique hermite same ▸ ha, fun ha => ⟨H', hermite, rfl, ha⟩⟩
  refine le_of_eq_of_le (congrArg (· - _) (PMF.ex_congr fun H hH => by
    rw [value ((mem_support_WnZ (one_le_of_large hn)).1 hH).1]))
    ((le_tsum_mirror hn ask X').trans_eq (tsum_congr fun H => congrArg _ (PMF.pr_congr_support ?_)))
  rintro (_ | ⟨A, H', a⟩) mem
  · simp
  · obtain ⟨hermite, lattice, -⟩ := mirror_query hn (H.2.eligible hn).1 mem
    simp [← lattice, value hermite]

end QL.P02.Rand

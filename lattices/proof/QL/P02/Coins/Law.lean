/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Coins.Text
public import QL.P02.Sis.Core
public import QL.Num.Real.LogNear
import Mathlib.MeasureTheory.Function.Floor
import QL.P02.Sis.Trial
import QL.Num.Logs.Basic
import QL.P02.Trial.Perturb
import QL.Analysis.Matrix.Frobenius

/-! # Paper 2, proof of Proposition A.4 -/

public section

namespace QL.P02

open Euclid Real Submodule Matrix MeasureTheory Common Alg Draw

variable {n m : ℕ} {Z : Type}

/-! ## Proof of Proposition A.4: the rational numbers that replace `σ`, `T`, `Υ` and the matrix `R` -/

theorem widthApx_mem {ρ s t : ℚ} (hs : 0 ≤ s) (hρ : 1 ≤ ρ) (ht : 0 ≤ t) (p : ℕ) :
    s * exp (t * (log ρ / 2)) ≤ widthApx ρ s t p ∧ widthApx ρ s t p ≤ s * exp (t * (log ρ / 2)) * (1 + 2⁻¹ ^ p) := by
  obtain ⟨lower, upper⟩ := abs_le.1 (app_spec _ (h := Reals.width ρ t) (p + 2))
  have one_le : 1 ≤ exp (t * (log ρ / 2)) := by logs
  logs [widthApx]

/-- With the truncation of `t` to `p` binary digits, the width is within a factor `e^((Υ + 1) 2^(-p))` of
`s e^(t Υ)`, where `Υ = ln ρ / 2`. -/
theorem logNear_widthApx {ρ s : ℚ} {t : ℝ} (hs : 0 ≤ s) (hρ : 1 ≤ ρ) (ht : 0 ≤ t) (p : ℕ) :
    LogNear ((log ρ / 2 + 1) * 2⁻¹ ^ p) (widthApx ρ s ((⌊t * (2 ^ p : ℕ)⌋₊ : ℕ) / 2 ^ p) p)
      (s * exp (t * (log ρ / 2))) := by
  obtain ⟨lower, upper⟩ := widthApx_mem (t := (⌊t * (2 ^ p : ℕ)⌋₊ : ℕ) / 2 ^ p) hs hρ (by positivity) p
  have trunc_le : (⌊t * (2 ^ p : ℕ)⌋₊ : ℝ) / 2 ^ p ≤ t := by logs
  have le_trunc : t - 2⁻¹ ^ p ≤ (⌊t * (2 ^ p : ℕ)⌋₊ : ℝ) / 2 ^ p := by logs
  have log_nonneg : 0 ≤ log ρ := log_nonneg (mod_cast hρ)
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at lower upper
  have error : 0 ≤ log ρ / 2 * 2⁻¹ ^ p := by positivity
  refine .of_bounds (le_trans ?_ lower) (upper.trans ?_)
  · rw [mul_left_comm, ← exp_add]
    gcongr
    nlinarith [mul_le_mul_of_nonneg_right le_trunc log_nonneg, show (0 : ℝ) < 2⁻¹ ^ p by positivity]
  · rw [mul_comm]
    gcongr
    linarith [add_one_le_exp ((log ρ / 2 + 1) * 2⁻¹ ^ p)]

theorem one_le_ratioSq (η rs : ℚ) (B : List (QVec n)) (s : ℚ) : 1 ≤ ratioSq η rs B s := le_max_left ..

theorem ups_eq {B : List (QVec n)} {η rs s : ℚ} (hB : Indep B) (hη : 0 ≤ η) (hrs : 0 < rs) (hs : 0 < s) :
    ups η rs B s = log (ratioSq η rs B s) / 2 := by
  have ratio : (ratioSq η rs B s : ℝ) = (sPlus η rs B s / s) ^ 2 := by logs [hB.gsMaxSq_eq, ratioSq, sPlus]
  logs [ups]

theorem le_widthRat {ρ s : ℚ} (hs : 0 ≤ s) (hρ : 1 ≤ ρ) (p x) : s ≤ widthRat ρ s p x := by
  unfold widthRat
  split_ifs
  · have one_le : 1 ≤ exp ((x.2 / 2 ^ p : ℚ) * (log ρ / 2)) := by logs
    logs [(widthApx_mem (t := x.2 / 2 ^ p) hs hρ (by positivity) p).1]
  · rfl

theorem le_of_coinP_le {K l p : ℕ} {δ : ℚ} (hp : coinP n m K l δ ≤ p) : 8 ≤ p := (Nat.le_add_left ..).trans hp

theorem half_pow_mul_le {K l p : ℕ} {δ : ℚ} (hδ : (0 : ℝ) < δ) (hp : coinP n m K l δ ≤ p) :
    (2⁻¹ : ℝ) ^ p * (10 ^ 10 * n ^ 5 * m * K ^ 3 * (l + 1)) ≤ δ := by
  logs [coinP, le_two_pow_ceilLog (10 ^ 8 * n ^ 5 * m * K ^ 3 * (l + 1) / δ : ℚ)]

theorem frob_le_absSum (X : QMat n) : frob (matR X) ≤ absSum X := by
  refine (frob_eq_sqrt _).trans_le (sqrt_le_of_le_sq (by unfold absSum; positivity) ?_)
  rw [absSum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  push_cast
  refine le_trans (le_of_eq ?_) (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _)
  exact Finset.sum_congr rfl fun _ _ => (sq_abs _).symm

theorem norm_smulApx_sub_le (x : ℝ) [h : HasApp x] (A : QMat n) (p : ℕ) :
    ‖ofMat (matR (smulApx x A p) - x • matR A)‖ ≤ 2⁻¹ ^ p := by
  set k := ceilLog (absSum A)
  have sum_le : (absSum A : ℝ) ≤ 2 ^ k := mod_cast le_two_pow_ceilLog (absSum A)
  have factor : matR (smulApx x A p) - x • matR A = (QL.app x (p + k) - x) • matR A := by
    ext
    simp [smulApx, k, absSum, sub_mul, ceilLog_eq]
  calc _ = |QL.app x (p + k) - x| * ‖ofMat (matR A)‖ := by rw [factor, ofMat_smul, norm_smul, norm_eq_abs]
    _ ≤ 2⁻¹ ^ (p + k) * 2 ^ k := by grw [app_spec, norm_ofMat, frob_le_absSum, sum_le]
    _ = _ := half_pow_add p k

/-- The projection `π_V` does not increase the distance from a matrix with columns in `V`. -/
theorem norm_projL_mul_sub_le {B : List (QVec n)} (A : QMat n) {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : ofMat R ∈ subTensor (spanL B) (Fin n)) : ‖ofMat (matR (projL B * A) - R)‖ ≤ ‖ofMat (matR A - R)‖ := by
  have proj : ofMat (matR (projL B * A) - R) = (subTensor (spanL B) (Fin n)).starProjection (ofMat (matR A - R)) := by
    rw [ofMat_sub, ofMat_sub, map_sub, starProjection_eq_self_iff.2 hR, matR, Matrix.map_mul]
    exact congrArg (· - _) (PiLp.ext fun j => (ofMat_projL_mul ..).trans (starProjection_subTensor ..).symm)
  exact proj ▸ norm_starProjection_apply_le ..

/-- Step 1 of the modified trial, if `t'` is the truncation of `t`. -/
@[expose]
noncomputable def truncCoin (p : ℕ) (c : Bool × ℝ) : ℕ × ℕ := if c.1 then (1, ⌊c.2 * (2 ^ p : ℕ)⌋₊) else (0, 0)

theorem measurable_truncCoin (p : ℕ) : Measurable (truncCoin p) := by
  refine .ite (measurable_fst (measurableSet_singleton true)) (measurable_const.prodMk ?_) measurable_const
  exact Nat.measurable_floor.comp (measurable_snd.mul_const _)

namespace Scheme

variable {S : Scheme n m Z} {B : List (QVec n)} {h ε : ℝ} {δ b P η rs s : ℚ} {N l p : ℕ} {w : Raw n m (Option Z)}

theorem matR_gram (S : Scheme n m Z) (σ : ℝ) {σ' : ℚ} (h : σ' ≠ 0) (y : Fin m → QVec n) :
    (S.pt σ y).mat * (S.pt σ y).matᵀ = (σ' / σ) ^ 2 • matR (S.gram σ' y) := by
  ext i j
  have h : (σ' : ℝ) ≠ 0 := by exact_mod_cast h
  simp only [Matrix.mul_apply, Tens.mat, pt, tens, gram, Matrix.smul_apply, map_apply, Matrix.sum_apply,
    vecMulVec_apply, transpose_apply, of_apply, PiLp.smul_apply, smul_eq_mul, castPoint_apply, Rat.coe_castHom,
    Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  field_simp

theorem norm_pt_sq (S : Scheme n m Z) (σ : ℝ) {σ' : ℚ} (h : σ' ≠ 0) (y : Fin m → QVec n) :
    ‖S.pt σ y‖ ^ 2 = (σ' / σ) ^ 2 * (S.gram σ' y).trace := by
  rw [← inner_one_square, square, inner_ofMat_one, S.matR_gram σ h, trace_smul]
  simp [trace]

theorem matR_outer {σ : ℚ} {y z} (hσ : σ ≠ 0) (pos : 0 < S.nsq z) :
    vecMulVec (S.uhat σ z y).ofLp (S.uhat σ z y).ofLp = matR (S.outer σ z (S.comb z y)) := by
  have pos : (0 : ℝ) < S.nsq z := mod_cast pos
  have hσ : (σ : ℝ) ≠ 0 := mod_cast hσ
  ext i j
  simp only [uhat, outer, vecMulVec_apply, PiLp.smul_apply, smul_eq_mul, castPoint_apply, eq_ratCast, map_apply,
    Matrix.smul_apply]
  push_cast
  field_simp
  rw [sq_sqrt pos.le]
  ring

/-- For `𝔟 = 1` the matrix is proportional to `σ⁻²`. -/
theorem matrix_true_eq_smul (Υ σ : ℝ) {σ' : ℚ} (hσ' : σ' ≠ 0) :
    S.matrix B Υ σ true w = (σ' / σ) ^ 2 • S.matrix B Υ σ' true w := by
  rcases e : w.o with _ | z
  · simp [matrix_none e]
  · have ne : (σ' : ℝ) ≠ 0 := mod_cast hσ'
    simp only [matrix_true e, S.matR_gram _ hσ', div_self ne, one_pow, one_smul]
    rw [← smul_sub, smul_comm]

namespace Numbers

variable (hn : S.Numbers B h ε δ b P η rs s)
include hn

theorem le_widthRat (p x) : s ≤ widthRat (ratioSq η rs B s) s p x :=
  P02.le_widthRat hn.s_pos_rat.le (one_le_ratioSq ..) p x

theorem widthRat_pos (p x) : 0 < widthRat (ratioSq η rs B s) s p x := hn.s_pos_rat.trans_le (hn.le_widthRat p x)

theorem ups_eq : ups η rs B s = log (ratioSq η rs B s) / 2 :=
  P02.ups_eq hn.pair.indep (zero_le_one.trans (mod_cast hn.one_le_eta)) hn.rs_pos hn.s_pos_rat

theorem abs_cutoffApx_sub_le (p : ℕ) :
    |cutoffApx n m δ (ratioSq η rs B s) p - cutoff cT n m δ (ups η rs B s)| ≤ 20 * 2⁻¹ ^ p := by
  rw [cutoff, hn.ups_eq, cutoffApx, cT]
  push_cast
  rw [← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_pos (by norm_num)]
  gcongr
  exact app_spec _ (h := Reals.cutoff ..) _

theorem le_trialK (N : ℕ) : N * trialBound cT n m δ (ups η rs B s) ≤ trialK N n m δ b η rs := by
  have ups_le : ups η rs B s ≤ Nat.clog 2 ⌈2 * b * η / rs⌉₊ :=
    hn.ups_le.trans (by logs [hn.one_le_eta, hn.one_le_b, hn.rs_pos, le_two_pow_ceilLog (2 * b * η / rs)])
  have hΥ : 0 ≤ ups η rs B s := hn.ups_nonneg
  have cutoff_ge : 40 ≤ cutoff cT n m δ (ups η rs B s) := hn.le_cutoff hΥ le_rfl
  unfold trialK trialBound
  generalize Nat.clog 2 ⌈2 * b * η / rs⌉₊ = Y at ups_le ⊢
  have arg_le : log (n * m * (ups η rs B s + 1) / δ) ≤ Nat.clog 2 ⌈(n * m * (Y + 1) / δ : ℚ)⌉₊ := by
    logs [hn.two_le, hn.one_le, hn.delta_pos, le_two_pow_ceilLog (n * m * (Y + 1) / δ : ℚ),
      log (ups η rs B s + 1) ≤ log (Y + 1)]
  push_cast
  gcongr
  unfold cutoff
  gcongr

/-- `‖R'' - R‖_F ≤ 2^(-p)` -/
theorem norm_matrixRat_sub_le {σ : ℚ} (hσ : σ ≠ 0) (bit : Bool) {N : ℝ} (hw : S.Valid B N w) :
    ‖ofMat (matR (S.matrixRat B (ratioSq η rs B s) σ p bit w) - S.matrix B (ups η rs B s) σ bit w)‖ ≤ 2⁻¹ ^ p := by
  rcases e : w.o with _ | z
  · simp [matrixRat, matrixFrom, matrix_none e, e, ofMat_zero]
  cases bit
  · have factor_le : (1.6 / n : ℝ) ≤ 1 := by logs [hn.two_le]
    have rat : matR (S.matrixRat B (ratioSq η rs B s) σ p false w) = (1.6 / n : ℝ) •
        (matR (smulApx _ (h := Reals.narrow) (S.outer σ z (S.comb z w.y)) p) - matR (projL B * S.sig z)) := by
      ext
      simp [-Matrix.map_mul, matrixRat, matrixFrom, formed, e]
    rw [matrix_false e, matR_outer hσ (hw.answer z e).nsq_pos, rat, ← smul_sub, sub_sub_sub_cancel_right, ofMat_smul,
      norm_smul, norm_of_nonneg (by positivity)]
    grw [factor_le, one_mul, norm_smulApx_sub_le]
  · have factor : 2 * π * ups η rs B s = π * log (ratioSq η rs B s) := by rw [hn.ups_eq]; ring
    rw [matrix_true e, S.matR_gram σ hσ, S.matR_gram σ hσ, div_self (mod_cast hσ), one_pow, one_smul, one_smul, factor]
    convert norm_smulApx_sub_le _ (h := Reals.wide (ratioSq η rs B s)) (S.gram σ w.y - S.gram σ w.y') p using 4
    · simp [matrixRat, matrixFrom, e]
    · ext; simp

/-- `‖π_V R'' - R‖_F ≤ 2^(-p)` -/
theorem norm_projL_mul_matrixRat_sub_le {σ : ℚ} (hσ : σ ≠ 0) (bit : Bool) {N : ℝ} (hw : S.Valid B N w) :
    ‖ofMat (matR (projL B * S.matrixRat B (ratioSq η rs B s) σ p bit w) - S.matrix B (ups η rs B s) σ bit w)‖ ≤
      2⁻¹ ^ p := (norm_projL_mul_sub_le _ (hn.matrix_mem hw)).trans (hn.norm_matrixRat_sub_le hσ bit hw)

end Numbers

/-- The number `p` of bits is as large as Proposition A.4 asks, for at most `l` draws. -/
structure Precise (S : Scheme n m Z) (B : List (QVec n)) (h ε : ℝ) (δ b P η rs s : ℚ) (N l p : ℕ) : Prop
    extends S.Numbers B h ε δ b P η rs s where
  one_le_N : 1 ≤ N
  le_p : coinP n m (trialK N n m δ b η rs) l δ ≤ p

/-- The bound in step 5 of the idealized trial that corresponds to the decisions of the modified trial. -/
@[expose] noncomputable def cutFn (m : ℕ) (δ η rs : ℚ) (B : List (QVec n)) (s : ℚ) (p : ℕ) (c : Bool × ℝ) : ℝ :=
  cutoffApx n m δ (ratioSq η rs B s) p *
    (widthRat (ratioSq η rs B s) s p (truncCoin p c) / width s (ups η rs B s) c) ^ 2

namespace Precise

variable (hn : S.Precise B h ε δ b P η rs s N l p)
include hn

theorem one_le_N_cast : (1 : ℝ) ≤ N := mod_cast hn.one_le_N

theorem le_cutoff : 40 ≤ cutoff cT n m δ (ups η rs B s) := hn.toParams.le_cutoff hn.ups_nonneg le_rfl

theorem trialBound_le : trialBound cT n m δ (ups η rs B s) ≤ N * trialBound cT n m δ (ups η rs B s) := by
  logs [hn.le_trialBound hn.ups_nonneg le_rfl, hn.ups_nonneg, hn.one_le_N]

theorem le_bound : 520 * (ups η rs B s + 1) ≤ N * trialBound cT n m δ (ups η rs B s) :=
  (hn.le_trialBound hn.ups_nonneg le_rfl).trans hn.trialBound_le

theorem ups_add_one_le : ups η rs B s + 1 ≤ N * trialBound cT n m δ (ups η rs B s) := by
  linarith [hn.le_bound, hn.ups_nonneg]

theorem one_le_bound : 1 ≤ N * trialBound cT n m δ (ups η rs B s) := by
  linarith [hn.ups_add_one_le, hn.ups_nonneg]

theorem half_pow_mul_bound_le : (2⁻¹ : ℝ) ^ p *
    (10 ^ 10 * n ^ 5 * m * (N * trialBound cT n m δ (ups η rs B s)) ^ 3 * (l + 1)) ≤ δ := by
  refine le_trans ?_ (half_pow_mul_le hn.delta_pos hn.le_p)
  logs [hn.one_le_bound, hn.le_trialK N]

theorem half_pow_mul_le : (2⁻¹ : ℝ) ^ p * (ups η rs B s + 1) ≤ 1 / 10 ^ 10 := by
  logs [hn.ups_nonneg, hn.two_le, hn.one_le_cast, hn.ups_add_one_le, hn.half_pow_mul_bound_le.trans hn.delta_le]

theorem le_epsWidth : 2⁻¹ ^ p * 2 ≤ epsWidth (ups η rs B s) p := by logs [hn.ups_nonneg, epsWidth]

@[sign] theorem epsWidth_pos : 0 < epsWidth (ups η rs B s) p := lt_of_lt_of_le (by positivity) hn.le_epsWidth

theorem epsWidth_le : epsWidth (ups η rs B s) p ≤ 2 / 10 ^ 10 := by logs [hn.half_pow_mul_le, epsWidth]

/-- The widths differ by a factor of at most `e^ε'`. -/
theorem logNear_width {c : Bool × ℝ} (hc : 0 ≤ c.2) :
    LogNear (epsWidth (ups η rs B s) p) (widthRat (ratioSq η rs B s) s p (truncCoin p c))
      (width s (ups η rs B s) c) := by
  obtain ⟨_ | _, t⟩ := c
  · simpa [truncCoin, widthRat, width] using .refl _ hn.epsWidth_pos.le
  · have near := logNear_widthApx hn.s_pos_rat.le (one_le_ratioSq η rs B s) hc p
    rw [← hn.ups_eq] at near
    exact near.mono (by rw [epsWidth]; linarith [near.exponent_nonneg])

theorem cutoffApx_mem : 0 < (cutoffApx n m δ (ratioSq η rs B s) p : ℝ) ∧
    cutoffApx n m δ (ratioSq η rs B s) p ≤ 1.001 * cutoff cT n m δ (ups η rs B s) := by
  obtain ⟨lower, upper⟩ := abs_le.1 (hn.abs_cutoffApx_sub_le p)
  constructor <;> linarith [hn.le_cutoff, hn.le_epsWidth, hn.epsWidth_le]

/-- The rational number that replaces `T` is within a factor `e^ε'` of `T`. -/
theorem logNear_cutoffApx :
    LogNear (epsWidth (ups η rs B s) p) (cutoffApx n m δ (ratioSq η rs B s) p) (cutoff cT n m δ (ups η rs B s)) := by
  obtain ⟨lower, upper⟩ := abs_le.1 (hn.abs_cutoffApx_sub_le p)
  have error_le : 20 * 2⁻¹ ^ p ≤ cutoff cT n m δ (ups η rs B s) * 2⁻¹ ^ p := by gcongr; linarith [hn.le_cutoff]
  exact (LogNear.of_mem (δ := 2⁻¹ ^ p) ⟨by linarith, by linarith⟩ (by positivity)
    (by linarith [hn.le_epsWidth, hn.epsWidth_le]) (by linarith [hn.le_cutoff])).mono (by linarith [hn.le_epsWidth])

/-- The bound `T` changes by a factor between `e^(-3 ε')` and `e^(3 ε')`. -/
theorem logNear_cutFn {c : Bool × ℝ} (hc : 0 ≤ c.2) :
    LogNear (3 * epsWidth (ups η rs B s) p) (cutFn m δ η rs B s p c) (cutoff cT n m δ (ups η rs B s)) := by
  have widths := (LogNear.div_one_iff (hn.width_pos ..).ne').2 (hn.logNear_width hc)
  simpa [cutFn] using (hn.logNear_cutoffApx.mul widths.sq).mono (d' := 3 * epsWidth (ups η rs B s) p) (by linarith)

/-- As `ε' ≤ 0.009`, the estimates for step 5 and for `K` remain valid under this change. -/
theorem nearCutoff_cutFn : NearCutoff cT n m δ (ups η rs B s) (cutFn m δ η rs B s p) := by
  have small : epsWidth (ups η rs B s) p ≤ 0.009 := hn.epsWidth_le.trans (by norm_num)
  have meas : Measurable fun c => (widthRat (ratioSq η rs B s) s p (truncCoin p c) : ℝ) :=
    (Measurable.of_discrete (f := fun x => (widthRat (ratioSq η rs B s) s p x : ℝ))).comp (measurable_truncCoin p)
  have cutoff_pos : 0 < cutoff cT n m δ (ups η rs B s) := by linarith [hn.le_cutoff]
  exact hn.nearCutoff_of_factor hn.ups_nonneg le_rfl small (((meas.div (measurable_width ..)).pow_const 2).const_mul _)
    fun _ hc => (LogNear.iff cutoff_pos).1 (hn.logNear_cutFn hc.1)

/-- If the rational test of step 5 does not reject, then `‖X‖² ≤ 1.001 T`. -/
private theorem norm_pt_sq_le {σ : ℚ} (hσ : 0 < σ) {y}
    (le : ¬cutoffApx n m δ (ratioSq η rs B s) p < (S.gram σ y).trace) :
    ‖S.pt σ y‖ ^ 2 ≤ 1.001 * cutoff cT n m δ (ups η rs B s) := by
  rw [S.norm_pt_sq σ hσ.ne', div_self (mod_cast hσ.ne'), one_pow, one_mul]
  exact ((Rat.cast_le (K := ℝ)).2 (not_lt.1 le)).trans hn.cutoffApx_mem.2

/-- The entries of the matrix that is returned are at most `2 K`. -/
theorem abs_outApx_le (hw : S.Valid B N w) {σ : ℚ} (hσ : 0 < σ) (bit i j) :
    |((S.outApx B δ b s (ratioSq η rs B s) σ p bit w).1 i j : ℝ)| ≤ 2 * (N * trialBound cT n m δ (ups η rs B s)) := by
  have one_le : 1 ≤ N * trialBound cT n m δ (ups η rs B s) := hn.one_le_bound
  simp only [outApx, truncate]
  split_ifs with large
  · simp only [Matrix.zero_apply, Rat.cast_zero, abs_zero]
    linarith
  have short {y} (le : ¬cutoffApx n m δ (ratioSq η rs B s) p < (S.gram σ y).trace) :
      ‖S.pt σ y‖ ^ 2 ≤ 1.03 * cutoff cT n m δ (ups η rs B s) := by
    linarith [norm_pt_sq_le hn hσ le, hn.le_cutoff]
  have exact : |S.matrix B (ups η rs B s) σ bit w i j| ≤ N * trialBound cT n m δ (ups η rs B s) :=
    hw.abs_matrix_le hn.two_le hn.one_le_N_cast (mod_cast hσ) hn.ups_nonneg hn.le_cutoff
      (short (not_or.1 large).1) (short (not_or.1 large).2) i j
  have close : |(projL B * S.matrixRat B (ratioSq η rs B s) σ p bit w) i j - S.matrix B (ups η rs B s) σ bit w i j| ≤
      2⁻¹ ^ p := (abs_apply_le_norm_ofMat _ i j).trans (hn.norm_projL_mul_matrixRat_sub_le hσ.ne' bit hw)
  calc _ ≤ N * trialBound cT n m δ (ups η rs B s) + 2⁻¹ ^ p := by linarith [(abs_sub_abs_le_abs_sub ..).trans close]
    _ ≤ _ := by linarith [half_pow_le_one (K := ℝ) p]

/-- For `𝔟 = 1`, the change of the width changes the matrix by at most `4 ε' K`. -/
private theorem norm_matrix_sub_le {σ : ℝ} {σ' : ℚ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (close : LogNear (epsWidth (ups η rs B s) p) σ' σ)
    (small : ¬(cutoffApx n m δ (ratioSq η rs B s) p < (S.gram σ' w.y).trace ∨
      cutoffApx n m δ (ratioSq η rs B s) p < (S.gram σ' w.y').trace)) :
    ‖ofMat (S.matrix B (ups η rs B s) σ true w - S.matrix B (ups η rs B s) σ' true w)‖ ≤
      4 * epsWidth (ups η rs B s) p * trialBound cT n m δ (ups η rs B s) := by
  have hΥ : 0 ≤ ups η rs B s := hn.ups_nonneg
  have cutoff_ge : 40 ≤ cutoff cT n m δ (ups η rs B s) := hn.le_cutoff
  have factor : |(σ' / σ) ^ 2 - 1| ≤ 4 * epsWidth (ups η rs B s) p := by
    linarith [div_pow (σ' : ℝ) σ 2 ▸ close.sq.abs_div_sub_one_le (by positivity) (by linarith [hn.epsWidth_le])]
  rw [matrix_true_eq_smul _ σ hσ'.ne', ← one_smul ℝ (S.matrix B _ σ' true w), smul_smul, mul_one, ← sub_smul,
    ofMat_smul, norm_smul, norm_eq_abs]
  grw [factor, norm_matrix_true_le hΥ, norm_pt_sq_le hn hσ' (not_or.1 small).1,
    norm_pt_sq_le hn hσ' (not_or.1 small).2, pi_lt_d2]
  unfold trialBound
  gcongr _ * ?_
  calc _ = 12.6126 * ups η rs B s * cutoff cT n m δ (ups η rs B s) := by ring
    _ ≤ _ := by gcongr; exacts [by norm_num, le_add_of_nonneg_right zero_le_one]

/-- If all choices agree, the returned matrices differ by at most `4 n K ε'`. -/
theorem close_outApx (hw : S.Valid B N w) {σ : ℝ} {σ' : ℚ} (bit : Bool) (hσ : 0 < σ) (hσ' : 0 < σ')
    (close : LogNear (epsWidth (ups η rs B s) p) σ' σ) (eq : bit = false → σ = σ') :
    Close (4 * n * (N * trialBound cT n m δ (ups η rs B s)) * epsWidth (ups η rs B s) p)
      (S.out B b s (ups η rs B s) (cutoffApx n m δ (ratioSq η rs B s) p * (σ' / σ) ^ 2) σ bit w)
      (S.outApx B δ b s (ratioSq η rs B s) σ' p bit w).real := by
  have one_le : 1 ≤ N * trialBound cT n m δ (ups η rs B s) := hn.one_le_bound
  have large (y) : cutoffApx n m δ (ratioSq η rs B s) p * (σ' / σ) ^ 2 < ‖S.pt σ y‖ ^ 2 ↔
      cutoffApx n m δ (ratioSq η rs B s) p < (S.gram σ' y).trace := by
    rw [S.norm_pt_sq σ hσ'.ne', mul_comm, mul_lt_mul_iff_right₀ (by positivity), Rat.cast_lt]
  refine ⟨?_, rfl⟩
  simp only [out, Large, outApx, truncate, QOut.real, large, ← norm_ofMat]
  split_ifs with small
  · refine le_of_eq_of_le (b := 0) (by simp [ofMat_zero]) ?_
    positivity
  have widths : ‖ofMat (S.matrix B (ups η rs B s) σ bit w - S.matrix B (ups η rs B s) σ' bit w)‖ ≤
      4 * epsWidth (ups η rs B s) p * (N * trialBound cT n m δ (ups η rs B s)) := by
    cases bit
    · rw [eq rfl, sub_self, ofMat_zero, norm_zero]
      positivity
    · grw [norm_matrix_sub_le hn hσ hσ' close small, hn.trialBound_le]
  have rounding : (2⁻¹ : ℝ) ^ p ≤ 4 * epsWidth (ups η rs B s) p * (N * trialBound cT n m δ (ups η rs B s)) := by
    logs [hn.le_epsWidth]
  calc _ ≤ _ + _ := by
        rw [ofMat_sub]
        exact norm_sub_le_norm_sub_add_norm_sub _ (ofMat (S.matrix B _ σ' bit w)) _
    _ ≤ 4 * epsWidth (ups η rs B s) p * (N * trialBound cT n m δ (ups η rs B s)) + 2⁻¹ ^ p :=
        add_le_add widths ((norm_sub_rev ..).trans_le (hn.norm_projL_mul_matrixRat_sub_le hσ'.ne' bit hw))
    _ ≤ _ := by logs [hn.two_le]

/-- Both errors satisfy the hypothesis of Lemma A.3. -/
theorem errors_le : let K := N * trialBound cT n m δ (ups η rs B s)
    4 * n * K * epsWidth (ups η rs B s) p ≤ 0.4 * δ / (10 ^ 4 * n ^ 3 * K) ∧
      4 * n * m * epsWidth (ups η rs B s) p + l * 2⁻¹ ^ p ≤ 0.4 * δ / (10 ^ 4 * n ^ 3 * K) := by
  intro K
  have precise : 2⁻¹ ^ p * (10 ^ 10 * n ^ 5 * m * K ^ 3 * (l + 1)) ≤ δ := hn.half_pow_mul_bound_le
  have hK : 1 ≤ K := hn.one_le_bound
  have eps_le : epsWidth (ups η rs B s) p ≤ K * (2 * 2⁻¹ ^ p) :=
    mul_le_mul_of_nonneg_right hn.ups_add_one_le (by positivity)
  clear_value K
  grw [eps_le]
  have draws : l * 2⁻¹ ^ p ≤ (l + 1) * (2⁻¹ : ℝ) ^ p := by logs
  grw [draws]
  logs [hn.two_le, hn.one_le_cast]

end Precise

end Scheme

/-! ## Proof of Proposition A.4: the coupling, Lemma A.3, the trials from combining procedures -/

variable {I : Type} {O : I → Type}

/-- The truncation of step 1 of the idealized trial is step 1 of the modified trial. -/
theorem bind_truncCoin {β : Type} [MeasurableSpace β] (p : ℕ) (κ : ℕ × ℕ → Measure β) :
    (coin.bind fun c => κ (truncCoin p c)) = (coinLaw p).mix κ := by
  have meas : Measurable fun c => κ (truncCoin p c) := Measurable.of_discrete.comp (measurable_truncCoin p)
  have half (c) : uniformBelow 2 c = if c < 2 then 2⁻¹ else 0 := by
    rw [← PMF.ofReal_real (uniformBelow 2) c, real_uniformBelow one_le_two]
    split_ifs <;> simp [ENNReal.ofReal_inv_of_pos]
  have outside (c) (hc : c ∉ ({0, 1} : Finset ℕ)) : uniformBelow 2 c = 0 := by rw [half, ite_eq_right (by grind)]
  ext A hA
  have meas_apply : Measurable fun c => κ (truncCoin p c) A := (Measure.measurable_coe hA).comp meas
  have floor := congrArg (· A) (bind_floor (N := 2 ^ p) Nat.one_le_two_pow fun j => κ (1, j))
  have meas_true : Measurable fun t : ℝ => κ (1, ⌊t * ((2 ^ p : ℕ) : ℝ)⌋₊) :=
    meas.comp (measurable_prodMk_left (x := true))
  rw [Measure.bind_apply hA meas_true.aemeasurable] at floor
  rw [Measure.bind_apply hA meas.aemeasurable, coin, lintegral_prod _ meas_apply.aemeasurable, lintegral_fintype,
    coinLaw, PMF.mix_bind, PMF.mix_apply _ _ hA, tsum_eq_sum (s := {0, 1}) fun c hc => by rw [outside c hc, zero_mul]]
  simp [truncCoin, ← floor, half, PMF.mix_map, add_comm, mul_comm]

/-- The form of the output of a modified trial, whatever the oracle. -/
structure WellFormed (b : ℚ) (B : List (QVec n)) (s : ℚ) (K : ℝ) (o : QOut n) : Prop where
  vector : trialAns b (B, s) o
  cols : ∀ j, o.1.col j ∈ listSpan ℚ B
  abs_le : ∀ i j, |(o.1 i j : ℝ)| ≤ 2 * K

namespace Scheme.Precise

variable {S : Scheme n m Z} {B : List (QVec n)} {run : (Fin m → QVec n) → PMF (Option Z)}
  {runT : (Fin m → QVec n) → Alg (Ideal n I O) (Option Z)} {h ε : ℝ} {δ b P η rs s : ℚ} {N l l' e p : ℕ}
  {𝒪 : RandomFunction I O} (hn : S.Precise B h ε δ b P η rs s N l p)
include hn

theorem sure_text {ans : AllowedAnswers (askSig I O)} (sure : ∀ y, S.Sample B y →
      (runT y).Sure (AllowedAnswers.add (S := drawSig n) drawAns ans) fun o => ∀ z, o = some z → S.Answer B N y z) :
    (S.text B runT δ b η rs s p).Sure (AllowedAnswers.add (S := coinSig) ⊤ ans)
      (WellFormed b B s (N * trialBound cT n m δ (ups η rs B s))) := by
  refine .step_bind <| .step_bind <| .step_bind <|
    .bind (P := ⊤) (fun _ _ => trivial) fun x _ => .step_bind (sure_withCoins ?_)
  rintro _ ⟨_, ⟨y, hy, y', hy', o, ho, rfl⟩, out⟩
  obtain rfl := out_lastSteps.1 out
  have valid : S.Valid B N ⟨y, y', o⟩ :=
    ⟨hn.sure_drawText y hy, hn.sure_drawText y' hy', sure y (hn.sure_drawText y hy) o ho⟩
  refine ⟨fun _ => valid.vector_mem hn.mul_s_nonneg, fun j => ?_, hn.abs_outApx_le valid (hn.widthRat_pos ..) _⟩
  simp only [outApx, truncate]
  split_ifs
  exacts [zero_mem _, projOf_mulVec_mem ..]

/-- The coupling: `t'` is the truncation of `t`; given `t`, samples and answer agree with high probability. -/
theorem coupledWith_text [∀ x, Enc (O x)] {bd : I → ℕ} (klein : ∀ j, 2 * b * √(log (2 * n + 4) / π) ≤ S.q j * S.r j)
    (draws : ∀ y, S.Sample B y → DrawBound bd l' e (runT y)) [Countable Z] (hs : S.Sound B run N h)
    (dist : ∀ y, S.Sample B y → (runT y).Dist (idealLaws n (𝒪.clip bd)) (run y)) :
    ∃ ν, (S.text B runT δ b η rs s p).Dist (askLaws bd 𝒪.spec) ν ∧
      CoupledWith (4 * n * (N * trialBound cT n m δ (ups η rs B s)) * epsWidth (ups η rs B s) p)
        (4 * n * m * epsWidth (ups η rs B s) p + (l' + 2 * m : ℕ) * 2⁻¹ ^ p)
        (S.trial B run b s (ups η rs B s) (cutFn m δ η rs B s p)) (realLaw ν) := by
  choose Q hQ close using fun x => (hn.draws_rawText klein (hn.le_widthRat p x) draws).exists_dist
    (le_of_coinP_le hn.le_p) (hn.dist_rawText (hn.widthRat_pos p x) dist)
  let out (x : ℕ × ℕ) := S.outApx B δ b s (ratioSq η rs B s) (widthRat (ratioSq η rs B s) s p x) p (decide (x.1 = 1))
  refine ⟨(coinLaw p).bind fun x => (Q x).map (out x),
    .step_bind (.step_bind (.step_bind ((dist_coinText p).inl.bind fun x _ f => (hQ x).map (out x) f))), ?_⟩
  rw [realLaw_bind, ← bind_truncCoin]
  simp only [realLaw, PMF.map_comp]
  refine (CoupledWith.of_family _ hn.measurable_raw
    (fun w => (Measurable.of_discrete (f := fun x => Q x w)).comp (measurable_truncCoin p))
    (measurable_out hn.nearCutoff_cutFn.meas)
    (fun w => (Measurable.of_discrete (f := fun x => (out x w).real)).comp (measurable_truncCoin p)) le_rfl
    (ae_coin.mono fun c hc => ?_) (ae_coin.mono fun c hc => ?_)).mono le_rfl (zero_add _).le
  · refine (PMF.pr_eq_zero fun w hw => not_not.2 ?_).le
    obtain ⟨occurs, sample⟩ := (hn.mem_support_raw (hn.width_pos ..)).1 hw
    have bit : decide ((truncCoin p c).1 = 1) = c.1 := by cases e : c.1 <;> simp [truncCoin, e]
    simp only [out, Function.comp, bit]
    exact hn.close_outApx (hs.valid occurs sample) c.1 (hn.width_pos ..) (hn.widthRat_pos ..)
      (hn.logNear_width hc.1) fun e => by simp [width, widthRat, truncCoin, e]
  · refine (PMF.tv_triangle ..).trans (add_le_add ?_ (close _))
    grw [hn.tv_raw_le (hn.width_pos ..) (mod_cast hn.widthRat_pos ..),
      (hn.logNear_width hc.1).abs_log_div_le (hn.width_pos ..).ne']

end Scheme.Precise

variable [∀ x, Enc (O x)] {bd : I → ℕ} {𝒪 : RandomFunction I O} {ε : ℝ} {b P η s : ℚ} {B : List (QVec n)}

/-- `t` uses random bits and the oracle `𝒪`, read up to the size `bd`. It is a trial for `(B, s)` with parameters
`(κ, 2 K)` and rational matrices, and satisfies (Differences) if `diff` holds. -/
@[expose]
def CoinTrial (bd : I → ℕ) (𝒪 : RandomFunction I O) (t : Alg (Ask I O) (QOut n)) (ε : ℝ) (b P : ℚ) (κ K : ℝ)
    (B : List (QVec n)) (s : ℚ) (diff : Prop) : Prop :=
  ∃ ν : PMF (QOut n), t.Dist (askLaws bd 𝒪.spec) ν ∧ IsTrial ε b P κ (2 * K) B s (realLaw ν) ∧
    (diff → Spread ε P κ B s (realLaw ν))

theorem CoinTrial.mono {t κ K K' diff diff'} (h : CoinTrial bd 𝒪 t ε b P κ K B s diff) (hK : K ≤ K')
    (hd : diff' → diff) : CoinTrial bd 𝒪 t ε b P κ K' B s diff' :=
  h.imp fun _ ⟨dist, trial, spread⟩ =>
    ⟨dist, { trial with mom := trial.mom.mono fun _ ho i j => (ho i j).trans (by linarith) }, spread ∘ hd⟩

/-- Lemma A.3 applied to the coupling (end of the proof of Proposition A.4). -/
theorem CoinTrial.of_coupledWith {t : Alg (Ask I O) (QOut n)} {μ : Measure (TrialOut n)} {ν : PMF (QOut n)}
    {κ K d e : ℝ} {diff : Prop} (hp : TrialParams n ε b P κ K) (strong : IsStrong ε b P κ K B s μ)
    (spread : diff → Spread ε P (1.1 * κ) B s μ) (dist : t.Dist (askLaws bd 𝒪.spec) ν)
    (coupled : CoupledWith d e μ (realLaw ν)) (hd : d ≤ κ / (10 ^ 4 * n ^ 3 * K)) (he : e ≤ κ / (10 ^ 4 * n ^ 3 * K))
    (sure : t.Sure (AllowedAnswers.add (S := coinSig) (S' := askSig I O) ⊤ fun x o => 𝒪.clip bd x o ≠ 0)
      (WellFormed b B s K)) :
    CoinTrial bd 𝒪 t ε b P κ K B s diff := by
  have formed (o) (ho : o ∈ ν.support) : WellFormed b B s K o := sure o <| (dist.out ho).mono fun
    | .inl _, _, _ => trivial
    | .inr _, _, ⟨_, ⟨_, rfl, rfl⟩, ha⟩ => ha
  obtain ⟨trial, spread'⟩ := strong.perturb hp (ae_realLaw_of_support fun o ho j => mem_spanQ.1 ((formed o ho).cols j))
    (ae_realLaw_of_support fun o ho => (formed o ho).vector) (ae_realLaw_of_support fun o ho => (formed o ho).abs_le)
    (coupled.mono hd he) le_rfl
  exact ⟨ν, dist, trial, spread' ∘ spread⟩

/-! ### Combining procedures as algorithms -/

variable {q : Fin m → ℕ} [∀ l, NeZero (q l)]

/-- The output `c` of a procedure on the input `a`, if there is one, is not zero and satisfies `𝐚(c) = 0`. -/
@[expose] def Input.Solved {q : Fin m → ℕ} (a : Input n q) (r : Fin m → ℚ) (o : Option (Fin m → ℤ)) : Prop :=
  ∀ c ∈ o, 0 < ‖hat r c‖ ∧ ∀ i, ∃ z : ℤ, a.eval c i = z

/-- The random choices of the procedure can be made, at most `l` of them in a run, and the runs end. -/
@[expose] def CombRuns (bd : I → ℕ) (l : ℕ) (t : Input n q → Alg (Ideal n I O) (Option Z)) : Prop :=
  ∃ e, ∀ a, DrawBound bd l e (t a)

/-- What holds of the procedure for every oracle. -/
structure CombText (bd : I → ℕ) (r : Fin m → ℚ) (l : ℕ) (t : Input n q → Alg (Ideal n I O) (Option (Fin m → ℤ))) :
    Prop where
  sure : ∀ a, (t a).Sure (idealAns n bd) (a.Solved r)
  runs : CombRuns bd l t

/-- The random choices of the procedure are uniform on finite intervals, and `l` bounds its number of steps. -/
structure CombSteps (bd : I → ℕ) (l : ℕ) (t : Input n q → Alg (Ideal n I O) (Option Z)) : Prop where
  asks : ∀ a, (t a).Asks (idealAns n bd) UnifOnly
  events : ∀ a, (t a).events (.on (idealAns n bd)) ≤ l

omit [∀ l, NeZero (q l)] in
theorem CombSteps.runs {l} {t : Input n q → Alg (Ideal n I O) (Option Z)} (h : CombSteps bd l t) : CombRuns bd l t :=
  ⟨_, fun a => .of_events (h.asks a) (h.events a)⟩

/-- The numbers of Proposition 11.5. -/
structure CombNumbers (n : ℕ) (q : Fin m → ℕ) (r : Fin m → ℚ) (h ε : ℝ) (δ b P η rs : ℚ) : Prop
    extends Params n m h ε δ b P η where
  rs_pos : 0 < rs
  rs_le : ∀ l, rs ≤ r l
  r_le : ∀ l, r l ≤ 1
  klein : ∀ l, 2 * b * √(log (2 * n + 4) / π) ≤ q l * r l

theorem draws_combRunText {t : Input n q → Alg (Ideal n I O) (Option Z)} {l e} (h : ∀ a, DrawBound bd l e (t a)) (y) :
    DrawBound bd (l + m * n) (m * (n * 2 + 2) + 1 + e) (combRunText t B y) :=
  (draws_pickInput.bind fun _ _ => .step_bind (h _)).le (by grw [Nat.sub_le, add_comm]) (by grw [Nat.sub_le])

omit [∀ x, Enc (O x)] in
theorem dist_combRunText {t : Input n q → Alg (Ideal n I O) (Option Z)} {𝒦} (h : ∀ a, (t a).Dist (idealLaws n 𝒪) (𝒦 a))
    (y) : (combRunText t B y).Dist (idealLaws n 𝒪) (combRun B 𝒦 y) := dist_pickInput.bind fun _ _ f => h _ f

theorem one_le_trialK {N : ℕ} {δ rs : ℚ} (hN : 1 ≤ N) (hn : 2 ≤ n) (hm : 1 ≤ m) : 1 ≤ trialK N n m δ b η rs := by
  unfold trialK cT
  exact Nat.one_le_iff_ne_zero.2 (by positivity)

/-- The parameters with which Theorems 6.6 and 8.3 are applied: one number `K` for all pairs `(B, s)`. -/
theorem Params.trialParams_trialK {h : ℝ} {δ rs : ℚ} {N : ℕ} (hp : Params n m h ε δ b P η) (hN : 1 ≤ N) :
    TrialParams n ε b P (0.4 * δ : ℚ) (2 * trialK N n m δ b η rs : ℚ) := by
  have one_le : (1 : ℝ) ≤ trialK N n m δ b η rs := mod_cast one_le_trialK hN hp.two_le hp.one_le
  push_cast
  exact hp.trialParams (by linarith)

variable {r : Fin m → ℚ} {t : Input n q → Alg (Ideal n I O) (Option (Fin m → ℤ))} {h ϱ : ℝ} {δ rs : ℚ} {l : ℕ}

namespace CombNumbers

variable (hn : CombNumbers n q r h ε δ b P η rs)
include hn

omit [∀ l, NeZero (q l)] in
theorem trialParams : TrialParams n ε b P (0.4 * δ : ℚ) (2 * trialK 1 n m δ b η rs : ℚ) := hn.trialParams_trialK le_rfl

variable (pair : TrialPair b B s)
include pair

theorem numbers : (combScheme n q r).Numbers B h ε δ b P η rs s :=
  ⟨hn.toParams, hn.rs_pos, hn.rs_le, hn.r_le, fun l => NeZero.pos (q l), pair⟩

theorem precise (l : ℕ) : (combScheme n q r).Precise B h ε δ b P η rs s 1 l (coinP n m (trialK 1 n m δ b η rs) l δ) :=
  ⟨hn.numbers pair, le_rfl, le_rfl⟩

theorem le_trialK : trialBound cT n m δ (ups η rs B s) ≤ trialK 1 n m δ b η rs := by
  simpa using (hn.numbers pair).le_trialK 1

omit [∀ x, Enc (O x)] in
private theorem sure_text {ans : AllowedAnswers (askSig I O)}
    (sure : ∀ a, (t a).Sure (AllowedAnswers.add (S := drawSig n) drawAns ans) (a.Solved r)) (l : ℕ) :
    ((combScheme n q r).text B (combRunText t B) δ b η rs s (coinP n m (trialK 1 n m δ b η rs) l δ)).Sure
      (AllowedAnswers.add (S := coinSig) ⊤ ans) (WellFormed b B s (trialBound cT n m δ (ups η rs B s))) := by
  have formed := (hn.precise pair l).sure_text (runT := combRunText t B) fun y hy o ⟨w, _, ho⟩ c e =>
    have solved := Sure.step_bind (sure _) o ho c e
    Nat.cast_one (R := ℝ) ▸ answer_comb (hn.numbers pair) hy solved.1 solved.2
  rwa [Nat.cast_one, one_mul] at formed

/-- Proposition A.4 for the trials of Algorithms 7.1, 8.4 and 11.4; `strong` is 7.2, 8.5 or 11.5. -/
theorem coinTrial {𝒦 : Input n q → PMF (Option (Fin m → ℤ))} {diff : Prop} (runs : CombRuns bd l t)
    (sure : ∀ a, (t a).Sure (orcAns n (𝒪.clip bd)) (a.Solved r))
    (dist : ∀ a, (t a).Dist (idealLaws n (𝒪.clip bd)) (𝒦 a)) (sound : (combScheme n q r).Sound B (combRun B 𝒦) 1 h)
    (strong : ∀ T, NearCutoff cT n m δ (ups η rs B s) T →
      IsStrong ε b P (0.4 * δ) (trialBound cT n m δ (ups η rs B s)) B s (ctrialWith r 𝒦 b η rs B s T) ∧
        (diff → Spread ε P (1.1 * (0.4 * δ)) B s (ctrialWith r 𝒦 b η rs B s T))) :
    CoinTrial bd 𝒪 (combTrial r t δ b η rs l (B, s)) ε b P (0.4 * δ) (trialBound cT n m δ (ups η rs B s)) B s diff := by
  have precise := hn.precise pair (l + m * n + 2 * m + 2)
  obtain ⟨e, draws⟩ := runs
  obtain ⟨ν, hν, coupled⟩ := precise.coupledWith_text hn.klein (fun y _ => draws_combRunText draws y)
    (by simpa using sound) fun y _ => dist_combRunText dist y
  obtain ⟨matrix_le, prob_le⟩ := precise.errors_le
  have one_le : 1 ≤ trialBound cT n m δ (ups η rs B s) := by simpa using precise.one_le_bound
  rw [Nat.cast_one, one_mul] at coupled matrix_le prob_le
  obtain ⟨strong, spread⟩ := strong _ precise.nearCutoff_cutFn
  refine .of_coupledWith (hn.toParams.trialParams one_le) strong spread hν coupled matrix_le (le_trans ?_ prob_le)
    (sure_text hn pair sure _)
  gcongr _ + (?_ : ℝ) * _
  exact_mod_cast Nat.le_add_right ..

end CombNumbers

omit [∀ x, Enc (O x)] in
theorem CombNumbers.sure_combTrial (hn : CombNumbers n q r h ε δ b P η rs) {ans : AllowedAnswers (askSig I O)}
    (sure : ∀ a, (t a).Sure (AllowedAnswers.add (S := drawSig n) drawAns ans) (a.Solved r)) {x}
    (pair : TrialPair b x.1 x.2) :
    (combTrial r t δ b η rs l x).Sure (AllowedAnswers.add (S := coinSig) ⊤ ans) (trialAns b x) :=
  (CombNumbers.sure_text hn pair sure _).mono fun _ => WellFormed.vector

/-- (Correctness) holds in every run with answers that the oracle gives. -/
theorem IsCombining.sure_solved {Tr : Type} {𝒦 : Input n q → PMF Tr} {res per}
    (h𝒦 : IsCombining r h ϱ rs δ 𝒦 res per) (steps : CombSteps bd l t)
    (dist : ∀ a, (t a).Dist (idealLaws n (𝒪.clip bd)) ((𝒦 a).map res)) (a) :
    (t a).Sure (orcAns n (𝒪.clip bd)) (a.Solved r) := by
  intro o out c hc
  obtain ⟨τ, hτ, e⟩ := (PMF.mem_support_map_iff ..).1 (mem_support_of_out (steps.asks a) (dist a) out)
  exact (h𝒦.sound a τ hτ c (e.trans hc)).imp_right (·.2)

/-- P02 Proposition A.4 for Proposition 11.5. The procedure `t` makes uniform choices and queries; `l` bounds its number
of steps on every run; with the oracle `𝒪` it is the combining procedure `𝒦`. -/
theorem IsCombining.coinTrial {Tr : Type} [Countable Tr] {𝒦 : Input n q → PMF Tr} {res per}
    (h𝒦 : IsCombining r h ϱ rs δ 𝒦 res per) (steps : CombSteps bd l t) (hn : CombNumbers n q r h ε δ b P η rs)
    (dist : ∀ a, (t a).Dist (idealLaws n (𝒪.clip bd)) ((𝒦 a).map res)) (pair : TrialPair b B s) :
    CoinTrial bd 𝒪 (combTrial r t δ b η rs l (B, s)) ε b P (0.4 * δ) (trialBound cT n m δ (ups η rs B s)) B s True :=
  hn.coinTrial pair steps.runs (h𝒦.sure_solved steps dist) dist (h𝒦.toCombines.scheme_sound (hn.numbers pair))
    fun _ hT => (h𝒦.isStrong_ctrialWith hn.toParams pair hT).imp_right fun spread _ => spread

end QL.P02

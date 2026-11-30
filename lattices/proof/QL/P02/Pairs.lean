/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Coins.Text
public import QL.P02.PairsTrial.Basic
import QL.P02.PairsTrial.Trial
import QL.P02.CoinsTime.Time
import Mathlib.MeasureTheory.Function.Floor
import QL.P02.Probe.Properties
import QL.Gauss.Family.Score
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Closure
import QL.Poly.Tactic.Reuse.Keep
import QL.P02.Trial.Perturb
import QL.Data.ZModule.Vectors
import QL.Lattice.Smoothing.Bounds
import QL.Data.Real.Fun
import QL.Prob.Measure.Bounded
import QL.Analysis.Matrix.Projector
import QL.LinAlg.Form.Rational
import QL.Prob.Distance.Score
import QL.Lattice.Reduce.Reduced
import QL.Prob.Measure.Interval
import QL.Prob.Coupling.Measure
import QL.Data.Matrix.Definite

/-! # Paper 2, Theorem 17.2: the algorithm with random bits -/

public section

namespace QL.P02.Rand

open InnerProductSpace (gramSchmidt)
open Euclid Module Real Submodule Matrix End MeasureTheory Alg
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder

/-! ## Appendix A.3: the trial with rational numbers, and its coupling with the idealized trial -/

section
variable {n : ℕ}

/-! ### The query procedure for two nearby widths -/

section
variable {B : QMat n} {s : ℚ} {σ σ' : ℝ} {valid : IMat n → PMF (Option (QVec n))}

/-- `2π ⟨X₁, X₁ + Id/r⟩` for `X₁ = (U₁/σ - Id)/r`. -/
@[expose] noncomputable def tauAt (σ : ℝ) (U : QMat n) : ℝ :=
  2 * π * inner ℝ (ofMat ((rW n)⁻¹ • (σ⁻¹ • matR U - 1))) (ofMat ((rW n)⁻¹ • (σ⁻¹ • matR U - 1)) + ofMat ((rW n)⁻¹ • 1))

theorem tauAt_eq (hn : 1 ≤ n) (σ : ℝ) (U : QMat n) : tauAt σ U = (scoreAt σ U).trace + n ^ 2 := by
  rw [tauAt, scoreAt_eq_score, ← trace_score hn, ofMat_smul, ofMat_smul, ofMat_sub, smul_sub, sub_add_cancel]

theorem abs_trace_le_mul_frob (A : RMat n) : |A.trace| ≤ n * frob A := by
  grw [abs_trace_le_frob, Fintype.card_fin, sqrt_natCast_le]

/-- The expectation exists, and it is at most `C n³` by Lemma 14.2 (c). -/
theorem ex_abs_tauAt_le (h : ProbeInput B s σ) : (noiseLaw n s σ).HasEx (fun U => |tauAt σ U|) ∧
    ((noiseLaw n s σ).expectation fun U => |tauAt σ U|) ≤ 143 * n ^ 3 := by
  have score := hasEx_frob_score h
  have le (U : QMat n) : |tauAt σ U| ≤ n * frob (scoreAt σ U) + n ^ 2 := by
    grw [tauAt_eq h.one_le, abs_add_le, abs_trace_le_mul_frob, abs_sq]
  have hasEx : (noiseLaw n s σ).HasEx fun U => |tauAt σ U| :=
    .of_le (g := fun U => n * frob (scoreAt σ U) + n ^ 2) (by bdd) fun U _ => (abs_abs _).trans_le (le U)
  have mean := ex_frob_le h (X := Set.univ) zero_le_one ((PMF.pr_le_one ..).trans_eq (one_pow 2).symm)
  rw [Set.indicator_univ, mul_one] at mean
  refine ⟨hasEx, ?_⟩
  calc _ ≤ n * (noiseLaw n s σ).expectation (fun U => frob (scoreAt σ U)) + n ^ 2 := PMF.ex_le_affine fun U _ => le U
    _ ≤ 143 * n ^ 3 := by
        grw [mean]
        logs [h.one_le]

/-- PAPER. P02 Appendix A.3: `2π E|⟨X₁, X₁ + Id/r⟩| ≤ C n³`. -/
theorem ex_abs_inner_le (h : ProbeInput B s σ) :
    let X₁ (U₁ : QMat n) := ofMat ((rW n)⁻¹ • (σ⁻¹ • matR U₁ - 1))
    2 * π * ((noiseLaw n s σ).expectation fun U₁ => |inner ℝ (X₁ U₁) (X₁ U₁ + ofMat ((rW n)⁻¹ • 1))|) ≤
      143 * n ^ 3 := by
  refine le_of_eq_of_le ?_ (ex_abs_tauAt_le h).2
  simp only [tauAt, abs_mul (2 * π), abs_of_pos two_pi_pos, PMF.ex_const_mul]

/-- Lemma 5.7 for the indicator function of `A`: the derivative with respect to `ln σ` is at most `C n³`. -/
theorem exists_hasDerivAt_pr_noise (A : Set (QMat n)) (h : ProbeInput B s σ) :
    ∃ d, HasDerivAt (fun σ => (noiseLaw n s σ).prob A) d σ ∧ |σ * d| ≤ 143 * n ^ 3 := by
  have mem := (toMS '' A).indicator_one_mem_Icc
  have indicator (U : QMat n) : (toMS '' A).indicator (1 : MS n → ℝ) (toMS U) = A.indicator 1 U := by
    by_cases U ∈ A <;> simp [toMS_injective.mem_set_image, *]
  obtain ⟨F', -, hF⟩ := hasDerivAt_noise_ex h.one_le h.pos mem
  obtain ⟨deriv, formula⟩ := hF σ h.sigma_pos
  simp only [indicator, PMF.ex_indicator_one] at deriv formula
  set μ := noiseLaw n s σ
  have trace : μ.HasEx fun U => (scoreAt σ U).trace :=
    ((hasEx_frob_score h).bdd_mul (.const n)).of_le fun U _ => abs_trace_le_mul_frob _
  have cov := PMF.abs_cov_le_ex_abs A.indicator_one_mem_Icc trace (-n ^ 2)
  simp only [PMF.cov, sub_neg_eq_add, ← tauAt_eq h.one_le, PMF.ex_indicator_one] at cov
  exact ⟨F' σ, deriv, formula ▸ cov.trans (ex_abs_tauAt_le h).2⟩

/-- PAPER. P02 Appendix A.3: by Lemma 5.7, the distributions of `U₁` for the widths `σ` and `σ'` are within
`C n³ |ln (σ'/σ)|`. -/
theorem tv_noiseLaw_le (h : ProbeInput B s σ) (h' : ProbeInput B s σ') :
    (noiseLaw n s σ).totalVariation (noiseLaw n s σ') ≤ 143 * n ^ 3 * |log (σ' / σ)| := by
  refine PMF.tv_le_of_hasDerivAt_scale h.sigma_pos h'.sigma_pos fun A l hl => ?_
  have increasing : Monotone fun l => σ * exp l := exp_monotone.const_mul h.sigma_pos.le
  have between : σ * exp l ∈ Set.uIcc σ σ' := by
    simpa [exp_log (div_pos h'.sigma_pos h.sigma_pos), mul_div_cancel₀ _ h.sigma_pos.ne'] using
      increasing.mapsTo_uIcc hl
  obtain ⟨lower, upper⟩ := Set.uIcc_subset_Icc ⟨h.le, h.le'⟩ ⟨h'.le, h'.le'⟩ between
  obtain ⟨d, outer, bound⟩ := exists_hasDerivAt_pr_noise A ⟨h.large, h.det_ne, h.pos, lower, upper⟩
  simp only [PMF.ex_indicator_one]
  have composed := outer.comp l ((hasDerivAt_exp l).const_mul σ)
  exact ⟨_, composed, mul_comm d _ ▸ bound⟩

theorem tv_probeLaw_le (h : ProbeInput B s σ) (h' : ProbeInput B s σ') :
    (probeLaw valid B s σ).totalVariation (probeLaw valid B s σ') ≤ 143 * n ^ 3 * |log σ - log σ'| := by
  simp only [probeLaw, course_exact]
  rw [abs_sub_comm, ← log_div h'.sigma_pos.ne' h.sigma_pos.ne']
  exact (PMF.tv_bind_left ..).trans (tv_noiseLaw_le h h')

end

/-- PAPER. P02 Appendix A.3: `‖Z‖ ≤ 0.4` if and only if `0.16 Id - Zᵀ Z` is positive semidefinite. -/
theorem posSemidef_iff_opNorm (Z : QMat n) :
    ((16 / 100 : ℚ) • (1 : QMat n) - Zᵀ * Z).PosSemidef ↔ ‖matR Z‖ ≤ 0.4 := by
  have cast : matR ((16 / 100 : ℚ) • 1 - Zᵀ * Z) =
      (0.4 : ℝ) ^ 2 • 1 - (matR Z)ᵀ * matR Z := by
    ext i j
    by_cases i = j <;> simp [Matrix.mul_apply, *]
    norm_num
  rw [← Matrix.posSemidef_map_ratCast_iff, ← matR, cast, ← Matrix.le_iff, transpose_mul_le_iff (by norm_num)]

section
variable {U : RMat n} {c d : ℝ} (h : ‖U - 1‖ ≤ 0.39) (hc : |c - 1| ≤ d) (hd : d ≤ 0.007)
include h hc hd

/-- After a small change of the width, the test is still passed. -/
theorem norm_smul_sub_one_le : ‖c • U - 1‖ ≤ 0.4 :=
  calc ‖c • U - 1‖ = ‖U - 1 + (c - 1) • U‖ := by congr 1; module
    _ ≤ ‖U - 1‖ + |c - 1| * ‖U‖ := (norm_add_le ..).trans_eq (by rw [norm_smul, norm_eq_abs])
    _ ≤ 0.39 + 0.007 * (1 + 0.39) := by grw [h, hc, hd, norm_le_of_near_one h]
    _ ≤ 0.4 := by norm_num

/-- After a small change of the width, the score function has changed little. -/
theorem norm_score_sub_le : ‖score U - score (c • U)‖ ≤ 3500 * n * d := by
  have nonneg : 0 ≤ d := (abs_nonneg _).trans hc
  have factor : score U - score (c • U) = (200 * π * n * (c - 1)) • (Uᵀ - (c + 1) • (U * Uᵀ)) := by
    rw [score, score, rW_sq, show 2 * π / (1 / (100 * n)) = 200 * π * n by rw [div_div_eq_mul_div]; ring]
    simp only [transpose_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
    module
  have sum : |c + 1| ≤ 2.007 := by num
  have second : ‖Uᵀ - (c + 1) • (U * Uᵀ)‖ ≤ 5.3 := by
    grw [norm_sub_le, norm_smul, norm_eq_abs, l2_opNorm_transpose, l2_opNorm_mul_transpose, sum,
      norm_le_of_near_one h]
    norm_num
  rw [factor, norm_smul, norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  calc 200 * π * n * |c - 1| * ‖Uᵀ - (c + 1) • (U * Uᵀ)‖ ≤ 200 * 3.15 * n * d * 5.3 := by grw [pi_lt_d2, hc, second]
    _ ≤ 3500 * n * d := by linarith [mul_nonneg (n.cast_nonneg (α := ℝ)) nonneg]

end

/-! ### Algorithm 17.3 with rational numbers -/

variable {p : ℕ} {B : List (QVec n)} {δ g g' P η s t σ' : ℚ}

theorem frob_mixQ_le (ρ : ℚ) (X Y : QMat n) (p : ℕ) :
    frob (matR (mixQ ρ X Y p) - ((π * log ρ) • matR X - log ρ • matR Y)) ≤ 2⁻¹ ^ p := by
  set k := ceilLog (absSum X + absSum Y)
  have size : (absSum X + absSum Y : ℝ) ≤ 2 ^ k := mod_cast le_two_pow_ceilLog (absSum X + absSum Y)
  have difference : matR (mixQ ρ X Y p) - ((π * log ρ) • matR X - log ρ • matR Y) =
      (QL.app _ (h := Reals.wide ρ) (p + k) - π * log ρ) • matR X -
        (QL.app _ (h := Logs.ln ρ) (p + k) - log ρ) • matR Y := by
    ext i j
    simp [mixQ, k, ceilLog_eq]
    ring
  grw [difference, frob_sub_le, frob_smul, frob_smul, app_spec, app_spec, frob_le_absSum, frob_le_absSum, ← mul_add,
    size]
  logs

theorem matR_near (σ' : ℚ) (U : QMat n) : matR (σ'⁻¹ • U - 1) = (σ' : ℝ)⁻¹ • matR U - 1 := by
  ext i j
  by_cases i = j <;> simp [*]

theorem matR_zero : matR (0 : QMat n) = 0 := Matrix.map_zero _ Rat.cast_zero

/-- The matrix `π_V R''` that is returned in step 3. -/
noncomputable abbrev tailMatQ (ρ : ℚ) (B : List (QVec n)) (σ' : ℚ) (p : ℕ) (r : Output n) : QMat n :=
  projL B * if scores r.2.isSome (σ'⁻¹ • r.1 - 1) then scoreQ ρ (projL B) (σ'⁻¹ • r.1 - 1) p else 0

theorem col_tailMatQ_mem {ρ : ℚ} (r : Output n) (j) : WithLp.toLp 2 ((matR (tailMatQ ρ B σ' p r)).col j) ∈ spanL B := by
  rw [matR, Matrix.map_mul]
  exact col_projL_mul_mem B _ j

local notation "𝜌" => ratioQ (P * η) (gsMaxSq B) s

section
variable (h : PairParams n δ g g' P η) (hB : TrialPair (2 * g) B s)
include h hB

theorem ups_eq_log : ups P η B s = log 𝜌 / 2 := by
  have nonneg : (0 : ℝ) ≤ P * η := mul_nonneg h.P_pos.le (by linarith [h.one_le_eta])
  simpa [ups, P02.ups, sPlus, ratioSq, ratioQ] using
    P02.ups_eq hB.indep (η := P * η) (mod_cast nonneg) one_pos (mod_cast scale_pos h hB)

/-- Appendix A.3: `1 ≤ σ'/σ ≤ 1 + 2^(-p)`. -/
theorem sigmaQ_spec (ht : 0 ≤ t) : s * exp (t * ups P η B s) ≤ widthApx 𝜌 s t p ∧
    widthApx 𝜌 s t p ≤ (1 + 2⁻¹ ^ p) * (s * exp (t * ups P η B s)) := by
  rw [ups_eq_log h hB, mul_comm (1 + _)]
  exact widthApx_mem (ups_mem h hB).pos.le (le_max_left ..) ht p

theorem sigmaQ_pos (ht : 0 ≤ t) : 0 < widthApx 𝜌 s t p :=
  Rat.cast_pos.1 ((mul_pos (scale_pos h hB) (exp_pos _)).trans_le (sigmaQ_spec h hB ht).1)

/-- Appendix A.3: `‖R'' - R‖_F ≤ 2^(-p)`. -/
theorem scoreQ_spec (U₁ : QMat n) :
    frob (matR (scoreQ 𝜌 (projL B) (σ'⁻¹ • U₁ - 1) p) - ups P η B s • (matR (projL B) * scoreAt σ' U₁)) ≤ 2⁻¹ ^ p := by
  refine le_of_eq_of_le (congrArg frob (congrArg _ ?_)) (frob_mixQ_le ..)
  have transpose : matR (σ'⁻¹ • U₁)ᵀ = ((σ' : ℝ)⁻¹ • matR U₁)ᵀ := by
    ext
    simp
  have factor : 2 * π / rW n ^ 2 = 200 * π * n := by
    rw [rW_sq, div_div_eq_mul_div]
    ring
  rw [sub_add_cancel, ups_eq_log h hB, scoreAt_eq_score, score, factor]
  simp only [map_smul_ringHom _ (100 * n : ℚ), map_smul_ringHom _ (n / 2 : ℚ), Matrix.map_mul, matR_near, transpose]
  simp only [eq_ratCast, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  push_cast
  module

/-- Appendix A.3: `σ' ∈ [s, 2^(2n) s]`, because `s⁺/s ≤ 2^(2n - 1)`. -/
theorem probeInput_sigmaQ (ht : 0 ≤ t) (ht' : t ≤ 1) : ProbeInput (hatB (2 * g) P η B) s (widthApx 𝜌 s t p) := by
  have range := mul_ups_mem h hB (t := t) ⟨mod_cast ht, mod_cast ht'⟩
  have inp := probeInput h hB range
  obtain ⟨lower, upper⟩ := sigmaQ_spec (p := p) h hB ht
  refine ⟨inp.large, inp.det_ne, inp.pos, inp.le.trans lower, ?_⟩
  calc _ ≤ (1 + 2⁻¹ ^ p) * (s * exp (t * ups P η B s)) := upper
    _ ≤ 2 * (s * exp (t * ups P η B s)) := by logs [inp.sigma_pos]
    _ ≤ 2 ^ (2 * n) * s := two_mul_width_le h hB range.2

/-- The returned matrix is close to the matrix that is computed with `σ'`. -/
theorem opNorm_tailMatQ_sub_le (r : Output n) :
    ‖tailMat (ups P η B s) σ' B r - matR (tailMatQ 𝜌 B σ' p r)‖ ≤ 2⁻¹ ^ p := by
  simp only [tailMat_eq, tailMatQ, scores, decide_eq_true_eq, posSemidef_iff_opNorm, matR_near]
  split_ifs
  · have idem : matR (projL B) * matR (projL B) = matR (projL B) := matR_projL B ▸ projOf_mul_self _
    change ‖_ • (matR _ * _) - _‖ ≤ _
    rw [show matR (_ * _) = matR _ * matR _ from Matrix.map_mul, ← idem, Matrix.mul_assoc, ← Matrix.mul_smul, idem,
      ← Matrix.mul_sub]
    grw [opNorm_projL_mul_le, l2_opNorm_le_frob, frob_sub_comm, scoreQ_spec h hB]
  · rw [Matrix.mul_zero, matR_zero, sub_zero, norm_zero]
    positivity

/-- The entries of the returned matrix have absolute value at most `2K`, as Lemma A.3 asks. -/
theorem abs_tailMatQ_le (r : Output n) (i j) : |matR (tailMatQ 𝜌 B σ' p r) i j| ≤ 2 * (800 * n ^ 2) := by
  have one_le : (1 : ℝ) ≤ n ^ 2 := one_le_pow₀ (by linarith [h.large_real])
  have close := (opNorm_tailMatQ_sub_le (σ' := σ') (p := p) h hB r).trans (pow_le_one₀ (by norm_num) (by norm_num))
  linarith [abs_le_l2_opNorm (matR (tailMatQ 𝜌 B σ' p r)) i j,
    opNorm_tailMat_le (σ := σ') (B := B) (ups_mem h hB) r,
    norm_le_insert (tailMat (ups P η B s) σ' B r) (matR (tailMatQ 𝜌 B σ' p r))]

/-- Appendix A.3: the logarithms of `σ` and `σ'` differ by at most `(Υ + 1) 2^(-p)`. -/
theorem abs_log_sub_le_ups {x : ℝ} (hx : 0 ≤ x) : |log (s * exp (x * ups P η B s)) -
    log (widthApx 𝜌 s ((⌊x * (2 ^ p : ℕ)⌋₊ : ℕ) / 2 ^ p) p)| ≤ (ups P η B s + 1) * 2⁻¹ ^ p := by
  have near := logNear_widthApx (ρ := 𝜌) (ups_mem h hB).pos.le (le_max_left ..) hx p
  rw [← ups_eq_log h hB] at near
  exact (abs_sub_comm ..).trans_le (near.abs_log_sub_le (mul_pos (scale_pos h hB) (exp_pos _)).ne')

/-- Appendix A.3: so they differ by at most `(2n + 1) 2^(-p)`, as `Υ ≤ 2n`. -/
theorem abs_log_sub_le {x : ℝ} (hx : 0 ≤ x) : |log (s * exp (x * ups P η B s)) -
    log (widthApx 𝜌 s ((⌊x * (2 ^ p : ℕ)⌋₊ : ℕ) / 2 ^ p) p)| ≤ (2 * n + 1) * 2⁻¹ ^ p := by
  grw [abs_log_sub_le_ups h hB hx, (ups_mem h hB).le]

/-- The matrices that are computed with `σ` and with `σ'` are close. -/
theorem opNorm_tailMat_sub_le {σ σ' d : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') (hd : |log σ - log σ'| ≤ d) (hd' : d ≤ 0.0035)
    {r : Output n} (hr : ‖σ⁻¹ • matR r.1 - 1‖ ≤ 0.39) :
    ‖tailMat (ups P η B s) σ B r - tailMat (ups P η B s) σ' B r‖ ≤ 14000 * n ^ 2 * d := by
  have nonneg : 0 ≤ d := (abs_nonneg _).trans hd
  have ratio : |σ / σ' - 1| ≤ 2 * d := by
    rw [← exp_log (div_pos hσ hσ'), log_div hσ.ne' hσ'.ne']
    exact (abs_exp_sub_one_le (by linarith)).trans (by linarith)
  have rescale : (σ / σ') • σ⁻¹ • matR r.1 = σ'⁻¹ • matR r.1 := by
    rw [smul_smul]
    congr 1
    field_simp
  have test := rescale ▸ norm_smul_sub_one_le hr ratio (by linarith)
  have score : ‖scoreAt σ r.1 - scoreAt σ' r.1‖ ≤ 3500 * n * (2 * d) := by
    rw [scoreAt_eq_score, scoreAt_eq_score, ← rescale]
    exact norm_score_sub_le hr ratio (by linarith)
  by_cases valid : r.2.isSome
  · rw [tailMat_eq, tailMat_eq, ite_eq_left ⟨valid, by linarith⟩, ite_eq_left ⟨valid, test⟩, ← smul_sub,
      ← Matrix.mul_sub, norm_smul_of_nonneg (ups_mem h hB).nonneg]
    grw [(ups_mem h hB).le, opNorm_projL_mul_le, score]
    exact le_of_eq (by ring)
  · rw [tailMat, tailMat, ite_eq_right fun e => valid e.1, ite_eq_right fun e => valid e.1, sub_self, norm_zero]
    positivity

/-- Appendix A.3: the returned matrices are close. -/
theorem frob_tailMat_sub_le {σ d : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') (hd : |log σ - log σ'| ≤ d) (hd' : d ≤ 0.0035)
    {r : Output n} (hr : ‖σ⁻¹ • matR r.1 - 1‖ ≤ 0.39) :
    frob (tailMat (ups P η B s) σ B r - matR (tailMatQ 𝜌 B σ' p r)) ≤ n * (14000 * n ^ 2 * d + 2⁻¹ ^ p) := by
  grw [frob_le_opNorm, sqrt_natCast_le, norm_sub_le_norm_sub_add_norm_sub _ (tailMat (ups P η B s) σ' B r),
    opNorm_tailMat_sub_le h hB hσ (mod_cast hσ') hd hd' hr, opNorm_tailMatQ_sub_le h hB]

/-! ### The coupling -/

variable (hp : 1000 * n * 2⁻¹ ^ p ≤ (1 : ℝ)) (ask : IMat n → PMF (Option (QVec n × (Fin n → QVec n))))

local notation "𝛶" => ups P η B s
local notation "run" => probeLaw (validPair (exact n) ask g g') (hatB (2 * g) P η B) s
local notation "𝜎" => fun j : ℕ => widthApx 𝜌 s (j / 2 ^ p) p
local notation "𝑑" => (43000 * n ^ 4 * 2⁻¹ ^ p : ℝ)
local notation "𝜖" => (43000 * n ^ 4 * 2⁻¹ ^ p + exp (-20 * n) : ℝ)

include hp in
/-- The outputs are close, unless `‖U₁/σ - Id‖ > 0.39`. -/
private theorem pr_apart_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : (run (s * exp (x * 𝛶))).prob
    {r | ¬P02.Close 𝑑 (tailMat 𝛶 (s * exp (x * 𝛶)) B r.out, none)
      (matR (tailMatQ 𝜌 B (𝜎 ⌊x * (2 ^ p : ℕ)⌋₊) p r.out), none)} ≤ exp (-20 * n) := by
  have inp := probeInput h hB (mul_ups_mem h hB hx)
  have large := h.large_real
  have far : (noiseLaw n s (s * exp (x * 𝛶))).prob {U₁ | 0.39 < ‖(s * exp (x * 𝛶))⁻¹ • matR U₁ - 1‖} ≤ exp (-20 * n) :=
    pr_noise_far_coupling inp
  have small : (2 * n + 1) * (2⁻¹ : ℝ) ^ p ≤ 0.0035 := by logs
  have total : n * (14000 * n ^ 2 * ((2 * n + 1) * 2⁻¹ ^ p) + 2⁻¹ ^ p) ≤ 𝑑 := by logs
  rw [← probeLaw_map_fst (validPair (exact n) ask g g') (hatB (2 * g) P η B), PMF.pr_map] at far
  refine le_trans (PMF.pr_mono _ fun r apart => ?_) far
  refine lt_of_not_ge fun near : ‖_‖ ≤ _ => apart ⟨le_trans ?_ total, rfl⟩
  exact frob_tailMat_sub_le h hB inp.sigma_pos (sigmaQ_pos h hB (by positivity)) (abs_log_sub_le h hB hx.1) small near

/-- The distributions of the runs with the widths `σ` and `σ'` are close. -/
private theorem tv_run_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (run (s * exp (x * 𝛶))).totalVariation (run (𝜎 ⌊x * (2 ^ p : ℕ)⌋₊ : ℚ)) ≤
      143 * n ^ 3 * ((2 * n + 1) * 2⁻¹ ^ p) := by
  have floor_le : ⌊x * (2 ^ p : ℕ)⌋₊ ≤ 2 ^ p := Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hx.2)
  grw [← abs_log_sub_le h hB hx.1]
  exact tv_probeLaw_le (probeInput h hB (mul_ups_mem h hB hx))
    (probeInput_sigmaQ h hB (by positivity) ((div_le_one (by positivity)).2 (mod_cast floor_le)))

include hp in
/-- Step 3: the number `t` of the run with rational numbers is the truncation of the number `t` of the idealized run. -/
private theorem coupled_tails : CoupledWith 𝑑 𝜖
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).bind fun t => ((run (s * exp (t * 𝛶))).map fun r =>
      ((tailMat 𝛶 (s * exp (t * 𝛶)) B r.out, none) : TrialOut n)).toMeasure)
    (realLaw ((uniformBelow (2 ^ p)).bind fun j =>
      (run (𝜎 j : ℚ)).map fun r => (tailMatQ 𝜌 B (𝜎 j) p r.out, none))) := by
  let out (j : ℕ) (r : Run n) : TrialOut n := (matR (tailMatQ 𝜌 B (𝜎 j) p r.out), none)
  have floor : Measurable fun t : ℝ => ⌊t * (2 ^ p : ℕ)⌋₊ := (measurable_id.mul_const _).nat_floor
  have truncated : realLaw ((uniformBelow (2 ^ p)).bind fun j =>
      (run (𝜎 j : ℚ)).map fun r => (tailMatQ 𝜌 B (𝜎 j) p r.out, none)) =
        (volume.restrict (Set.Icc (0 : ℝ) 1)).bind fun t =>
          ((run (𝜎 ⌊t * (2 ^ p : ℕ)⌋₊ : ℚ)).map (out ⌊t * (2 ^ p : ℕ)⌋₊)).toMeasure := by
    rw [bind_floor Nat.one_le_two_pow fun j => ((run (𝜎 j : ℚ)).map (out j)).toMeasure, realLaw_bind]
    simp only [realLaw, PMF.map_comp]
    rfl
  have total : exp (-20 * n) + 143 * n ^ 3 * ((2 * n + 1) * 2⁻¹ ^ p) ≤ 𝜖 := by
    rw [add_comm, add_le_add_iff_right]
    logs [h.large_real]
  rw [truncated]
  exact (CoupledWith.of_family _ (measurable_probeLaw (one_le_of_large h.large) (ups_mem h hB).pos _ _ _)
    (fun r => (Measurable.of_discrete (f := fun j => run (𝜎 j : ℚ) r)).comp floor) (measurable_tailOut _)
    (fun r => (Measurable.of_discrete (f := (out · r))).comp floor) (exp_pos _).le
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ => pr_apart_le h hB hp ask)
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ => tv_run_le h hB ask)).mono le_rfl total

include hp in
/-- Appendix A.3: the coupling with the idealized algorithm, for exact samples. -/
theorem coupled_pairTrial : CoupledWith (43000 * n ^ 4 * 2⁻¹ ^ p) (43000 * n ^ 4 * 2⁻¹ ^ p + exp (-20 * n))
    (pairTrial ask g g' P η B s) (realLaw (pairTrialQ (exact n) ask g g' P η p B s)) := by
  have hn := one_le_of_large h.large
  let μ (b : Bool) : Measure (TrialOut n) := bif b then (volume.restrict (Set.Icc (0 : ℝ) 1)).bind fun t =>
    ((run (s * exp (t * 𝛶))).map fun r => ((tailMat 𝛶 (s * exp (t * 𝛶)) B r.out, none) : TrialOut n)).toMeasure
    else ((run s).map fun r => ((0, headVec (2 * g) (projL B) s r.vec) : TrialOut n)).toMeasure
  let ν (b : Bool) : PMF (QOut n) := bif b then (uniformBelow (2 ^ p)).bind fun j =>
    (run (𝜎 j : ℚ)).map fun r => (tailMatQ 𝜌 B (𝜎 j) p r.out, none)
    else (run s).map fun r => (0, headVec (2 * g) (projL B) s r.vec)
  have ideal : pairTrial ask g g' P η B s = (PMF.uniformOfFintype Bool).mix μ := by
    rw [PMF.mix, Measure.sum_bool, add_comm]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    rfl
  have rational : pairTrialQ (exact n) ask g g' P η p B s = (PMF.uniformOfFintype Bool).bind ν := by
    have width (j : ℕ) := noise_exact hn s (sigmaQ_pos (t := j / 2 ^ p) (p := p) h hB (by positivity))
    simp only [pairTrialQ, exact_step, exact_orth, exact_draw, pure_bind, maxNormSq_gsFrom hB.indep, projSum_gsFrom,
      drop_gsFrom]
    refine congrArg (PMF.bind _) (funext fun b => ?_)
    cases b <;>
      simp only [ν, probeLaw, probe_exact, ← noise_exact hn s (ups_mem h hB).pos, ← width, ← PMF.bind_pure_comp] <;>
      simp only [Bind.bind, Pure.pure, PMF.bind_bind, PMF.pure_bind, Function.comp_def] <;> rfl
  rw [ideal, rational]
  refine CoupledWith.mix _ fun
    | true, _ => coupled_tails h hB hp ask
    | false, _ => .of_map ((PMF.tv_self _).trans_le (by positivity)) fun r _ => ⟨?_, rfl⟩
  simp only [QOut.real, matR_zero, sub_zero, frob_zero]
  positivity

end

/-! ### The computations take polynomial time -/

variable {Γ : Ctx} {n p : Γ.ι → ℕ} {B : ∀ i, List (QVec (n i))} {b ρ P η s σ : Γ.ι → ℚ} {X Y : ∀ i, QMat (n i)}
  {r : ∀ i, Output (n i)} {o : ∀ i, Option (QVec (n i))}

derive_poly gsTail scaled complete

@[poly] theorem poly_headVec (hn : PolyU Γ n) (hX : Poly Γ X) (hb : Poly Γ b) (hs : Poly Γ s) (ho : Poly Γ o) :
    Poly Γ fun i => headVec (b i) (X i) (s i) (o i) := by
  have : Poly Γ fun i => (o i).bind fun w => if normSq w ≤ (b i * s i) ^ 2 then some (X i *ᵥ w) else none := by poly
  refine this.congr fun i => ?_
  unfold headVec
  cases o i with
  | none => rfl
  | some w => by_cases h : normSq w ≤ (b i * s i) ^ 2 <;> simp [Option.filter, h]

derive_poly ratioQ

derive_poly absSum given (ι := Fin n), (κ := Fin n), unary n

private theorem poly_smul_sub (hb : Poly Γ b) (hs : Poly Γ s) (hX : Poly Γ X) (hY : Poly Γ Y) :
    Poly Γ fun i => b i • X i - s i • Y i :=
  Poly.matrix_sub (hX.matrix_scale hb) (hY.matrix_scale hs)

@[poly] theorem poly_mixQ (hn : PolyU Γ n) (hρ : Poly Γ ρ) (hX : Poly Γ X) (hY : Poly Γ Y) (hp : PolyU Γ p) :
    Poly Γ fun i => mixQ (ρ i) (X i) (Y i) (p i) := by
  have size : Poly Γ fun i => absSum (X i) + absSum (Y i) := by poly
  have hk : PolyU Γ fun i => p i + Nat.clog 2 ⌈absSum (X i) + absSum (Y i)⌉₊ := by poly
  exact poly_smul_sub (.approx (PolyA.pi.mul (PolyA.logRat hρ)) hk) (.approx (PolyA.logRat hρ) hk) hX hY

/-- Appendix A.3: the test in step 3 is decided in polynomial time. -/
theorem poly_scores {ψ : Γ.ι → Bool} (hn : PolyU Γ n) (hψ : Poly Γ ψ) (hX : Poly Γ X) :
    Poly Γ fun i => scores (ψ i) (X i) := by
  poly [scores]

theorem poly_scoreQ (hn : PolyU Γ n) (hρ : Poly Γ ρ) (hX : Poly Γ X) (hY : Poly Γ Y) (hp : PolyU Γ p) :
    Poly Γ fun i => scoreQ (ρ i) (X i) (Y i) (p i) := by
  poly [scoreQ]

theorem poly_projSum (hn : PolyU Γ n) (hB : Poly Γ B) : Poly Γ fun i => projSum (B i) := by
  poly [projSum]

end

/-! ## Appendix A.3: Algorithm 17.3 with random bits -/

section
variable {n p : ℕ} {S : Interface} {B : List (QVec n)} {δ g g' P η s : ℚ} {ans : AllowedAnswers (coinSig ⊞ S)}

private theorem div_mem {j : ℕ} (h : j < 2 ^ p) : (0 : ℚ) ≤ j / 2 ^ p ∧ (j / 2 ^ p : ℚ) ≤ 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast h.le)⟩

variable (h : PairParams n δ g g' P η) (hB : TrialPair (2 * g) B s)
  {ask : IMat n → Alg (coinSig ⊞ S) (Option (QVec n × (Fin n → QVec n)))}
  {ask' : IMat n → PMF (Option (QVec n × (Fin n → QVec n)))}
include h hB

/-- The form of the output. -/
structure TrialForm (g : ℚ) (B : List (QVec n)) (s : ℚ) (o : QOut n) : Prop where
  ans : trialAns (2 * g) (B, s) o
  col_mem : ∀ j, WithLp.toLp 2 ((matR o.1).col j) ∈ spanL B
  abs_le : ∀ i j, |matR o.1 i j| ≤ 2 * (800 * n ^ 2)

/-- Every judgment that is sound for the samples holds of the whole run. -/
theorem Draws.Sound.pairTrialQ {m m' : Type → Type _} [Monad m] [Monad m'] {𝒥 : Judge m m'} {D D'} (hD : D.Sound 𝒥 D')
    {ask ask'} (ha : 𝒥.Asks ask ask') :
    𝒥.J (pairTrialQ D ask g g' P η p B s) (pairTrialQ D' ask' g g' P η p B s) 8 true (TrialForm g B s) := by
  refine 𝒥.bind (hD.orth [] B) ?_
  rintro _ rfl
  iterate 4 refine hD.step_bind ?_
  refine 𝒥.bind (hD.orth _ _) ?_
  rintro _ rfl
  rw [maxNormSq_gsFrom hB.indep, projSum_gsFrom, drop_gsFrom]
  refine hD.step_bind <| 𝒥.bind (hD.draw hD.bit) fun b _ =>
    𝒥.ite (fun _ => 𝒥.bind (hD.draw (hD.bits p)) fun j hj => hD.step_bind ?_) fun _ => ?_
  · have run := hD.probePair (g := g) (g' := g') (probeInput_sigmaQ (p := p) h hB (div_mem hj).1 (div_mem hj).2) ha
    refine hD.last (hD.last (Q := fun R => TrialForm g B s (projL B * R, none))
      (hD.lastMap (hD.lastMap run fun r _ => ?_) fun _ => id) fun _ => id) fun _ => id
    exact ⟨nofun, col_tailMatQ_mem r, abs_tailMatQ_le h hB r⟩
  refine hD.last (hD.probePair (probeInput_self h hB) ha) fun r hr =>
    ⟨fun u hu => mod_cast headVec_spec h hB (hr h.pos) hu, fun j => ?_, by simp⟩
  rw [matR_zero]
  exact (spanL B).zero_mem

/-- The coupling of Appendix A.3, for the distributions of the samplers with random bits. A run has at most `8`
instructions that draw samples, each at most `n²` samples. -/
theorem coupled_pairTrialQ (hp : 8 ≤ p) :
    CoupledWith (43008 * n ^ 4 * 2⁻¹ ^ p) (43008 * n ^ 4 * 2⁻¹ ^ p + exp (-20 * n))
    (pairTrial ask' g g' P η B s) (realLaw (pairTrialQ (apxDraws n p) ask' g g' P η p B s)) := by
  have n1 : (1 : ℝ) ≤ n := mod_cast one_le_of_large h.large
  obtain hp' | coarse := le_total (1000 * n * 2⁻¹ ^ p : ℝ) 1
  swap
  · have := isProbabilityMeasure_pairTrial (ask := ask') h hB
    exact .of_one_le (coarse.trans (le_add_of_le_of_nonneg (by logs) (exp_pos _).le))
  have near : (pairTrialQ (apxDraws n p) ask' g g' P η p B s).totalVariation
      (pairTrialQ (exact n) ask' g g' P η p B s) ≤
      (8 : ℕ) * (n ^ 2 * 2⁻¹ ^ p) := ((sound_near (one_le_of_large h.large) hp).pairTrialQ h hB (nearJudge_asks ask')).1
  refine MeasureTheory.Measure.Coupled.mono ((coupled_pairTrial h hB hp' ask').of_tv near)
    (fun _ _ close => ⟨close.1.trans (by gcongr; norm_num), close.2⟩) ?_
  logs

omit hB in
/-- The hypothesis of Lemma A.3 on `ϵ`, for `p = 4n`. -/
private theorem small_error : 43008 * n ^ 4 * 2⁻¹ ^ precision n + exp (-20 * n) ≤
    0.06 * δ / (10 ^ 4 * n ^ 3 * (800 * n ^ 2) : ℝ) := by
  logs [precision, large_real h.large, h.le]

/-- By Lemma A.3 and Proposition 17.4, the procedure with random bits is a trial with parameters `(κ, 2K)`; here for
the distributions of the samplers. -/
theorem isTrial_pairTrialQ (ha : Succeeds δ ask' (PrimalDualPair n g g')) :
    IsTrial (epsOf n δ) (2 * g) P (0.06 * δ) (2 * (800 * n ^ 2)) B s
      (realLaw (pairTrialQ (apxDraws n (precision n)) ask' g g' P η (precision n) B s)) := by
  have hp : 8 ≤ precision n := le_trans (by decide) (Nat.mul_le_mul_left 4 h.large)
  obtain ⟨params, strong⟩ := isStrong_pairTrial h.large h.pos h.pos' h.le h.le_one rfl
    (𝒪 := fun X => ask' (X.map Rat.num))
    (by simpa only [success_Wn, Matrix.map_num_intCast, Succeeds] using ha) h.le_pow
    ⟨h.le_P, h.P_le⟩ ⟨h.le_eta, h.eta_le⟩ hB
  simp only [Matrix.map_num_intCast] at strong
  have form : ∀ o ∈ (pairTrialQ (apxDraws n (precision n)) ask' g g' P η (precision n) B s).support,
      TrialForm g B s o :=
    ((sound_dist (p := precision n) _).pairTrialQ h hB (hasLaws_ask ask').asks).2
  refine (strong.perturb params ?_ ?_ ?_
    ((coupled_pairTrialQ h hB hp).mono (le_add_of_nonneg_right (exp_pos _).le) le_rfl) (small_error h)).1
  · exact ae_realLaw_of_support fun o ho => (form o ho).col_mem
  · exact ae_realLaw_of_support fun o ho u hu => mod_cast (form o ho).ans u hu
  · exact ae_realLaw_of_support fun o ho => (form o ho).abs_le

theorem sure_pairTrialQ : (pairTrialQ (coinDraws S n p) ask g g' P η p B s).Sure ans (trialAns (2 * g) (B, s)) :=
  fun o ho => ((sound_sure.pairTrialQ h hB (asks_sure ask)).sure o ho).ans

theorem calls_pairTrialQ {ok : S.Query → Prop} (ha : ∀ H, Query H → Calls ans (ask H) ok) :
    Calls ans (pairTrialQ (coinDraws S n p) ask g g' P η p B s) ok := (sound_tame.pairTrialQ h hB (asks_calls ha)).asks

end

/-- Appendix A.3: sizes and running time of Algorithm 17.3. -/
theorem brisk_pairTrialQ {Γ : Ctx} {n p : Γ.ι → ℕ} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {B : ∀ i, List (QVec (n i))} {δ g g' P η s : Γ.ι → ℚ} {ans : ∀ i, AllowedAnswers (S i)} (hn : PolyU Γ n)
    (hp : PolyU Γ p) (hB : Poly Γ B) (hg : Poly Γ g) (hg' : Poly Γ g') (hP : Poly Γ P) (hη : Poly Γ η) (hs : Poly Γ s)
    (par : ∀ i, PairParams (n i) (δ i) (g i) (g' i) (P i) (η i)) (pair : ∀ i, TrialPair (2 * g i) (B i) (s i))
    {ask : ∀ i, IMat (n i) → Alg (coinSig ⊞ S i) (Option (QVec (n i) × (Fin (n i) → QVec (n i))))}
    (h : Quick Γ ans ask) :
    Brisk Γ (fun i => anyBits (ans i)) fun i =>
      pairTrialQ (coinDraws (S i) (n i) (p i)) (ask i) (g i) (g' i) (P i) (η i) (p i) (B i) (s i) := by
  refine brisk_bind (.inl (brisk_orthText hn .nil .nil (fun _ => rfl) hB)) (fun _ => (sound_sure.orth _ _).sure) <|
    Feas.step_let (by poly) <| Feas.step_let (by poly) <| Feas.step_let (by poly) <|
    Feas.step_let (by poly [poly_projSum]) <|
    brisk_bind (.inl (brisk_orthText (by poly) hB.weaken⁺ (by poly) (fun z => z.1.1.1.1.2.2) (by poly)))
      (fun _ => (sound_sure.orth _ _).sure) <| Feas.step_let (by poly [ofCols]) ?_
  enter G hG found, x hx norm, ρ hρ ratio, a ha short, πV hπ proj, T hT tail, M hM basis
  have largest i : x i = gsMaxSq (B i) := by rw [norm, found, maxNormSq_gsFrom (pair i).indep]
  have hat i : M i = hatB (2 * g i) (P i) (η i) (B i) := by
    rw [basis, tail, found, drop_gsFrom, short, largest, hatB, complete]
  refine .bind (brisk_draw brisk_bit) <| .ite (by poly)
    (brisk_bind (brisk_draw (brisk_bits (by poly))) (fun _ => (sound_sure.draw (sound_sure.bits _)).sure) ?_) ?_
  · enter bit hbit drawn, tails, j hj digits
    refine Feas.step_let (poly_widthApx hρ hs (by poly) hp fun i =>
      abs_le.2 ⟨by linarith [(div_mem (digits i)).1], (div_mem (digits i)).2⟩) ?_
    enter σ' hσ' width
    have input (i) : ProbeInput (M i) (s i) (σ' i) := by
      rw [hat, width, ratio, largest]
      exact probeInput_sigmaQ (par i) (pair i) (div_mem (digits i)).1 (div_mem (digits i)).2
    have run := brisk_probePair hn hp hM hg hg' hs hσ' input (fun i => (par i).pos) (fun i => (par i).pos') h
    refine .bind (.bind (.bind (.bind run (.bind (.step _ (by poly)) (.pure (by poly))))
      (.bind (.step _ ?_) (.pure (by poly)))) (.step _ ?_)) (.step _ (by poly))
    · exact poly_scores hn.weaken Poly.var.fst Poly.var.snd
    · poly [poly_scoreQ]
  · enter bit hbit drawn, heads
    have input (i) : ProbeInput (M i) (s i) (s i) := hat i ▸ probeInput_self (par i) (pair i)
    have run := brisk_probePair hn hp hM hg hg' hs hs input (fun i => (par i).pos) (fun i => (par i).pos') h
    exact .bind run (.step _ (by poly))

/-! ## Theorem 17.2 -/

variable {n : ℕ} {B : QMat n} {g g' δ : ℚ}

section
variable (h : Range n δ)
include h

/-- `η_ε(ℤ) ≤ η̂ ≤ 2 η_ε(ℤ)` -/
private theorem parEta_mem :
    (parEta n δ : ℝ) ∈ Set.Icc (integerSmoothing (epsOf n δ)) (2 * integerSmoothing (epsOf n δ)) := by
  obtain ⟨le_eta, eta_le⟩ := etaZ_epsOf h
  have one_le : 1 ≤ (n / δ : ℝ) := by linarith [h.le_ratio]
  obtain ⟨le_clog, clog_lt⟩ := ceilLog_rat_bounds (q := n / δ) (mod_cast one_le)
  rw [ceilLog_eq] at le_clog clog_lt
  push_cast at le_clog clog_lt
  have log_large : 9 ≤ logb 2 (n / δ) := h.le_logb
  rw [parEta, Rat.cast_natCast]
  generalize Nat.clog 2 ⌈n / δ⌉₊ = k at *
  have root_le : ((2 ^ 17 * k).sqrt : ℝ) ^ 2 ≤ 2 ^ 17 * k := mod_cast Nat.sqrt_le' (2 ^ 17 * k)
  have le_root : (2 : ℝ) ^ 17 * k ≤ ((2 ^ 17 * k).sqrt + 1) ^ 2 := mod_cast (Nat.lt_succ_sqrt' (2 ^ 17 * k)).le
  have large : (100 : ℝ) + 1 ≤ (2 ^ 17 * k).sqrt + 1 := le_of_sq_le_sq (by linarith) (by positivity)
  exact ⟨le_of_sq_le_sq (by nlinarith) (by positivity), le_of_sq_le_sq (by nlinarith) (by positivity)⟩

/-- `P ∈ [1, 2] · 16 √n g_*` -/
private theorem parP_mem (hg' : 0 < g') : (parP n g' : ℝ) ∈ Set.Icc (16 * √n * g') (32 * √n * g') := by
  constructor <;> logs [parP, real_sqrt_le_nat_sqrt_succ (a := n), nat_sqrt_le_real_sqrt (a := n), h.one_le_sqrt]

omit h in
/-- PAPER. P02, before Algorithm 17.3: rational numbers `P` and `η̂` as required, for `1 ≤ g g_* ≤ 2^n`. -/
theorem pairParams (h : Range n δ) (hg : 0 < g) (hg' : 0 < g') (inside : ¬(g * g' < 1 ∨ 2 ^ n < g * g')) :
    PairParams n δ g g' (parP n g') (parEta n δ) where
  __ := h
  pos := hg
  pos' := hg'
  one_le := not_lt.1 (not_or.1 inside).1
  le_pow := not_lt.1 (not_or.1 inside).2
  le_P := (parP_mem h hg').1
  P_le := (parP_mem h hg').2
  le_eta := (parEta_mem h).1
  eta_le := (parEta_mem h).2

/-- The last step in the proof of Theorem 17.2: from the smoothing filtration to the successive minima, by
Lemma 3.9 (b), as `η_ε(ℤ)² ≤ C lg (n/δ)` and `512 √C ≤ C`. -/
private theorem approx_of_approxSmooth (hg : 0 < g) (hg' : 0 < g') (hB : B.det ≠ 0) {v : List (QVec n)} {γ : ℝ}
    (hv : ApproxSmooth (epsOf n δ) (Common.latticeOf B) γ (fam v)) (le : γ ≤ 512 * √n * g * g') :
    ApproxSmooth (epsOf n δ) (Common.latticeOf B) (512 * √n * g * g') (fam v) ∧
      ApproxMinima (Common.latticeOf B) (cPair * √(n * logb 2 (n / δ)) * g * g') (fam v) := by
  have eta_sq_le : integerSmoothing (epsOf n δ) ^ 2 ≤ cPair * logb 2 (n / δ) :=
    (etaZ_epsOf h).2.trans (by logs [cPair, h.le_logb])
  have const_le : 512 * √cPair ≤ cPair := by logs [cPair]
  refine ⟨hv.mono le, ((hv.mono le).approxMinima h.eps_pos h.eps_lt_one (full_ratLat hB).isLattice).mono ?_⟩
  calc 512 * √n * g * g' * integerSmoothing (epsOf n δ) ≤ 512 * √n * g * g' * √(cPair * logb 2 (n / δ)) := by
        grw [le_sqrt_of_sq_le eta_sq_le]
    _ = 512 * √cPair * √(n * logb 2 (n / δ)) * g * g' := by
        rw [sqrt_mul cPair.cast_nonneg, sqrt_mul n.cast_nonneg]
        ring
    _ ≤ cPair * √(n * logb 2 (n / δ)) * g * g' := by grw [const_le]

end

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X Y : Submodule ℤ F} {b : Fin n → F} {ε s : ℝ}
  {j : Fin n}
open InnerProductSpace

/-- The least index `j` with `L' ⊆ span (b_1, …, b_j)`, for a sublattice `L' ≠ 0`. -/
private theorem exists_least_index (hb : IsBasis b X) (le : Y ≤ X) {x : F} (hx : x ∈ Y) (ne : x ≠ 0) :
    ∃ j, (∀ y ∈ Y, y ∈ span ℝ (b '' Set.Iic j)) ∧ ¬∀ y ∈ Y, y ∈ span ℝ (b '' Set.Iio j) := by
  have last {y} (hy : y ∈ Y) (ne : y ≠ 0) : ∃ l, ⟪gramSchmidt ℝ b l, y⟫_ℝ ≠ 0 ∧ y ∈ span ℝ (b '' Set.Iic l) := by
    obtain ⟨l, -, z, z0, coeff, mem⟩ :=
      exists_inner_gramSchmidtVector_eq_int ((spannedLattice_eq_span_univ b).le (hb.spannedLattice_eq.ge (le hy))) ne
    exact ⟨l, by simp [coeff, z0, hb.gramSchmidtVector_ne_zero l], mem⟩
  obtain ⟨j, ⟨y, hy, inner_ne⟩, top⟩ :=
    Set.exists_max_image {l | ∃ y ∈ Y, ⟪gramSchmidt ℝ b l, y⟫_ℝ ≠ 0} id (Set.toFinite _)
    ((last hx ne).imp fun _ h => ⟨x, hx, h.1⟩)
  refine ⟨j, fun y hy => ?_, fun all => inner_ne (inner_gramSchmidtVector_eq_zero (all y hy))⟩
  obtain rfl | ne := eq_or_ne y 0
  · exact zero_mem _
  obtain ⟨l, inner_ne, mem⟩ := last hy ne
  exact span_mono (Set.image_mono (Set.Iic_subset_Iic.2 (top l ⟨y, hy, inner_ne⟩))) mem

/-- The orthogonal projection onto `ℝ b̃_j` maps a lattice vector `y` of `span (b_1, …, b_j)` to an integer multiple of
`b̃_j`, which is `0` only if `y ∈ span (b_1, …, b_(j-1))`. -/
private theorem exists_proj_eq (hb : IsBasis b X) {y : F} (hy : y ∈ X) (mem : y ∈ span ℝ (b '' Set.Iic j)) :
    ∃ z : ℤ, (ℝ ∙ gramSchmidt ℝ b j).starProjection y = z • gramSchmidt ℝ b j ∧
      (z = 0 → y ∈ span ℝ (b '' Set.Iio j)) := by
  obtain rfl | ne := eq_or_ne y 0
  · exact ⟨0, by simp, fun _ => zero_mem _⟩
  obtain ⟨l, -, z, z0, coeff, last⟩ :=
    exists_inner_gramSchmidtVector_eq_int ((spannedLattice_eq_span_univ b).le (hb.spannedLattice_eq.ge hy)) ne
  obtain lt | rfl | lt := lt_trichotomy l j
  · have earlier := span_mono (Set.image_mono (Set.Iic_subset_Iio.2 lt)) last
    exact ⟨0, by simp [starProjection_singleton, inner_gramSchmidtVector_eq_zero earlier], fun _ => earlier⟩
  · refine ⟨z, ?_, fun zero => absurd zero z0⟩
    simp [starProjection_singleton, coeff, hb.gramSchmidtVector_ne_zero l, ← Int.cast_smul_eq_zsmul ℝ]
  · rw [inner_gramSchmidtVector_eq_zero (span_mono (Set.image_mono (Set.Iic_subset_Iio.2 lt)) mem)] at coeff
    simp [z0, hb.gramSchmidtVector_ne_zero l] at coeff

/-- If `j` is the least index with `L' ⊆ span (b_1, …, b_j)`, then the orthogonal projection onto the line `ℝ b̃_j` maps
`L'` onto `i ℤ b̃_j` for an integer `i ≥ 1`. -/
private theorem exists_img_proj_eq (hb : IsBasis b X) (le : Y ≤ X) (mem : ∀ y ∈ Y, y ∈ span ℝ (b '' Set.Iic j))
    (least : ¬∀ y ∈ Y, y ∈ span ℝ (b '' Set.Iio j)) :
    ∃ i : ℤ, 1 ≤ i ∧ linearImage ((ℝ ∙ gramSchmidt ℝ b j).starProjection : F →ₗ[ℝ] F) Y =
      ℤ ∙ i • gramSchmidt ℝ b j := by
  set image := linearImage ((ℝ ∙ gramSchmidt ℝ b j).starProjection : F →ₗ[ℝ] F) Y
  let multiple : ℤ →ₗ[ℤ] F := .toSpanSingleton ℤ F (gramSchmidt ℝ b j)
  have le_range : image ≤ LinearMap.range multiple := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, e, -⟩ := exists_proj_eq hb (le hy) (mem y hy)
    exact ⟨z, e.symm⟩
  obtain ⟨i, generator⟩ := (IsPrincipalIdealRing.principal (image.comap multiple)).principal
  have ne : i ≠ 0 := by
    refine fun zero => least fun y hy => ?_
    obtain ⟨z, e, earlier⟩ := exists_proj_eq hb (le hy) (mem y hy)
    have coeff : z ∈ image.comap multiple := ⟨y, hy, e⟩
    exact earlier (by simpa [generator, zero] using coeff)
  refine ⟨|i|, Int.one_le_abs ne, ?_⟩
  rw [← map_comap_eq_of_le le_range, generator, Ideal.submodule_span_eq, ← Ideal.span_singleton_abs,
    ← Ideal.submodule_span_eq, Submodule.map_span, Set.image_singleton]
  rfl

/-- In the proof of Theorem 17.2: `s ≥ η_ε(ℤ) ‖b̃_j‖`, by (Linear images) and (Rank one). -/
private theorem etaZ_mul_norm_gs_le [FiniteDimensional ℝ F] (hε : 0 < ε) (hε' : ε < 1) (hs : 0 < s) (hb : IsBasis b X)
    (le : Y ≤ X) (smooth : IsSmooth ε s Y) (mem : ∀ y ∈ Y, y ∈ span ℝ (b '' Set.Iic j))
    (least : ¬∀ y ∈ Y, y ∈ span ℝ (b '' Set.Iio j)) : integerSmoothing ε * ‖gramSchmidt ℝ b j‖ ≤ s := by
  obtain ⟨i, one_le, onto⟩ := exists_img_proj_eq hb le mem least
  have one_le : (1 : ℝ) ≤ i := mod_cast one_le
  have length : ‖i • gramSchmidt ℝ b j‖ = i * ‖gramSchmidt ℝ b j‖ := by
    rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul_of_nonneg (by positivity)]
  have ne : i • gramSchmidt ℝ b j ≠ 0 :=
    norm_pos_iff.1 (length ▸ mul_pos (by positivity) (norm_pos_iff.2 (hb.gramSchmidtVector_ne_zero j)))
  have line : IsSmooth ε (1 * s) (ℤ ∙ i • gramSchmidt ℝ b j) := smooth.of_img hε hs one_pos (hb.isLat.mono le)
    (fun x _ => by simpa using (ℝ ∙ gramSchmidt ℝ b j).norm_starProjection_apply_le x)
      (isLat_span_singleton ne) onto.le
    fun _ hy => subset_span (onto.ge hy)
  calc integerSmoothing ε * ‖gramSchmidt ℝ b j‖ ≤ integerSmoothing ε * ‖i • gramSchmidt ℝ b j‖ := by
        have eta_pos := etaZ_pos hε
        grw [length, ← one_le, one_mul]
    _ ≤ s := (isSmooth_line hε hε' hs ne).1 (one_mul s ▸ line)

/-- In the proof of Theorem 17.2: an LLL-reduced basis approximates the smoothing filtration within every `γ ≥ 2^n`. -/
theorem approxSmooth_of_isRed [FiniteDimensional ℝ F] (hε : 0 < ε) (hε' : ε ≤ 1 / 12) (hb : IsBasis b X)
    (red : IsSiegelReduced b) {γ : ℝ} (hγ : 2 ^ n ≤ γ) : ApproxSmooth ε X γ b := by
  refine ⟨⟨hb.indep, hb.mem, hb.latticeRank_eq.symm⟩, fun s hs y hy => ?_⟩
  obtain ⟨le, smooth⟩ := (isGreatest_smoothTerm hε hb.isLat hs).1
  generalize smoothTerm ε X s = L' at *
  obtain rfl | ne := eq_or_ne y 0
  · exact zero_mem _
  obtain ⟨j, mem, least⟩ := exists_least_index hb le hy ne
  refine span_mono (Set.image_mono fun l hl => ?_) (mem y hy)
  have short : (√2 ^ (j : ℕ))⁻¹ * ‖b l‖ ≤ s :=
    calc (√2 ^ (j : ℕ))⁻¹ * ‖b l‖ ≤ ‖gramSchmidt ℝ b j‖ :=
      (inv_mul_le_iff₀ (by positivity)).2 ((red.lam_mem hb j).2.2 l hl)
      _ ≤ integerSmoothing ε * ‖gramSchmidt ℝ b j‖ := le_mul_of_one_le_left (norm_nonneg _) (one_le_etaZ hε hε')
      _ ≤ s := etaZ_mul_norm_gs_le hε (by linarith) hs hb le smooth mem least
  calc ‖b l‖ ≤ √2 ^ (j : ℕ) * s := (inv_mul_le_iff₀ (by positivity)).1 short
    _ ≤ 2 ^ n * s := by
        grw [(sqrt_le_iff.2 (by norm_num) : √2 ≤ 2), j.2.le]
        exact one_le_two
    _ ≤ γ * s := by gcongr

end

private theorem trialParams' {P η : ℚ} (h : PairParams n δ g g' P η) :
    TrialParams n (epsOf n δ) (2 * g) P (6 / 100 * δ : ℚ) (2 * (800 * n ^ 2) : ℚ) := by
  convert h.trialParams (K := 2 * (800 * n ^ 2)) (by nlinarith [h.large_real]) <;> push_cast <;> norm_num

private theorem asks_trialPair {P η : ℚ} (h : PairParams n δ g g' P η) (hB : B.det ≠ 0)
    {ans : AllowedAnswers (trialSig n)} (form : ∀ q, TrialPair (2 * g) q.1 q.2 → ∀ o, ans q o → trialAns (2 * g) q o) :
    (fromTrials (2 * g) P (6 / 100 * δ) (2 * (800 * n ^ 2)) η (cols B)).Asks ans fun q => TrialPair (2 * g) q.1 q.2 :=
  have a := (fromTrials_spec (diff := False) (trialParams' h) h.le_eta (indep_cols_iff.2 hB)).asks
  fun q o => a q ((mono_of_asked fun q o => form q (a q o)).2 q o)

section
open Common
variable {I ω : Type} {O : I → Type} {step : ω → ∀ x : I, PMF (Option (O x) × ω)} {m : ω}
  {ask : IMat n → Alg (Ask I O) (Option (QVec n × (Fin n → QVec n)))}

private theorem probT_step_bind {α β : Type} [Enc α] (l) (a : α) (k : α → Alg (Ask I O) β) (P) :
    probT step ((Alg.step l a).bind k) P m = probT step (k a) P m := rfl

private theorem pairs_prob (h : Range n δ) (hg : 0 < g) (hg' : 0 < g') (hB : B.det ≠ 0)
    (ha : Serves step ask δ (PrimalDualPair n g g')) :
    probT step (pairs ask g g' δ B)
    (fun v => ¬(ApproxSmooth (epsOf n δ) (Common.latticeOf B) (512 * √n * g * g') (fam v) ∧
      ApproxMinima (Common.latticeOf B) (cPair * √(n * logb 2 (n / δ)) * g * g') (fam v))) m ≤
        .ofReal (2⁻¹ ^ (n + 2)) := by
  refine (probT_step_bind ..).trans_le ?_
  simp only [decide_eq_true_eq]
  split_ifs with outside
  · have one_le : 1 ≤ g * g' := (ha m).choose_spec.2.one_le h
    have large : 2 ^ n < g * g' := outside.resolve_left one_le.not_gt
    obtain ⟨indep, length, lattice, reduced⟩ := lll_cols hB
    have smooth := approxSmooth_of_isRed h.eps_pos h.eps_le' ⟨indep, lattice⟩ reduced (γ := g * g')
      (length.symm ▸ mod_cast large.le)
    refine ((sound_st (p := 0).reduce hB).stLaw _).trans ((PMF.tsum_pure_mul ..).trans_le (iSup_le fun m => ?_))
    refine probT_pure (cols_redOf hB ▸ not_not.2 (approx_of_approxSmooth h hg hg' hB smooth ?_))
    logs [h.large_real]
  have par := pairParams h hg hg' outside
  let L : Laws (trialSig n) := fun q => {ν | ∃ ask', Succeeds δ ask' (PrimalDualPair n g g') ∧
    ν = pairTrialQ (apxDraws n (precision n)) ask' g g' (parP n g') (parEta n δ) (precision n) q.1 q.2}
  have trial B s (hp : TrialPair (2 * g) B s) : ∀ μ ∈ L (B, s), IsTrial (epsOf n δ) (2 * g : ℚ) (parP n g')
      (6 / 100 * δ : ℚ) (2 * (800 * n ^ 2) : ℚ) B s (realLaw μ) := by
    rintro _ ⟨ask', ha, rfl⟩
    convert isTrial_pairTrialQ par hp ha <;> push_cast <;> norm_num
  have asked := asks_trialPair par hB (ans := L.ans) fun q hp _ ⟨μ, mem, out⟩ => (trial _ _ hp μ mem).trialAns out
  refine (probT_subst_le (t := fromTrials ..) (L := L) (fun q out m => ?_) _).trans
    ((prob_mono fun v _ bad good => bad ?_).trans
      ((fromTrials_spec (trialParams' par) par.le_eta (indep_cols_iff.2 hB)).stateful par.eta_le L
        fun q hp μ hμ => ⟨trial _ _ hp μ hμ, False.elim⟩))
  · obtain ⟨ask', law, succeeds⟩ := ha m
    -- After Theorem B: a run makes at most one query, so it sees the oracle in one state only.
    exact ⟨_, ⟨ask', succeeds, rfl⟩, (sound_st.pairTrialQ par (asked q out) law.asks).stLaw⟩
  · exact approx_of_approxSmooth h hg hg' hB (lat_eq_latL B ▸ good) (mod_cast par.eight_mul_le)

end

section
variable {Γ : Ctx} {n : Γ.ι → ℕ} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {B : ∀ i, QMat (n i)}
  {g g' δ : Γ.ι → ℚ} {ans : ∀ i, AllowedAnswers (S i)}

@[poly] theorem polyU_precision (hn : PolyU Γ n) : PolyU Γ fun i => precision (n i) := by unfold precision; poly

derive_poly parP parEta given unary n

private theorem brisk_trials {P η : Γ.ι → ℚ} (hn : PolyU Γ n) (hB : Poly Γ B) (hg : Poly Γ g) (hg' : Poly Γ g')
    (hδ : Poly Γ δ) (bδ : PBd Γ fun i => ⌈(δ i)⁻¹⌉₊) (hP : Poly Γ P) (hη : Poly Γ η) (det : ∀ i, (B i).det ≠ 0)
    (par : ∀ i, PairParams (n i) (δ i) (g i) (g' i) (P i) (η i))
    {ask : ∀ i, IMat (n i) → Alg (coinSig ⊞ S i) (Option (QVec (n i) × (Fin (n i) → QVec (n i))))}
    (h : Quick Γ ans ask) :
    Brisk Γ (fun i => anyBits (ans i)) fun i =>
      (fromTrials (2 * g i) (P i) (6 / 100 * δ i) (2 * (800 * n i ^ 2)) (η i) (cols (B i))).subst
        (S := trialSig (n i)) fun q => pairTrialQ (coinDraws (S i) (n i) (precision (n i))) (ask i) (g i) (g' i)
          (P i) (η i) (precision (n i)) q.1 q.2 := by
  have boundK : PBd Γ fun i => ⌈(2 * (800 * n i ^ 2) : ℚ)⌉₊ :=
    ((PBd.const 1600).mul (hn.bd.pow 2)).of_le fun i => by logs
  have boundκ : PBd Γ fun i => ⌈(6 / 100 * δ i)⁻¹⌉₊ :=
    ((PBd.const 17).mul bδ).of_le fun i => by logs [(par i).toRange.pos]
  refine TrialsGiven.brisk_fromTrials ⟨⟨hn, by poly, hP, hη, fun i => (par i).le_eta, fun i => trialParams' (par i)⟩,
    by poly, by poly, boundK, boundκ⟩ (poly_cols_sq hB) (fun i => indep_cols_iff.2 (det i))
    ⟨fun i q hq => sure_pairTrialQ (par i) hq, fun _ _ => trivial, ?_⟩
  poly [brisk_pairTrialQ]

end

open Common in
/-- What Theorem 17.2 claims of its algorithm; the procedure `ask` stands for the oracle, which may be stateful. -/
structure PairsClaims : Prop where
  wins : ∀ {n : ℕ} {B : QMat n} {δ g g' : ℚ} {I ω : Type} {O : I → Type} {step : ω → ∀ x, PMF (Option (O x) × ω)}
    {m ask}, Range n δ → 0 < g → 0 < g' → B.det ≠ 0 → Serves step ask δ (PrimalDualPair n g g') →
    probT step (pairs ask g g' δ B)
      (fun v => ¬(ApproxSmooth (epsOf n δ) (Common.latticeOf B) (512 * √n * g * g') (fam v) ∧
      ApproxMinima (Common.latticeOf B) (cPair * √(n * logb 2 (n / δ)) * g * g') (fam v))) m ≤ .ofReal (2⁻¹ ^ (n + 2))
  calls : ∀ {n : ℕ} {B : QMat n} {δ g g' : ℚ} {S : Interface} {ans : AllowedAnswers (coinSig ⊞ S)} {ask ok},
    Range n δ → 0 < g → 0 < g' → B.det ≠ 0 → (∀ H, Query H → Calls ans (ask H) ok) → Calls ans (pairs ask g g' δ B) ok
  time : ∀ {Γ : Ctx} {n : Γ.ι → ℕ} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {B : ∀ i, QMat (n i)}
    {g g' δ : Γ.ι → ℚ}
    {ans : ∀ i, AllowedAnswers (S i)} {ask}, PolyU Γ n → Poly Γ B → Poly Γ g → Poly Γ g' → Poly Γ δ →
    (PBd Γ fun i => ⌈(δ i)⁻¹⌉₊) → (∀ i, Range (n i) (δ i)) → (∀ i, (B i).det ≠ 0) → (∀ i, 0 < g i) → (∀ i, 0 < g' i) →
    Quick Γ ans ask → Brisk Γ (fun i => anyBits (ans i)) fun i => pairs (ask i) (g i) (g' i) (δ i) (B i)

/-- P02 Theorem 17.2, for the text `pairs`; `End.FiltrationFromPairs` says it of a program. -/
theorem pairs_claims : PairsClaims where
  wins := pairs_prob
  calls h hg hg' hB ha := by
    refine .step_bind ?_
    simp only [decide_eq_true_eq]
    split_ifs with outside
    · exact (sound_tame (p := 0) (pr := 0) (q := 0).reduce hB).asks.bind fun _ _ => .pure
    · have par := pairParams h hg hg' outside
      exact .step_bind <| .step_bind <| .subst (fun _ _ o => o)
        (asks_trialPair par hB fun q hp => sure_pairTrialQ par hp) fun q hp => calls_pairTrialQ par hp ha
  time hn hB hg hg' hδ bδ range det pos pos' h := by
    refine .step_let (by poly) <| .ite (by poly)
      (.bind (.inl (brisk_reduceText (by poly) (by poly) fun _ => det _)) (.pure (by poly))) <|
      .step_let (by poly) <| .step_let (by poly) ?_
    enter outside known test, inside, P hP choiceP, η hη choiceη
    refine brisk_trials hn hB hg hg' hδ bδ hP hη det (fun i => ?_) h
    rw [choiceP, choiceη]
    exact pairParams (range i) (pos i) (pos' i) (by simpa only [test i, decide_eq_true_eq] using inside i)

end QL.P02.Rand

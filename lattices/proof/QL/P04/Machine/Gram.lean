/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Machine.Machine
public import QL.P04.Machine.Sampling
import QL.P04.Explore.Estimate
import QL.P04.Hybrid.Haar
import QL.P04.Prelim.Wishart
import QL.Text.Alg.Course.Walk
import QL.Run.Texts.Repeat
import QL.P04.Machine.Rational
import QL.Gauss.Int.Law
import QL.Prob.Measure.Bounded
import QL.LinAlg.Form.Rational
public import QL.Text.Alg.Course.Meets
public import QL.LinAlg.Matrix.Inverse

/-! # Paper 4, Appendix A.5: the Wishart matrix and the draws of a repetition -/

public section

namespace QL.P04

open MeasureTheory Matrix Real Alg
open scoped MatrixOrder

variable {P : Par} {a : ℚ} {ν : ℕ} {x : Scale ℚ P.n} {Ω : Matrix (Fin x.r) (Fin x.r) ℚ} {t : Fin x.r}

/-! ## The precision -/

/-- The precision suffices for the estimation. -/
@[expose] def Par.Precise (P : Par) (ν : ℕ) : Prop := 100 * (P.lg + P.ms + P.R) ≤ ν

theorem Par.Precise.le (h : P.Precise ν) : 16 ≤ ν := by
  have ms_pos : 0 < P.ms := Par.ms_pos
  unfold Par.Precise at h
  omega

/-- The multiples of numbers that are at most `2^(-ν/8)` in the proof of Proposition A.1: a factor that is polynomial in
`m_*` and `R`. -/
theorem Par.Precise.mul_small_le (h : P.Precise ν) {c y : ℝ} (hc : c ≤ 8 * (P.ms + 1) * (P.R + 1) ^ 2)
    (y_nonneg : 0 ≤ y) (small : y ≤ 2 ^ (-(ν : ℝ) / 8)) : c * y ≤ 2 ^ (-(ν : ℝ) / 16) / 16 := by
  have enough : 100 * (P.lg + P.ms + P.R) ≤ ν := h
  have factor : 8 * (P.ms + 1) * (P.R + 1) ^ 2 ≤ (2 : ℝ) ^ ((ν : ℝ) / 16) / 16 := by
    logs [@Par.ms_pos P, @Par.n_le_R P, P.two_le_n]
  grw [hc, small, factor]
  logs

/-! ## The matrix `𝖮` and the test of change (b) -/

/-- The matrix `𝖮` that is formed from the integers `v`. -/
@[expose] def gramOf (P : Par) (ν : ℕ) (x : Scale ℚ P.n) (v : Fin P.R × Fin x.r → ℤ) : Matrix (Fin x.r) (Fin x.r) ℚ :=
  ldlRoot ν x.H * (Matrix.ofPairs fun p => (v p : ℚ) / 2 ^ ν)ᵀ * (Matrix.ofPairs fun p =>
    (v p : ℚ) / 2 ^ ν) * (ldlRoot ν x.H)ᵀ

/-- The distribution of `𝖮`. -/
@[expose] noncomputable def gramLaw (P : Par) (ν : ℕ) (x : Scale ℚ P.n) : PMF (Matrix (Fin x.r) (Fin x.r) ℚ) :=
  (PMF.pi fun _ => integerGaussian (2 ^ ν)).map (gramOf P ν x)

variable (P x Ω t) in
/-- Change (b): `𝖮` is rejected; `t` is the index of the vector of block `k`. -/
@[expose] def Rejected : Prop := Ω.det = 0 ∨ (Ω⁻¹ t t)⁻¹ < 1 ∨ ∃ l, 2 ^ 8 / 2 ^ P.n < gsSq (lowInv P x Ω) l ^ 4

variable (P x Ω t) in
/-- What the samples read if the matrix is `𝖮`. -/
@[expose] noncomputable def forms : Forms P x := ⟨inverses P x, ldlU (lowInv P x Ω), gsSq (lowInv P x Ω),
  (fun l => Ω t ((x.F.order P.k).get l)) ᵥ* lowInv P x Ω, (Ω⁻¹ t t)⁻¹⟩

theorem dist_gramHat : (gramHat P ν x (ldlRoot ν x.H)).Dist (.one luck) (gramLaw P ν x) := by
  have width : √(4 ^ ν : ℝ) = 2 ^ ν := by simpa using Real.sqrt_four_pow_mul ν 1
  have draw : (drawInt (4 ^ ν) 0).Dist (.one luck) (integerGaussian (2 ^ ν)) := .ask (by simp [Laws.one, luck, width])
  exact (Alg.Law.tab fun _ => draw).map (gramOf P ν x)

theorem gramHat_sure {ans} : (gramHat P ν x (ldlRoot ν x.H)).Sure ans fun Ω => ∃ v, Ω = gramOf P ν x v :=
  .bind' fun v _ => .step_bind (.step ⟨v, rfl⟩)

private theorem re_gramOf (v) : re (gramOf P ν x v) = re (ldlRoot ν x.H) *
    ((Matrix.ofPairs fun p => (v p : ℝ) / 2 ^ ν)ᵀ * Matrix.ofPairs fun p =>
      (v p : ℝ) / 2 ^ ν) * (re (ldlRoot ν x.H))ᵀ := by
  have entries : re (Matrix.ofPairs fun p => (v p : ℚ) / 2 ^ ν) = Matrix.ofPairs fun p => (v p : ℝ) / 2 ^ ν := by
    ext
    simp [re, Matrix.ofPairs]
  simp only [gramOf, re_mul, re_transpose, entries, Matrix.mul_assoc]

theorem posSemidef_gramOf (v) : (re (gramOf P ν x v)).PosSemidef :=
  re_gramOf v ▸ (posSemidef_transpose_mul _).conj _

theorem posDef_of_not_rejected {Ω : Matrix (Fin x.r) (Fin x.r) ℚ} (hΩ : (re Ω).PosSemidef) {t}
    (h : ¬Rejected P x Ω t) : (re Ω).PosDef :=
  hΩ.posDef_iff_det_ne_zero.2 (isUnit_det_re (Ne.isUnit fun singular => h (.inl singular))).ne_zero

theorem re_lowInv : re (lowInv P x Ω) = x.F.lowerInv P.k (re Ω) := re_inv _

theorem lowInv_posDef (hΩ : (re Ω).PosDef) : (lowInv P x Ω).PosDef :=
  Matrix.posDef_map_ratCast_iff.1 (re_lowInv ▸ Fam.posDef_lowerInv hΩ : (re (lowInv P x Ω)).PosDef)

theorem gsSq_lowInv (hΩ : (re Ω).PosDef) (l) : 0 < gsSq (lowInv P x Ω) l := gsSq_pos (lowInv_posDef hΩ) l

/-- If `𝖮` is not rejected, the numbers `δ_l` are at most 1. -/
theorem gsSq_lowInv_le (hP : P.Ok) (h : ¬Rejected P x Ω t) (l) : gsSq (lowInv P x Ω) l ≤ 1 := by
  refine le_of_pow_le_pow_left₀ four_ne_zero zero_le_one ((not_lt.1 fun long => h (.inr (.inr ⟨l, long⟩))).trans ?_)
  logs [hP.pow_le_n]

/-- The bound for `Sch_k(𝖮)`, because `Sch_k(𝖧) ≥ e_k²/2 ≥ 2`. -/
private theorem one_le_sch_top (hP : P.Ok) (hx : P.Estimable x) (ht : x.F.lev t = P.k)
    (h : (P.n / (2 * π)) • sch (Subtype.val : x.F.At P.k → _) (re x.H) ≤ (4 : ℝ) • sch Subtype.val (re Ω)) :
    1 ≤ (Ω⁻¹ t t)⁻¹ := by
  obtain ⟨j, -, hF⟩ := hx.fam
  have : Subsingleton (x.F.At P.k) := ⟨fun a b => Subtype.ext (hF.top _ _ a.2 b.2)⟩
  have entry : P.n / (2 * π) * ((re x.H)⁻¹ t t)⁻¹ ≤ 4 * ((re Ω)⁻¹ t t)⁻¹ := by
    simpa [sch_apply_self] using diag_mono h ⟨t, ht⟩
  have top : 2 ≤ ((re x.H)⁻¹ t t)⁻¹ := le_trans (by nlinarith [hP.two_le_e]) (hx.top t ht)
  have large : (4 : ℝ) ≤ P.n / (2 * π) := by logs [hP.pow_le_n]
  rw [← re_inv Ω, re_apply] at entry
  exact_mod_cast (by nlinarith : (1 : ℝ) ≤ ((Ω⁻¹ t t : ℚ) : ℝ)⁻¹)

/-- PAPER. P04 Appendix A.5, change (b): the Gram-Schmidt norm `√δ` is at most `2^(1 - n/8)` if and only if
`δ⁴ ≤ 2^(8 - n)`. -/
theorem sqrt_le_iff_kept {δ : ℚ} (hδ : 0 ≤ δ) (n : ℕ) : √δ ≤ 2 ^ (1 - n / 8 : ℝ) ↔ δ ^ 4 ≤ 2 ^ 8 / 2 ^ n := by
  exact ⟨fun short => by logs, fun kept => by logs⟩

/-- The bound for the numbers `δ_l`, by Lemma 5.2 for `4 𝖮`. -/
private theorem gsSq_lowInv_pow_le (hP : P.Ok) (hx : P.Estimable x) (hΩ : (re Ω).PosDef)
    (kept : P.Kept x.F (re x.H) ((4 : ℝ) • re Ω)) (l) : gsSq (lowInv P x Ω) l ^ 4 ≤ 2 ^ 8 / 2 ^ P.n := by
  obtain ⟨j, -, hF⟩ := hx.fam
  have scaled : re (lowInv P x Ω) = (2 ^ 2 : ℝ) • x.F.lowerInv P.k ((4 : ℝ) • re Ω) := by
    rw [re_lowInv, Fam.lowerInv, Fam.lowerInv, submatrix_smul, Pi.smul_apply, Pi.smul_apply,
      Matrix.inv_smul_of_ne four_ne_zero, smul_smul]
    norm_num
  rw [← sqrt_le_iff_kept (gsSq_lowInv hΩ l).le, ← gsSq_re, scaled, gsSq_smul (by norm_num), sqrt_mul (sq_nonneg _),
    sqrt_sq zero_le_two, sub_eq_add_neg, rpow_add two_pos, rpow_one, ← neg_div]
  gcongr
  exact Par.sqrt_gsSq_lowerInv_le hP hF.toValid hx.posDef hx.adm kept l

/-- If the Schur complements are at least `(1/4) (n/2π) Sch_i(𝖧)`, the matrix is not rejected. -/
private theorem not_rejected (hP : P.Ok) (hx : P.Estimable x) (ht : x.F.lev t = P.k) (hΩ : (re Ω).PosDef)
    (h : ∀ i ≤ P.k, (P.n / (2 * π)) • sch (Subtype.val : x.F.At i → _) (re x.H) ≤ (4 : ℝ) • sch Subtype.val (re Ω)) :
    ¬Rejected P x Ω t := by
  have kept : P.Kept x.F (re x.H) ((4 : ℝ) • re Ω) :=
    ⟨hΩ.smul four_pos, fun i hi => (h i hi.le).trans_eq (sch_smul _ four_ne_zero).symm⟩
  rintro (singular | small | ⟨l, long⟩)
  · exact (Matrix.posDef_map_ratCast_iff.1 hΩ).det_pos.ne' singular
  · exact small.not_ge (one_le_sch_top hP hx ht (h _ le_rfl))
  · exact long.not_ge (gsSq_lowInv_pow_le hP hx hΩ kept l)

/-! ## Proof of Proposition A.1: the Wishart matrix -/

variable {O : Oracle P.Query} {E : Matrix (Fin x.r) (Fin x.r) ℝ}

open Classical in
variable (P x) in
/-- The probability that a repetition with the matrix `𝖮` and exact samples counts as accepted. -/
@[expose] noncomputable def accHat (O : Oracle P.Query) (t : Fin x.r) (Ω : Matrix (Fin x.r) (Fin x.r) ℚ) : ℝ :=
  if (re Ω).PosDef ∧ ¬Rejected P x Ω t then P.acc O (hybrid P.k P.q x.F (re Ω)) else 0

theorem accHat_mem (O t Ω) : accHat P x O t Ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold accHat
  split_ifs
  exacts [Par.acc_hybrid_mem .., by simp]

/-- The distribution of `𝖤 Gᵀ G 𝖤ᵀ` is within statistical distance `R d η` of `𝒲_R(𝖧)`, where `d = r + 1` is the size,
because the density for `𝖧` is at least `(1 - η)^(d/2)` times that for `𝖤 𝖤ᵀ`. -/
private theorem tv_wishart_le {ι : Type} [Fintype ι] [DecidableEq ι] (R : ℕ) {H H' : Matrix ι ι ℝ}
    (hH : H.PosDef) {η : ℝ} (η_nonneg : 0 ≤ η) (η_le : η ≤ 1 / 2) (lower : (1 - η) • H ≤ H') (upper : H' ≤ H) :
    (wishartLaw R H').totalVariation (wishartLaw R H) ≤ R * (Fintype.card ι * η) := by
  have pos : 0 < 1 - η := by linarith
  have hH' : H'.PosDef := (hH.smul pos).of_le lower
  have density := smul_normalVec_le hH η_nonneg (by linarith) lower upper
  have root_ge : (1 - η) ^ Fintype.card ι ≤ (1 - η) ^ ((Fintype.card ι : ℝ) / 2) := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_ge pos (by linarith) (half_le_self (Nat.cast_nonneg _))
  have bernoulli : 1 + Fintype.card ι * -η ≤ (1 - η) ^ Fintype.card ι := one_add_mul_le_pow (by linarith) _
  have row : (normalVec H').totalVariation (normalVec H) ≤ Fintype.card ι * η :=
    calc _ ≤ 1 - (1 - η) ^ ((Fintype.card ι : ℝ) / 2) :=
        (tv_le_of_smul_le density).trans_eq (by rw [Real.coe_toNNReal _ (by positivity)])
      _ ≤ _ := by linarith
  rw [wishart_eq hH.posSemidef, wishart_eq hH'.posSemidef]
  calc _ ≤ (rows (Fin R) H').totalVariation (rows (Fin R) H) := Measure.tv_map_le _ _ (by fun_prop)
    _ ≤ ∑ _ : Fin R, (normalVec H').totalVariation (normalVec H) :=
        (Measure.tv_map_le _ _ (by fun_prop)).trans (Measure.tv_pi_le ..)
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left row R.cast_nonneg

private theorem map_gram (E : Matrix (Fin x.r) (Fin x.r) ℝ) :
    (gaussMat (Fin P.R) (Fin x.r)).map (fun G => E * (Gᵀ * G) * Eᵀ) = wishartLaw P.R (E * Eᵀ) := by
  have image := wi_image P.R PosSemidef.one E
  rwa [Matrix.mul_one, wishart_eq .one, ← gaussMat_eq_rows, Measure.map_map (by fun_prop) (by fun_prop)] at image

/-- `𝖤 Gᵀ G 𝖤ᵀ` is compared with `𝒲_R(𝖧)`. -/
private theorem near_wishart (hH : (re x.H).PosDef) {η : ℝ} (η_nonneg : 0 ≤ η)
    (η_le : η ≤ 1 / 2) (lower : (1 - η) • re x.H ≤ E * Eᵀ) (upper : E * Eᵀ ≤ re x.H) :
    |∫ G, P.acc O (hybrid P.k P.q x.F (E * (Gᵀ * G) * Eᵀ)) ∂gaussMat (Fin P.R) (Fin x.r) - P.accept O x.F (re x.H)| ≤
      P.R * (x.r * η) := by
  rw [← integral_map (by fun_prop) (Par.measurable_acc_hybrid x.F).aestronglyMeasurable, map_gram,
    Par.accept]
  refine (Measure.abs_integral_sub_le_tv _ _ (Par.measurable_acc_hybrid _) (fun _ => (Par.acc_hybrid_mem ..).1)
    fun _ => (Par.acc_hybrid_mem ..).2).trans ?_
  simpa using tv_wishart_le P.R hH η_nonneg η_le lower upper

/-- The integers that `⌊G⌉_ν` holds. -/
private noncomputable def roundInts (ν : ℕ) {R r : ℕ} (G : Matrix (Fin R) (Fin r) ℝ) (p : Fin R × Fin r) : ℤ :=
  round (2 ^ ν * G p.1 p.2)

private theorem measurable_roundInts {R r : ℕ} : Measurable (roundInts ν (R := R) (r := r)) :=
  .of_eval fun p => Real.measurable_round.comp (by fun_prop)

/-- `Ĝ` is compared with `⌊G⌉_ν`, by Lemma A.2. -/
private theorem near_rounded (hν : 1 ≤ ν) {R r : ℕ} {f : (Fin R × Fin r → ℤ) → ℝ}
    (hf : ∀ v, f v ∈ Set.Icc (0 : ℝ) 1) :
    |(PMF.pi fun _ => integerGaussian (2 ^ ν)).expectation f - ∫ G, f (roundInts ν G) ∂gaussMat (Fin R) (Fin r)| ≤
      R * r * (1 / 4 ^ ν) := by
  have law : (gaussMat (Fin R) (Fin r)).map (roundInts ν) =
      Measure.pi fun _ => (Common.realGaussian 1).map fun y => round (2 ^ ν * y) := by
    rw [gaussMat, Measure.map_map measurable_roundInts (by fun_prop),
      ← Measure.pi_map_pi fun _ => (Real.measurable_round.fun_comp (measurable_const_mul _)).aemeasurable]
    rfl
  rw [← integral_map measurable_roundInts.aemeasurable Measurable.of_discrete.aestronglyMeasurable, law,
    ← PMF.integral_eq_ex, PMF.toMeasure_pi, abs_sub_comm]
  refine (Measure.abs_integral_sub_le_tv _ _ .of_discrete (fun _ => (hf _).1) fun _ => (hf _).2).trans
    ((Measure.tv_pi_le ..).trans ?_)
  simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun (_ : Fin R × Fin r) _ => rounded_int hν le_rfl

/-- The Schur complements of a matrix `A' ⪰ (1 - δ) A`, if (3.5) holds for `A` and an operator `H' ⪰ H/2`. -/
private theorem sch_le_of_near {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {e : κ → ι}
    (he : e.Injective) {H H' A A' : Matrix ι ι ℝ} (hH : H.PosDef) (hA : A.PosDef) {c δ : ℝ} (hc : 0 ≤ c)
    (δ_le : δ ≤ 1 / 4) (scale : (1 / 2 : ℝ) • H ≤ H') (lower : (1 - δ) • A ≤ A') (kept : c • sch e H' ≤ sch e A) :
    c • sch e H ≤ (4 : ℝ) • sch e A' :=
  have pos : 0 < 1 - δ := by linarith
  calc c • sch e H = (2 * c) • sch e ((1 / 2 : ℝ) • H) := by
        rw [sch_smul _ one_half_pos.ne', smul_smul, mul_right_comm, mul_one_div_cancel two_ne_zero, one_mul]
    _ ≤ (2 * c) • sch e H' := smul_le_smul_of_nonneg_left (res_mono he (hH.smul one_half_pos) scale) (by positivity)
    _ ≤ (2 : ℝ) • sch e A := mul_smul (2 : ℝ) c (sch e H') ▸ smul_le_smul_of_nonneg_left kept zero_le_two
    _ ≤ (4 * (1 - δ)) • sch e A := smul_le_smul_of_nonneg_right (by linarith) (posDef_sch he hA).posSemidef.nonneg
    _ = (4 : ℝ) • sch e ((1 - δ) • A) := by rw [sch_smul _ pos.ne', smul_smul]
    _ ≤ (4 : ℝ) • sch e A' := smul_le_smul_of_nonneg_left (res_mono he (hA.smul pos) lower) zero_le_four

/-- Lemma A.4 (a) for the hybrid distributions. -/
private theorem acc_near (hF : x.F.Valid P.k) {A A' : Matrix (Fin x.r) (Fin x.r) ℝ} (hA : A.PosDef) {δ : ℝ}
    (δ_nonneg : 0 ≤ δ) (δ_le : δ ≤ 1 / 4) (lower : (1 - δ) • A ≤ A') (upper : A' ≤ (1 + δ) • A) :
    |P.acc O (hybrid P.k P.q x.F A') - P.acc O (hybrid P.k P.q x.F A)| ≤ P.ms * (2 * x.r * δ) := by
  have hA' : A'.PosDef := (hA.smul (by linarith)).of_le lower
  have := isProb_dgauss {a | x.F.lev a = P.k} hA
  have := isProb_dgauss {a | x.F.lev a = P.k} hA'
  have := isProb_hybrid (q := P.q) hF hA
  have := isProb_hybrid (q := P.q) hF hA'
  have := hF.isProb_given (q := P.q)
  have close : (hybrid P.k P.q x.F A).totalVariation (hybrid P.k P.q x.F A') ≤ 2 * Fintype.card (Fin x.r) * δ :=
    (Measure.tv_bind_le _ _ Fam.measurable_given).trans (tv_dgauss_le _ hA hA' δ_nonneg δ_le lower upper)
  simpa [abs_sub_comm] using Par.acc_close close

/-- `⌊G⌉_ν` is compared with `G`, by Lemma A.4 and (3.5). -/
private theorem near_exact (hP : P.Ok) (hx : P.Estimable x) (ht : x.F.lev t = P.k) (hν : 1 ≤ ν)
    (hE : E = re (ldlRoot ν x.H)) (scale : (1 / 2 : ℝ) • re x.H ≤ E * Eᵀ) {ζ δ : ℝ} (ζ_pos : 0 < ζ) (ζ_lt : ζ < 1)
    (hδ : δ = Fintype.card (Fin x.r) * √((11 * P.k * P.n : ℕ) / ζ) / 2 ^ ν) (δ_le : δ ≤ 1 / 4) :
    |∫ G, accHat P x O t (gramOf P ν x (roundInts ν G)) ∂gaussMat (Fin P.R) (Fin x.r) -
      ∫ G, P.acc O (hybrid P.k P.q x.F (E * (Gᵀ * G) * Eᵀ)) ∂gaussMat (Fin P.R) (Fin x.r)| ≤
        P.ms * (2 * x.r * δ) + (ζ + (P.k + 1) * exp (-P.n / 2)) := by
  obtain ⟨j, -, hF, -⟩ := hx.fam
  have δ_nonneg : 0 ≤ δ := by rw [hδ]; positivity
  have hE' : (E * Eᵀ).PosDef := (hx.posDef.smul one_half_pos).of_le scale
  have definite : ∀ᵐ G ∂gaussMat (Fin P.R) (Fin x.r), (E * (Gᵀ * G) * Eᵀ).PosDef :=
    ae_of_ae_map (by fun_prop) (map_gram E ▸ Par.ae_posDef hF hE')
  let low := ⋃ i ∈ Finset.Iic P.k,
    {A | ¬(P.n / (2 * π)) • sch (Subtype.val : x.F.At i → _) (E * Eᵀ) ≤ sch Subtype.val A}
  have rarely_low : (gaussMat (Fin P.R) (Fin x.r)).real ((fun G => E * (Gᵀ * G) * Eᵀ) ⁻¹' low) ≤
      (P.k + 1) * exp (-P.n / 2) := by
    have measurable : MeasurableSet low := Finset.measurableSet_biUnion _ fun i _ =>
      (measurableSet_loewner measurable_const (by fun_prop)).compl
    rw [← map_measureReal_apply (by fun_prop) measurable, map_gram]
    refine (measureReal_biUnion_finset_le ..).trans ?_
    simpa using Finset.sum_le_card_nsmul (Finset.Iic P.k) _ _ fun i _ =>
      Par.res_lower hF.card_le hE' Subtype.val_injective (hF.card_at (one_le_two.trans P.two_le_n) i)
  have rarely_far := ct_gauss P.one_le_k P.two_le_n hF.card_le hν ζ_pos ζ_lt hδ δ_le
  refine (Measure.abs_integral_sub_le_of_close
    ((Measurable.of_discrete (f := fun v => accHat P x O t (gramOf P ν x v))).comp measurable_roundInts)
    ((Par.measurable_acc_hybrid _).comp (by fun_prop)) (.of_forall fun _ => accHat_mem ..)
    (.of_forall fun _ => Par.acc_hybrid_mem ..) (by positivity) _ (definite.mono fun G hG good => ?_)).trans
    (add_le_add_right ((measureReal_union_le ..).trans (add_le_add rarely_far rarely_low)) _)
  obtain ⟨near, not_low⟩ := not_or.1 good
  obtain ⟨lower, upper⟩ := not_not.1 near
  let Ω := gramOf P ν x (roundInts ν G)
  have rounded : re Ω = E * ((G.map (roundP ν))ᵀ * G.map (roundP ν)) * Eᵀ := hE ▸ re_gramOf _
  replace lower : (1 - δ) • (E * (Gᵀ * G) * Eᵀ) ≤ re Ω := by
    simpa only [rounded, Matrix.mul_smul, Matrix.smul_mul] using! conj_mono lower E
  replace upper : re Ω ≤ (1 + δ) • (E * (Gᵀ * G) * Eᵀ) := by
    simpa only [rounded, Matrix.mul_smul, Matrix.smul_mul] using! conj_mono upper E
  have hΩ : (re Ω).PosDef := (hG.smul (by linarith)).of_le lower
  have accepted : ¬Rejected P x Ω t := not_rejected hP hx ht hΩ fun i hi =>
    sch_le_of_near Subtype.val_injective hx.posDef hG (by positivity) δ_le scale lower
      (not_not.1 fun fails => not_low (Set.mem_biUnion (Finset.mem_Iic.2 hi) fails))
  have counted : accHat P x O t Ω = P.acc O (hybrid P.k P.q x.F (re Ω)) := ite_eq_left ⟨hΩ, accepted⟩
  exact (congrArg (|· - _|) counted).trans_le (acc_near hF hG δ_nonneg δ_le lower upper)

/-- For `ζ = 2^(-ν/4)`, the number `δ` of Lemma A.4 (b) is at most `2^(-ν/8)`. -/
private theorem δ_small (hν : P.Precise ν) {r : ℕ} (r_le : r ≤ P.R) :
    r * √((11 * P.k * P.n : ℕ) / 2 ^ (-(ν : ℝ) / 4)) / 2 ^ ν ≤ (2 : ℝ) ^ (-(ν : ℝ) / 8) := by
  have enough : 100 * (P.lg + P.ms + P.R) ≤ ν := hν
  rw [← Par.R]
  logs

/-- The errors for the Wishart matrix are multiples of numbers that are at most `2^(-ν/8)`. -/
private theorem gram_errors_le (hν : P.Precise ν) {r : ℕ} (r_le : r ≤ P.R) {δ : ℝ} (δ_nonneg : 0 ≤ δ)
    (δ_le : δ ≤ 2 ^ (-(ν : ℝ) / 8)) : P.R * (r * (1 / 2 ^ ν)) + P.R * r * (1 / 4 ^ ν) + P.ms * (2 * r * δ) +
      2 ^ (-(ν : ℝ) / 4) ≤ (2 : ℝ) ^ (-(ν : ℝ) / 16) / 4 := by
  have scale := hν.mul_small_le (c := P.R * r) (y := 1 / 2 ^ ν) (by logs) (by positivity) (by logs)
  have entries := hν.mul_small_le (c := P.R * r) (y := 1 / 4 ^ ν) (by logs) (by positivity) (by logs)
  have hybrids := hν.mul_small_le (c := P.ms * (2 * r)) (by logs) δ_nonneg δ_le
  have exception := hν.mul_small_le (c := 1) (y := 2 ^ (-(ν : ℝ) / 4)) (by logs) (by positivity) (by logs)
  linarith

/-- The Wishart matrix (proof of Proposition A.1). -/
theorem gramLaw_near (hP : P.Ok) (hν : P.Precise ν) (hx : P.Estimable x) {t : Fin x.r}
    (ht : x.F.lev t = P.k) (O : Oracle P.Query) :
    |(gramLaw P ν x).expectation (accHat P x O t) - P.accept O x.F (re x.H)| ≤
      2 * P.k * exp (-P.n / 2) + 2 ^ (-(ν : ℝ) / 16) / 4 := by
  obtain ⟨j, -, hF, -⟩ := hx.fam
  have large := hν.le
  have η_le : (1 / 2 ^ ν : ℝ) ≤ 1 / 2 := by logs
  have ζ_lt : (2 : ℝ) ^ (-(ν : ℝ) / 4) < 1 := by logs
  have small_le : (2 : ℝ) ^ (-(ν : ℝ) / 8) ≤ 1 / 4 := by logs
  have r_le : x.r ≤ P.R := by simpa using le_of_add_le_left (Par.card_le_R hF)
  have δ_le := δ_small hν r_le
  have small := gram_errors_le hν r_le (by positivity) δ_le
  obtain ⟨lower, upper⟩ := ldlRoot_spec ν hx.posDef
  have wishart := near_wishart (O := O) hx.posDef (by positivity) η_le lower upper
  have rounded := near_rounded (by omega : 1 ≤ ν) fun v => accHat_mem O t (gramOf P ν x v)
  have exact := near_exact (O := O) hP hx ht (by omega) rfl
    ((smul_le_smul_of_nonneg_right (by linarith) hx.posDef.posSemidef.nonneg).trans lower) (by positivity) ζ_lt
    (by rw [Fintype.card_fin]) (δ_le.trans small_le)
  have levels : (P.k + 1 : ℝ) ≤ 2 * P.k := mod_cast (by linarith [P.one_le_k] : P.k + 1 ≤ 2 * P.k)
  grw [levels] at exact
  rw [gramLaw, PMF.ex_map_eq]
  grw [abs_sub_le _ _ (P.accept ..), wishart, abs_sub_le, rounded, exact]
  linarith

/-! ## The draws in a repetition, their parameters and their number -/

/-- The draws for which the procedures of Appendix A.4 are specified: `a ≥ 1`, and `s² ≥ 1`. -/
@[expose] def luckOk : luckSig.Query → Prop := Sum.elim (1 ≤ ·) (1 ≤ ·.1)

private theorem drawMod_meets : (drawMod P.q).Meets ⊤ luckOk 1 0 ⊤ := by
  walk [drawMod]
  exact one_le_two.trans P.two_le_q

/-- The number `t_l` of Lemma A.3 is the center of the pass. -/
theorem center_eq_ctr {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℤ) (l) :
    -∑ j with l < j, ldlU A l j * c j = Klein.ctr A 0 c l := by
  simp only [Klein.ctr, gsCenter, Pi.zero_apply, zero_add, sub_zero, Finset.sum_filter, neg_inj]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with lt
  · simp [ldlU, lt.ne]
  · simp [gsMu_eq_zero A (not_lt.1 lt)]

private theorem klein_meets {r : ℕ} {U} {δ : Fin r → ℚ} (pos : ∀ l, 0 < δ l) (le : ∀ l, δ l ≤ 1) :
    (klein U δ).Meets ⊤ luckOk r (r + 1) ⊤ := by
  walk [klein, Klein.pass, Meets.forEach (c := 1) (e := 0) (fun _ _ => True) trivial]
  exact (one_le_div (pos _)).2 (le _)

private theorem block_meets (V y i) : (block P x V y i).Meets ⊤ luckOk P.n (P.n + 1) ⊤ := by
  walk [block, Meets.tab (P := ⊤) (c := 1) (e := 0), drawMod_meets]

private theorem drawTri_meets : (drawTri P).Meets ⊤ luckOk ((P.k * P.n + 1) ^ 2) ((P.k * P.n + 1) ^ 2 + 1) ⊤ := by
  walk [drawTri, Meets.tab (P := ⊤) (c := 1) (e := 0), drawMod_meets] <;> simp [sq]

/-- The widths that the samples use are at least 1. -/
private structure Forms.Drawable (D : Forms P x) : Prop where
  pos : ∀ l, 0 < D.δ l
  le : ∀ l, D.δ l ≤ 1
  wide : 1 ≤ D.sch

private theorem drawable_forms (hP : P.Ok) (hΩ : (re Ω).PosSemidef) (accepted : ¬Rejected P x Ω t) :
    (forms P x Ω t).Drawable where
  pos := gsSq_lowInv (posDef_of_not_rejected hΩ accepted)
  le := gsSq_lowInv_le hP accepted
  wide := not_lt.1 fun small => accepted (.inr (.inl small))

variable (hP : P.Ok) (ha : 0 ≤ a) (hF : x.F.Valid P.k)
include ha hF

section
variable {D : Forms P x}

private theorem sampleHat_meets (hD : D.Drawable) (c) : (sampleHat P a ν x D c).Meets ⊤ luckOk P.R P.R ⊤ := by
  have count : (x.F.order P.k).length + 1 + (Fintype.card (Fin P.k) * (P.n + 1 + 1) + 1) ≤ P.R := by
    rw [Fintype.card_fin, Par.R]
    nlinarith [hF.length_order_le, P.one_le_k, P.two_le_n]
  walk [sampleHat, klein_meets hD.pos hD.le, Meets.tab (P := ⊤), block_meets]
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_add_of_le_of_nonneg hD.wide (by positivity))
  all_goals simp only [mul_add] at count ⊢; omega

private theorem queryHat_meets (hD : D.Drawable) (c) :
    (queryHat P a ν x D c).Meets ⊤ luckOk (P.m * P.R ^ 2) (P.m * P.R ^ 2) ⊤ := by
  have count : P.m * (P.R + 1) + 1 + ((P.k * P.n + 1) ^ 2 + 1) ≤ P.m * P.R ^ 2 := by logs [P.one_le_m, Par.R]
  have size : 1 * 2 ≤ P.k * P.n := Nat.mul_le_mul P.one_le_k P.two_le_n
  have blocks := Meets.tab (P := ⊤) fun _ : Fin P.k × Fin P.n => drawMod_meets (P := P)
  obtain _ | c := c <;> walk [queryHat, blocks, Meets.tab (P := ⊤) (c := P.R) (e := P.R), drawMod_meets,
    drawTri_meets, sampleHat_meets ha hF hD]
  all_goals
    simp only [Fintype.card_fin, Fintype.card_prod, Par.R, zero_add, mul_add, mul_one, mul_assoc] at count ⊢
    omega

end

include hP in
/-- A repetition makes at most `7 m_* R²` draws and calls, with allowed parameters, and as many rounds of loops. -/
theorem repeatHat_meets : (repeatHat P a ν x (inverses P x) (ldlRoot ν x.H)).Meets ⊤ (Sum.elim luckOk ⊤)
    (7 * P.ms * P.R ^ 2) (7 * P.ms * P.R ^ 2) ⊤ := by
  have gram : (gramHat P ν x (ldlRoot ν x.H)).Meets ⊤ luckOk (P.R * x.r + 1) (P.R * x.r + 1)
      fun Ω => (re Ω).PosSemidef := by
    walk [gramHat, Meets.tab (P := ⊤) (c := 1) (e := 0)]
    exacts [one_le_pow₀ (show (1 : ℚ) ≤ 4 by norm_num), posSemidef_gramOf _]
  have queries {D : Forms P x} (h : D.Drawable) := Meets.tab (P := ⊤) fun c : P.Call =>
    queryHat_meets (ν := ν) ha hF h c.1
  have count : P.R * x.r + 1 + (Fintype.card P.Call * (P.m * P.R ^ 2 + 2) + 2) ≤ 7 * P.ms * P.R ^ 2 := by
    have rank : x.r + P.n ≤ P.R := by simpa using Par.card_le_R hF
    have calls : Fintype.card P.Call * (P.m * P.R ^ 2 + 2) ≤ 4 * P.ms * P.R ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
      logs [P.one_le_m, Par.ms]
    nlinarith [P.two_le_n, Nat.le_mul_of_pos_left (P.R ^ 2) P.ms_pos]
  walk [repeatHat, repeatAt, distinguisher, Par.judge, accepted, queries,
    Meets.tab (P := ⊤) (c := 1) (e := 0)]
  any_goals simp only [mul_add] at count ⊢; omega
  next regular kept =>
  exact drawable_forms hP hΩ fun rejected => rejected.elim (by simpa using regular) (by simpa using kept)

end QL.P04

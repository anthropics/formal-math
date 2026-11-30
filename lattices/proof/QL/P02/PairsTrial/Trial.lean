/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.PairsTrial.Basic
import QL.P02.Sis.Core
import QL.Lattice.Smoothing.Closure
import QL.P02.Probe.Properties
import QL.P02.PairsTrial.Mirror
import QL.P02.Trial.Perturb
import QL.P02.Cut.Filtration
import QL.Prob.Measure.Kernel
import QL.Num.Logs.Basic
import QL.Analysis.Matrix.Projector
import QL.Prob.Measure.Interval

/-! # Paper 2, Proposition 17.4: the trial for primal-dual pairs is a strong trial -/

public section

namespace QL.P02.Rand

open Euclid Module Real Submodule Matrix End InnerProductSpace MeasureTheory Set
open scoped Matrix.Norms.L2Operator Pointwise

variable {n : ℕ} {δ g g' P η s : ℚ} {B C : List (QVec n)} {ask : IMat n → PMF (Option (QVec n × (Fin n → QVec n)))}
  {valid : IMat n → PMF (Option (QVec n))} {M : QMat n} {E : Set (IMat n)} {σ Υ : ℝ}

/-! ## Expectations of matrices -/

theorem frob_meanMat_sub_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {R R' : Ω → RMat n} [IsProbabilityMeasure μ]
    (h : Integrable (fun ω => ofMat (R ω)) μ) (h' : Integrable (fun ω => ofMat (R' ω)) μ) {c : ℝ}
    (le : ∀ᵐ ω ∂μ, frob (R ω - R' ω) ≤ c) : frob (meanMat μ R - meanMat μ R') ≤ c := by
  rw [← norm_ofMat, ofMat_sub, ofMat_meanMat h, ofMat_meanMat h', ← integral_sub h h']
  simpa [ofMat_sub] using norm_integral_le_of_norm_le_const (le.mono fun ω hω => (norm_ofMat (R ω - R' ω)).trans_le hω)

section
variable {β : Type} {μ : PMF β} {R : β → RMat n}

theorem hasEx_entry (h : μ.HasEx fun b => frob (R b)) (i j) : μ.HasEx (R · i j) :=
  h.of_le fun b _ => abs_le_frob (R b) i j

theorem frob_exMat_le (h : μ.HasEx fun b => frob (R b)) : frob (exMat μ R) ≤ μ.expectation fun b => frob (R b) := by
  let : MeasurableSpace β := ⊤
  have mean : exMat μ R = meanMat μ.toMeasure R := ext fun i j => (μ.integral_eq_ex _).symm
  have integrable := integrable_ofMat fun i j => μ.integrable_iff_summable.2 (hasEx_entry h i j)
  rw [mean, ← norm_ofMat, ofMat_meanMat integrable, ← μ.integral_eq_ex]
  simpa only [norm_ofMat] using norm_integral_le_integral_norm fun b => ofMat (R b)

theorem mul_exMat (h : μ.HasEx fun b => frob (R b)) (A : RMat n) : A * exMat μ R = exMat μ fun b => A * R b := by
  ext i j
  simp only [exMat, Matrix.mul_apply, of_apply, ← PMF.ex_const_mul]
  exact (PMF.HasEx.ex_sum fun k _ => .bdd_mul (.const _) (hasEx_entry h k j)).symm

end

/-! ## The projection `π_V` -/

theorem matR_projL (B : List (QVec n)) : matR (projL B) = projOn (spanL B) :=
  lin_ext fun y => (act_projL B y).trans (lin_projOn _ y).symm

theorem opNorm_projL_mul_le (B : List (QVec n)) (A : RMat n) : ‖matR (projL B) * A‖ ≤ ‖A‖ :=
  (l2_opNorm_mul ..).trans (mul_le_of_le_one_left (norm_nonneg A) (matR_projL B ▸ l2_opNorm_projOn_le _))

theorem col_projL_mul_mem (B : List (QVec n)) (A : RMat n) (j) :
    WithLp.toLp 2 ((matR (projL B) * A).col j) ∈ spanL B := by
  rw [← lin_single, lin_mul, act_projL]
  exact starProjection_apply_mem ..

/-- `(π_V G)ᵀ w = Gᵀ w` for `w ∈ V` -/
theorem lin_transpose_projL_mul (G : RMat n) {w} (hw : w ∈ spanL B) : lin (matR (projL B) * G)ᵀ w = lin Gᵀ w := by
  rw [transpose_mul, lin_mul, matR_projL, (isSymm_projOn _).eq, lin_projOn, starProjection_eq_self_iff.2 hw]

/-- `Id - π_V = ∑ b̂_j b̂_jᵀ / ‖b̂_j‖²` -/
theorem Extends.one_sub_projL {q : ℚ} (h : Extends B q C) (length : (B ++ C).length = n) :
    1 - matR (projL B) = ∑ i, (‖fam C i‖ ^ 2)⁻¹ • vecMulVec (fam C i).ofLp (fam C i).ofLp := by
  have top : spanL (B ++ C) = ⊤ := eq_top_of_finrank_eq (by rw [h.indep.finrank_spanL, length]; simp)
  have orth (i j : Fin C.length) (ne : i ≠ j) : ⟪fam C i, fam C j⟫_ℝ = 0 := by
    wlog lt : i < j generalizing i j
    · exact real_inner_comm (fam C j) _ ▸ this j i ne.symm (lt_of_le_of_ne (not_lt.1 lt) ne.symm)
    rw [fam, fam, inner_toSpace]
    exact_mod_cast List.pairwise_iff_getElem.1 h.pairwise i j i.2 j.2 lt
  have outside (i : Fin C.length) : fam C i ∈ (spanL B)ᗮ := h.orth _ (List.getElem_mem i.2)
  have rank_one (x y : Vec (Fin n)) : lin (vecMulVec x.ofLp x.ofLp) y = ⟪x, y⟫_ℝ • x := by
    rw [← evalAt_ofMat, ofMat_vecMulVec, evalAt_tmul]
  refine toEuclideanLin.injective (LinearMap.ext_on_range top fun k => ?_)
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, rank_one]
  rw [map_sub, LinearMap.sub_apply, act_projL, lin_one]
  rcases List.mem_append.1 (List.getElem_mem k.2) with mem | mem
  · have inside : fam (B ++ C) k ∈ spanL B := fam_mem_spanL mem
    rw [starProjection_eq_self_iff.2 inside, sub_self, Finset.sum_eq_zero fun i _ => ?_]
    rw [inner_left_of_mem_orthogonal inside (outside i), zero_smul, smul_zero]
  · obtain ⟨j, hj, e⟩ := List.getElem_of_mem mem
    have added : fam (B ++ C) k = fam C ⟨j, hj⟩ := congrArg toSpace e.symm
    have ne : ‖fam C ⟨j, hj⟩‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (h.ne_zero (List.getElem_mem hj)))
    rw [added, (starProjection_apply_eq_zero_iff _).2 (outside _), sub_zero,
      Finset.sum_eq_single ⟨j, hj⟩ (fun i _ ne => by rw [orth i _ ne, zero_smul, smul_zero]) (by simp),
      real_inner_self_eq_norm_sq, inv_smul_smul₀ ne]

/-- `tr G - tr (π_V G) = ∑ ⟨Gᵀ b̂_j, b̂_j⟩ / ‖b̂_j‖²` -/
theorem Extends.trace_sub {q : ℚ} (h : Extends B q C) (length : (B ++ C).length = n) (G : RMat n) :
    G.trace - (matR (projL B) * G).trace = ∑ i, (‖fam C i‖ ^ 2)⁻¹ * ⟪lin Gᵀ (fam C i), fam C i⟫_ℝ := by
  rw [← Matrix.trace_sub, ← one_sub_mul, h.one_sub_projL length, Finset.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, ← transpose_vecMulVec, ← inner_ofMat, ofMat_vecMulVec, inner_tmul_left,
    evalAt_ofMat, inner_lin, transpose_transpose]

theorem tailMat_eq (r : Output n) : tailMat Υ σ B r =
    if r.2.isSome ∧ ‖σ⁻¹ • matR r.1 - 1‖ ≤ 0.4 then Υ • (matR (projL B) * scoreAt σ r.1) else 0 := rfl

/-- The bound for `R`: by (14.4), `‖Ξ₁‖ ≤ 400 n` if `‖U₁/σ - Id‖ ≤ 0.4`, and `Υ ≤ 2n`. -/
theorem opNorm_tailMat_le (h : UpsBounds n s Υ) (r : Output n) : ‖tailMat Υ σ B r‖ ≤ 800 * n ^ 2 := by
  rw [tailMat_eq]
  split_ifs with near
  · have score : ‖scoreAt σ r.1‖ ≤ 400 * n := (opNorm_score_le near.2).trans (by linarith [n.cast_nonneg (α := ℝ)])
    grw [norm_smul_of_nonneg h.nonneg, opNorm_projL_mul_le, score, h.le]
    exacts [le_of_eq (by ring), h.nonneg, h.nonneg]
  · rw [norm_zero]
    positivity

/-! ## The expectation of `R` for a given `σ` -/

/-- `ψ_ℰ Ξ₁`, with `Ξ₁` replaced by `0` outside `X`. -/
@[expose] noncomputable def scoreOn (E : Set (IMat n)) (σ : ℝ) (X : Set (QMat n)) : Run n → RMat n :=
  {r : Run n | r.In E}.indicator fun r => X.indicator (scoreAt σ) r.1

theorem frob_scoreOn_le (X : Set (QMat n)) (r : Run n) :
    frob (scoreOn E σ X r) ≤ X.indicator (fun U => frob (scoreAt σ U)) r.1 := by
  by_cases r.In E <;> by_cases r.1 ∈ X <;> simp [scoreOn, norm_nonneg, *]

section
variable (h : ProbeInput M s σ)
include h

theorem hasEx_frob_score : (noiseLaw n s σ).HasEx fun U => frob (scoreAt σ U) := .of_sq (ex_score h).1

/-- Lemma 14.2 (b) for the first condition in the event `𝒢`. -/
theorem pr_not_near_le : (noiseLaw n s σ).prob {U | ‖σ⁻¹ • matR U - 1‖ ≤ 0.4}ᶜ ≤ exp (-20 * n) := by
  have first : (roundLaw M s σ).map (·.1) = noiseLaw n s σ := by
    simp only [roundLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact (congrArg _ (funext fun U => PMF.map_const ..)).trans (PMF.bind_pure _)
  rw [← first, PMF.pr_map]
  refine le_trans (PMF.pr_mono _ fun z far => ?_) (pr_not_close h)
  exact fun close => far close.1

/-- The Cauchy-Schwarz inequality and Lemma 14.2 (c). -/
theorem ex_frob_le {X : Set (QMat n)} {y : ℝ} (hy : 0 ≤ y) (le : (noiseLaw n s σ).prob X ≤ y ^ 2) :
    (noiseLaw n s σ).expectation (X.indicator fun U => frob (scoreAt σ U)) ≤ 142 * n ^ 2 * y := by
  refine le_of_sq_le_sq ((PMF.sq_ex_indicator_le X (ex_score h).1).trans ?_) (by positivity)
  grw [(ex_score h).2.1, le]
  logs [cScore]

theorem hasEx_frob_scoreOn (X : Set (QMat n)) : (probeLaw valid M s σ).HasEx fun r => frob (scoreOn E σ X r) :=
  (hasEx_fst ((hasEx_frob_score h).indicator X)).of_le fun r _ =>
    (abs_of_nonneg (norm_nonneg _)).trans_le (frob_scoreOn_le X r)

/-- `E[ψ Ξ₁]` changes by at most `e^(-9n)` in Frobenius norm if `Ξ₁` is replaced by `0` on the event
`‖U₁/σ - Id‖ > 0.4`. -/
theorem frob_cut_le : frob (gIn valid M s E σ -
    exMat (probeLaw valid M s σ) (scoreOn E σ {U | ‖σ⁻¹ • matR U - 1‖ ≤ 0.4})) ≤ exp (-9 * n) := by
  set near := {U : QMat n | ‖σ⁻¹ • matR U - 1‖ ≤ 0.4}
  have whole : gIn valid M s E σ = exMat (probeLaw valid M s σ) (scoreOn E σ univ) := by
    rw [scoreOn, indicator_univ, gIn]
  have cut : gIn valid M s E σ - exMat (probeLaw valid M s σ) (scoreOn E σ near) =
      exMat (probeLaw valid M s σ) (scoreOn E σ nearᶜ) := by
    ext i j
    rw [whole]
    refine (PMF.HasEx.ex_sub (hasEx_entry (hasEx_frob_scoreOn h _) i j)
      (hasEx_entry (hasEx_frob_scoreOn h _) i j)).symm.trans (PMF.ex_congr fun r _ => ?_)
    by_cases r.In E <;> by_cases r.1 ∈ near <;> simp [scoreOn, *]
  have rare : (noiseLaw n s σ).prob nearᶜ ≤ exp (-10 * n) ^ 2 := by
    rw [sq, ← exp_add]
    exact (pr_not_near_le h).trans_eq (congrArg exp (by ring))
  rw [cut]
  calc _ ≤ (probeLaw valid M s σ).expectation fun r => frob (scoreOn E σ nearᶜ r) :=
    frob_exMat_le (hasEx_frob_scoreOn h _)
    _ ≤ (probeLaw valid M s σ).expectation fun r => nearᶜ.indicator (fun U => frob (scoreAt σ U)) r.1 :=
        PMF.ex_le_ex (fun r _ => frob_scoreOn_le _ r) (hasEx_frob_scoreOn h _)
          (hasEx_fst ((hasEx_frob_score h).indicator _))
    _ = (noiseLaw n s σ).expectation (nearᶜ.indicator fun U => frob (scoreAt σ U)) := by
        rw [← probeLaw_map_fst valid M s σ, PMF.ex_map_eq]
    _ ≤ 142 * n ^ 2 * exp (-10 * n) := ex_frob_le h (exp_pos _).le rare
    _ ≤ exp (-9 * n) := by logs [large_real h.large]

/-- For a given `σ`, the expectation of `R` is close to `Υ π_V G(σ)`. -/
theorem frob_exMat_tailMat_sub_le (psi : ∀ r ∈ (probeLaw valid M s σ).support, r.vec.isSome ↔ r.In E) (hΥ : 0 ≤ Υ) :
    frob (exMat (probeLaw valid M s σ) (tailMat Υ σ B ·.out) - Υ • (matR (projL B) * gIn valid M s E σ)) ≤
      Υ * exp (-9 * n) := by
  set near := {U : QMat n | ‖σ⁻¹ • matR U - 1‖ ≤ 0.4}
  have mean : exMat (probeLaw valid M s σ) (tailMat Υ σ B ·.out) =
      Υ • (matR (projL B) * exMat (probeLaw valid M s σ) (scoreOn E σ near)) := by
    rw [mul_exMat (hasEx_frob_scoreOn h _)]
    ext i j
    refine (PMF.ex_congr fun r hr => ?_).trans (PMF.ex_const_mul ..)
    have test : ‖σ⁻¹ • matR r.1 - 1‖ ≤ 0.4 ↔ r.1 ∈ near := .rfl
    by_cases r.In E <;> by_cases r.1 ∈ near <;> simp [tailMat_eq, Run.out, scoreOn, psi r hr, *]
  rw [mean, ← smul_sub, ← Matrix.mul_sub, frob_smul, abs_of_nonneg hΥ, matR_projL]
  exact mul_le_mul_of_nonneg_left ((frob_projOn_mul_le ..).trans ((frob_sub_comm ..).trans_le (frob_cut_le h))) hΥ

end

/-! ## The distribution of the output -/

theorem measurable_probeLaw (hn : 1 ≤ n) (hs : 0 < s) (valid : IMat n → PMF (Option (QVec n))) (M : QMat n) (Υ : ℝ)
    (r : Run n) : Measurable fun t => probeLaw valid M s (s * exp (t * Υ)) r := by
  obtain ⟨U₁, rest⟩ := r
  have continuous : Continuous fun t => (noiseLaw n s (s * exp (t * Υ))).real U₁ :=
    (continuousOn_noise_real hn hs U₁).comp_continuous (by fun_prop) fun t => mul_pos (mod_cast hs) (exp_pos _)
  simp only [probeLaw, course_exact, PMF.bind_map_prod_apply]
  refine .mul_const ?_ _
  simpa [PMF.real, PMF.apply_ne_top] using continuous.measurable.ennreal_ofReal

theorem measurable_tailOut (Υ : ℝ) (r : Run n) :
    Measurable fun t => ((tailMat Υ (s * exp (t * Υ)) B r.out, none) : TrialOut n) := by
  have inverse : Measurable fun t : ℝ => (s * exp (t * Υ))⁻¹ := by fun_prop
  have distance : Continuous fun x : ℝ => ‖x • matR r.1 - 1‖ := by fun_prop
  have value : Continuous fun x : ℝ => Υ • (matR (projL B) * score (x • matR r.1)) := by
    unfold score
    fun_prop
  refine .prodMk (.ite ?_ (value.measurable.comp inverse) measurable_const) measurable_const
  exact (MeasurableSet.const _).inter (measurableSet_le (distance.measurable.comp inverse) measurable_const)

section
variable (h : PairParams n δ g g' P η) (hB : TrialPair (2 * g) B s)
include h hB

local notation "𝑉" => validPair (exact n) ask g g'
local notation "𝑀" => hatB (2 * g) P η B
local notation "𝛶" => ups P η B s
local notation "𝐸" => certified n g'
local notation "𝜇" => pairTrial ask g g' P η B s
local notation "𝑓" => fIn 𝑉 𝑀 s 𝐸
local notation "𝑓'" => derivWithin (fIn 𝑉 𝑀 s 𝐸) (Icc (s : ℝ) (2 ^ (2 * n) * s))
local notation "𝐺" => gIn 𝑉 𝑀 s 𝐸
local notation "𝛱" => matR (projL B)
local notation "𝐼" => (of fun i j => ∫ l in (0 : ℝ)..𝛶, (𝛱 * 𝐺 (s * exp l)) i j : RMat n)

theorem measurable_tail : Measurable fun t => ((probeLaw 𝑉 𝑀 s (s * exp (t * 𝛶))).map fun r =>
    ((tailMat 𝛶 (s * exp (t * 𝛶)) B r.out, none) : TrialOut n)).toMeasure :=
  PMF.measurable_toMeasure_map (measurable_probeLaw (one_le_of_large h.large) (ups_mem h hB).pos _ _ _)
    (measurable_tailOut _)

theorem isProbabilityMeasure_pairTrial : IsProbabilityMeasure 𝜇 :=
  have := Measure.isProbabilityMeasure_bind_of_measurable (μ := volume.restrict (Icc (0 : ℝ) 1))
    (measurable_tail (ask := ask) h hB)
  ⟨by simp [pairTrial, ENNReal.inv_two_add_inv_two]⟩

theorem ae_pairTrial {p : TrialOut n → Prop} (hp : MeasurableSet {o | p o})
    (heads : ∀ r ∈ (probeLaw 𝑉 𝑀 s s).support, p (0, headVec (2 * g) (projL B) s r.vec))
    (tails : ∀ σ (r : Run n), p (tailMat 𝛶 σ B r.out, none)) : ∀ᵐ o ∂𝜇, p o := by
  refine ae_add_measure_iff.2
    ⟨Measure.ae_smul_measure (PMF.ae_map_of_support _ _ hp heads) _, Measure.ae_smul_measure ?_ _⟩
  exact Measure.ae_bind_of_ae (measurable_tail h hB) hp
    (ae_of_all _ fun _ => PMF.ae_map_of_support _ _ hp fun r _ => tails _ r)

/-- The columns of `R` lie in `V`. -/
theorem ae_col_mem : ∀ᵐ o ∂𝜇, ∀ j, WithLp.toLp 2 (o.1.col j) ∈ spanL B := by
  refine ae_pairTrial h hB ?_ (fun _ _ j => (spanL B).zero_mem) fun σ r j => ?_
  · have column (j) : Continuous fun A : RMat n => (WithLp.toLp 2 (A.col j) : Vec (Fin n)) := by
      unfold Matrix.col
      fun_prop
    simp only [ofPred_forall]
    exact .iInter fun j => ((spanL B).closed_of_finiteDimensional.preimage (column j)).measurableSet.preimage
      measurable_fst
  · change WithLp.toLp 2 ((tailMat _ σ B r.out).col j) ∈ _
    unfold tailMat
    split_ifs
    exacts [smul_mem _ _ (col_projL_mul_mem B _ j), (spanL B).zero_mem]

/-- `u = π_V w̄` lies in `M`, and `‖u‖ ≤ b s`, as `‖u‖ ≤ ‖w̄‖`. -/
theorem headVec_spec {o : Option (QVec n)} (mem : ∀ w ∈ o, toSpace w ∈ Common.latticeOf 𝑀) {u}
    (hu : headVec (2 * g) (projL B) s o = some u) : toSpace u ∈ latL B ∧ ‖toSpace u‖ ≤ (2 * g : ℚ) * s := by
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hu
  obtain ⟨hw, short⟩ := Option.filter_eq_some_iff.1 hw
  obtain ⟨inside, le⟩ := proj_mem h hB (mem w hw)
  have bound := (normSq_le_iff (mul_pos (mul_pos two_pos h.pos) (ups_mem h hB).pos).le).1 (of_decide_eq_true short)
  exact ⟨inside, le.trans (bound.trans_eq (Rat.cast_mul ..))⟩

theorem ae_vec_mem : ∀ᵐ o ∂𝜇, ∀ u, o.2 = some u → toSpace u ∈ latL B ∧ ‖toSpace u‖ ≤ (2 * g : ℚ) * s := by
  refine ae_pairTrial h hB (measurable_snd (MeasurableSet.of_discrete
    (s := {r : Ret n | ∀ u, r = some u → toSpace u ∈ latL B ∧ ‖toSpace u‖ ≤ (2 * g : ℚ) * s})))
      (fun r hr u => ?_) nofun
  exact headVec_spec h hB fun _ => vec_mem (one_le_of_large h.large) (det_hatB_ne h hB) (ups_mem h hB).pos
    (validOk_validPair h.large h.pos ask) hr

/-- (Boundedness) -/
theorem ae_entry_le : ∀ᵐ o ∂𝜇, ∀ i j, |o.1 i j| ≤ (800 * n ^ 2 : ℝ) := by
  refine ae_pairTrial h hB ?_ (fun _ _ i j => abs_zero.trans_le (by positivity)) fun σ r i j =>
    (abs_le_l2_opNorm ..).trans (opNorm_tailMat_le (ups_mem h hB) r.out)
  simp only [ofPred_forall]
  exact .iInter fun i => .iInter fun j =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_outEntry i j)) measurable_const

/-! ## The expectation of `R` -/

/-- The entries of `E[R]`: the mean over `t` of the expectations for `σ = s e^(t Υ)`, with weight `1/2`. -/
theorem integral_entry (i j) :
    Integrable (fun t => exMat (probeLaw 𝑉 𝑀 s (s * exp (t * 𝛶))) (tailMat 𝛶 (s * exp (t * 𝛶)) B ·.out) i j)
      (volume.restrict (Icc 0 1)) ∧ ∫ o, o.1 i j ∂𝜇 =
      1 / 2 * ∫ t in Icc 0 1, exMat (probeLaw 𝑉 𝑀 s (s * exp (t * 𝛶)))
        (tailMat 𝛶 (s * exp (t * 𝛶)) B ·.out) i j := by
  have := isProbabilityMeasure_pairTrial (ask := ask) h hB
  have entry : Integrable (fun o : TrialOut n => o.1 i j) 𝜇 :=
    .of_bound (measurable_outEntry i j).aestronglyMeasurable _ ((ae_entry_le h hB).mono fun o ho => ho i j)
  obtain ⟨heads, tails⟩ := integrable_add_measure.1 entry
  obtain ⟨inner, fubini⟩ :=
    Measure.integral_bind_eq (measurable_tail h hB) ((integrable_smul_measure (by simp) (by simp)).1 tails)
  simp only [PMF.integral_eq_ex, PMF.ex_map_eq] at inner fubini
  refine ⟨inner, ?_⟩
  rw [pairTrial, integral_add_measure heads tails, integral_smul_measure, integral_smul_measure, fubini]
  simp [PMF.integral_eq_ex, PMF.ex_map_eq, exMat]

theorem continuous_gIn : Continuous fun l => 𝛱 * 𝐺 (s * exp l) := by
  refine continuous_const.matrix_mul (continuous_matrix fun i j => ?_)
  exact (continuousOn_gIn (one_le_of_large h.large) (ups_mem h hB).pos i j).comp_continuous (by fun_prop)
    fun l => mul_pos (scale_pos h hB) (exp_pos l)

omit h hB in
/-- PAPER. P02 (17.2), with `ϵ = e^(-3n)`. -/
theorem frob_mean_sub_le (h : PairParams n δ g g' P η) (hB : TrialPair (2 * g) B s) :
    frob (meanMat (pairTrial ask g g' P η B s) (·.1) - (1 / 2 : ℝ) • of fun i j => ∫ l in (0 : ℝ)..ups P η B s,
      (matR (projL B) * gIn (validPair (exact n) ask g g') (hatB (2 * g) P η B) s (certified n g') (s * exp l)) i j) ≤
      exp (-3 * n) := by
  obtain ⟨pos, nonneg, -, le⟩ := ups_mem h hB
  have mean : meanMat 𝜇 (·.1) = (1 / 2 : ℝ) • meanMat (volume.restrict (Icc 0 1)) fun t =>
      exMat (probeLaw 𝑉 𝑀 s (s * exp (t * 𝛶))) (tailMat 𝛶 (s * exp (t * 𝛶)) B ·.out) :=
    ext fun i j => (integral_entry h hB i j).2
  have substitution : 𝐼 = meanMat (volume.restrict (Icc 0 1)) fun t => 𝛶 • (𝛱 * 𝐺 (s * exp (t * 𝛶))) := by
    ext i j
    have rule := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) (fun l => (𝛱 * 𝐺 (s * exp l)) i j) 𝛶
    rw [zero_mul, one_mul, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_smul] at rule
    exact rule.symm
  have continuous : Continuous fun t => ofMat (𝛶 • (𝛱 * 𝐺 (s * exp (t * 𝛶)))) := by
    have rescaled := (continuous_gIn (ask := ask) h hB).comp (f := (· * 𝛶)) (by fun_prop)
    exact continuous_ofMat.comp (rescaled.const_smul 𝛶)
  have close := frob_meanMat_sub_le (integrable_ofMat fun i j => (integral_entry (ask := ask) h hB i j).1)
    continuous.integrableOn_Icc (ae_restrict_of_forall_mem measurableSet_Icc fun t ht =>
      frob_exMat_tailMat_sub_le (probeInput h hB (mul_ups_mem h hB ht))
        (fun r => isSome_iff_in h.large h.pos' (det_hatB_ne h hB) pos) nonneg)
  rw [mean, substitution, ← smul_sub, frob_smul, abs_of_pos one_half_pos]
  calc _ ≤ 1 / 2 * (2 * n * exp (-9 * n)) := by grw [close, le]
    _ ≤ exp (-3 * n) := by logs

theorem map_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (L : RMat n →ₗ[ℝ] F) :
    L 𝐼 = ∫ l in (0 : ℝ)..𝛶, L (𝛱 * 𝐺 (s * exp l)) := by
  simp only [intervalIntegral.integral_of_le (ups_mem h hB).nonneg]
  exact (map_meanMat (continuous_ofMat.comp (continuous_gIn h hB)).integrableOn_Ioc L).2

/-! ## (Orthogonality) -/

/-- `N = sm(M, s/P)` is an `s/P`-smooth sublattice of `M`. -/
theorem smoothTerm_spec :
    smoothTerm (epsOf n δ) (latL B) (s / P) ≤ latL B ∧
      IsSmooth (epsOf n δ) (s / P) (smoothTerm (epsOf n δ) (latL B) (s / P)) :=
  (isGreatest_smoothTerm h.eps_pos hB.indep.isLat (div_pos (scale_pos h hB) h.P_pos)).1

variable {w : Vec (Fin n)}

/-- Proposition 14.7 (c) for `N` and `σ = s e^λ`, by (17.1) for `s' = s/P` and `μ = e^λ`. -/
theorem norm_gIn_smoothTerm_le (h0 : smoothTerm (epsOf n δ) (latL B) (s / P) ≠ ⊥)
    (hw : w ∈ linearSpan (smoothTerm (epsOf n δ) (latL B) (s / P))) {l : ℝ} (hl : l ∈ Icc 0 𝛶) :
    ‖lin (𝛱 * 𝐺 (s * exp l))ᵀ w‖ ≤ (110 * n * epsSq n δ ^ (exp l ^ 2) + exp (-4 * n)) * ‖w‖ := by
  obtain ⟨sub, smooth⟩ := smoothTerm_spec h hB
  have one_le : 1 ≤ exp l := one_le_exp hl.1
  have small : epsSq n δ ^ (exp l ^ 2) ≤ 10⁻¹ ^ 3 :=
    (rpow_le_self_of_le_one h.epsSq_pos.le (by linarith [h.epsSq_small]) (one_le_pow₀ one_le)).trans h.epsSq_small
  have eta := etaOn_certified_le h (hB.indep.isLat.mono sub) h0 (div_pos (scale_pos h hB) h.P_pos) smooth one_le
  rw [mul_assoc, mul_div_cancel₀ _ h.P_pos.ne', mul_comm (exp l)] at eta
  rw [lin_transpose_projL_mul _ (sp_latL B ▸ span_mono sub hw)]
  exact norm_gIn_le (probeInput h hB hl) eligible_of_certified (sub.trans (latL_le_hatB h hB)) h0
    (rpow_pos_of_pos h.epsSq_pos _) small eta hw

/-- `‖E[R]ᵀ w‖ ≤ 55 n ε' + 2 ϵ` for unit vectors `w ∈ span N`. -/
theorem norm_mean_le_add (h0 : smoothTerm (epsOf n δ) (latL B) (s / P) ≠ ⊥)
    (hw : w ∈ linearSpan (smoothTerm (epsOf n δ) (latL B) (s / P))) :
    ‖lin (meanMat 𝜇 (·.1))ᵀ w‖ ≤ (55 * n * epsSq n δ + 2 * exp (-3 * n)) * ‖w‖ := by
  obtain ⟨-, nonneg, -, le⟩ := ups_mem h hB
  let apply : RMat n →ₗ[ℝ] Vec (Fin n) :=
    ⟨⟨fun A => lin Aᵀ w, fun A A' => by simp⟩, fun c A => by simp⟩
  have power : IntervalIntegrable (fun l => epsSq n δ ^ (exp l ^ 2)) volume 0 𝛶 :=
    (continuous_const.rpow (by fun_prop) fun _ => .inl h.epsSq_pos.ne').intervalIntegrable ..
  have integral : ∫ l in (0 : ℝ)..𝛶, epsSq n δ ^ (exp l ^ 2) ≤ epsSq n δ :=
    integral_rpow_exp_le h.epsSq_pos h.epsSq_small nonneg
  have tail : n * exp (-4 * n) ≤ exp (-3 * n) := by logs
  have main : ‖apply 𝐼‖ ≤ (110 * n * epsSq n δ + 2 * exp (-3 * n)) * ‖w‖ :=
    calc ‖apply 𝐼‖ ≤ ∫ l in (0 : ℝ)..𝛶, (110 * n * epsSq n δ ^ (exp l ^ 2) + exp (-4 * n)) * ‖w‖ := by
          rw [map_integral h hB]
          exact intervalIntegral.norm_integral_le_of_norm_le nonneg
            (ae_of_all _ fun l hl => norm_gIn_smoothTerm_le h hB h0 hw (Ioc_subset_Icc_self hl))
            (((power.const_mul _).add intervalIntegrable_const).mul_const _)
      _ = (110 * n * (∫ l in (0 : ℝ)..𝛶, epsSq n δ ^ (exp l ^ 2)) + 𝛶 * exp (-4 * n)) * ‖w‖ := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add (power.const_mul _)
            intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
            smul_eq_mul]
      _ ≤ (110 * n * epsSq n δ + 2 * exp (-3 * n)) * ‖w‖ := by
          grw [integral, le, mul_assoc 2, tail]
  have error : ‖apply (meanMat 𝜇 (·.1) - (1 / 2 : ℝ) • 𝐼)‖ ≤ exp (-3 * n) * ‖w‖ := by
    refine (norm_lin_le ..).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
    exact (l2_opNorm_le_frob _).trans ((frob_transpose _).trans_le (frob_mean_sub_le h hB))
  rw [map_sub, map_smul] at error
  calc ‖apply (meanMat 𝜇 (·.1))‖ ≤ ‖apply (meanMat 𝜇 (·.1)) - (1 / 2 : ℝ) • apply 𝐼‖ + ‖(1 / 2 : ℝ) • apply 𝐼‖ :=
        norm_le_norm_sub_add ..
    _ ≤ (55 * n * epsSq n δ + 2 * exp (-3 * n)) * ‖w‖ := by
        rw [norm_smul_of_nonneg one_half_pos.le]
        linarith

omit hB in
/-- `55 n ε' + 2 ϵ ≤ κ / (200 n²)`, as the constant `C` in `ε` is large enough. -/
private theorem blind_error_le : 55 * n * epsSq n δ + 2 * exp (-3 * n) ≤ 0.06 * δ / (200 * n ^ 2) := by
  have large := h.large_real
  have first : 55 * n * epsSq n δ ≤ 10⁻¹ ^ 4 * δ / n ^ 2 := by
    grw [h.epsSq_le]
    logs [h.eps_le, h.toRange.pos_real, h.eps_pos]
  have second : exp (-3 * n) ≤ 10⁻¹ ^ 4 * δ / n ^ 2 := h.exp_le.trans (by logs [h.toRange.pos_real])
  grw [first, second]
  exact le_of_eq (by ring)

/-- (Orthogonality) -/
theorem norm_mean_le (hw : w ∈ linearSpan (smoothTerm (epsOf n δ) (latL B) (s / P))) :
    ‖lin (meanMat 𝜇 (·.1))ᵀ w‖ ≤ 0.06 * δ * ‖w‖ / (200 * n ^ 2) := by
  by_cases h0 : smoothTerm (epsOf n δ) (latL B) (s / P) = ⊥
  · obtain rfl : w = 0 := by simpa [h0, linearSpan] using hw
    simp
  rw [mul_div_right_comm]
  grw [norm_mean_le_add h hB h0 hw, blind_error_le h]

/-! ## The trace of `E[R]` -/

/-- The lines `ℤ b̂_j`, by (Rank one) and (17.1), as `σ ≥ 2 P η̂ ‖b̂_j‖` for `σ ≥ s`. -/
theorem etaOn_line_le (hσ : s ≤ σ) {v : Vec (Fin n)} (ne : v ≠ 0)
    (short : ‖v‖ ≤ maxGramSchmidtNorm (fam B) / (4 * (2 * g) * P * η)) :
    etaOn (epsSq n δ ^ 4) (ℤ ∙ v) 𝐸 ≤ rW n * σ / √2 := by
  have width : 0 < η * ‖v‖ := by positivity
  have line : (ℤ ∙ v) ≠ ⊥ := by simpa using ne
  have smooth : IsSmooth (epsOf n δ) (η * ‖v‖) (ℤ ∙ v) :=
    (isSmooth_line h.eps_pos h.eps_lt_one width ne).2 (mul_le_mul_of_nonneg_right h.le_eta (norm_nonneg v))
  have le : 2 * P * (η * ‖v‖) ≤ σ :=
    calc 2 * P * (η * ‖v‖) ≤ 2 * P * (η * (2 * (2 * g) * s / (4 * (2 * g) * P * η))) := by
          grw [short, gsMax_le_mul h hB]
      _ = s := by field_simp; ring
      _ ≤ σ := hσ
  have eta := etaOn_certified_le h (isLat_span_singleton ne) line width smooth one_le_two
  rw [show (2 : ℝ) ^ 2 = (4 : ℕ) by norm_num, rpow_natCast] at eta
  exact eta.trans (by gcongr)

omit hB in
private theorem epsSq_pow_le : epsSq n δ ^ 4 ≤ 10⁻¹ ^ 3 :=
  (pow_le_of_le_one h.epsSq_pos.le (by linarith [h.epsSq_small]) (by decide)).trans h.epsSq_small

omit h hB in
/-- PAPER. P02, before Algorithm 17.3: `η_(10⁻³)(ℤ b̂_j ⊗ S⁻¹ ℒ) ≤ r s/√2` for every query `ℒ` that has a valid answer;
the vectors `b̂_j` are the members of `C`. -/
theorem eta_line_le (h : PairParams n δ g g' P η) (hB : TrialPair (2 * g) B s) {C : List (QVec n)}
    (hC : cols (hatB (2 * g) P η B) = B ++ C) {v} (hv : v ∈ C) {H : IMat n} (hH : Eligible H) {u}
    (hu : some u ∈ (validPair (exact n) ask g g' H).support) :
    smoothingParameter (10⁻¹ ^ 3) (latTensor (ℤ ∙ toSpace v) ((dilation n : ℝ)⁻¹ • latI H)) ≤ rW n * s / √2 := by
  obtain ⟨C', e, -, hC'⟩ := hatB_spec h hB
  obtain rfl : C = C' := List.append_cancel_left (hC.symm.trans e)
  have ne := hC'.ne_zero hv
  have short := (hC'.norm_le hv).trans_eq (sqrt_hatSq h hB)
  have tensor := (isLat_latTensor (isLat_span_singleton ne) (full_scale_latI hH).isLattice).1
  exact (eta_anti tensor (pow_pos h.epsSq_pos _) (epsSq_pow_le h)).trans <|
    (etaOn_le_iff eligible_of_certified (by positivity)).1 (etaOn_line_le h hB le_rfl ne short) H
      (mem_certified h.large h.pos' hH hu)

/-- Proposition 14.7 (c) for the lines `ℤ b̂_j`. -/
theorem norm_gIn_line_le (inp : ProbeInput 𝑀 s σ) {v : Vec (Fin n)} (ne : v ≠ 0) (mem : v ∈ Common.latticeOf 𝑀)
    (short : ‖v‖ ≤ maxGramSchmidtNorm (fam B) / (4 * (2 * g) * P * η)) :
    ‖lin (𝐺 σ)ᵀ v‖ ≤ (110 * n * epsSq n δ ^ 4 + exp (-4 * n)) * ‖v‖ :=
  norm_gIn_le inp eligible_of_certified ((span_singleton_le_iff_mem ..).2 mem) (by simpa using ne)
    (pow_pos h.epsSq_pos _) (epsSq_pow_le h) (etaOn_line_le h hB inp.le ne short)
    (subset_span (mem_span_singleton_self v))

/-- `|tr G - tr (π_V G)| ≤ n (110 n ε'⁴ + e^(-4n))` -/
theorem abs_trace_sub_le (inp : ProbeInput 𝑀 s σ) :
    |(𝐺 σ).trace - (𝛱 * 𝐺 σ).trace| ≤ n * (110 * n * epsSq n δ ^ 4 + exp (-4 * n)) := by
  obtain ⟨C, e, length, hC⟩ := hatB_spec h hB
  have term (i : Fin C.length) : |(‖fam C i‖ ^ 2)⁻¹ * ⟪lin (𝐺 σ)ᵀ (fam C i), fam C i⟫_ℝ| ≤
      110 * n * epsSq n δ ^ 4 + exp (-4 * n) := by
    have ne : fam C i ≠ 0 := hC.ne_zero (List.getElem_mem i.2)
    have mem : fam C i ∈ Common.latticeOf 𝑀 := by
      rw [lat_eq_latL, e]
      exact fam_mem_latL (List.mem_append_right _ (List.getElem_mem i.2))
    have bound := norm_gIn_line_le (ask := ask) h hB inp ne mem
      ((hC.norm_le (List.getElem_mem i.2)).trans_eq (sqrt_hatSq h hB))
    rw [abs_mul, abs_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    grw [abs_real_inner_le_norm, bound]
    exact le_of_eq (by ring)
  have count : C.length ≤ n := by
    rw [List.length_append] at length
    omega
  rw [hC.trace_sub length]
  grw [Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ _ fun i _ => term i, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, count]

omit hB in
/-- The errors add up to at most `10^(-4) δ / n`, as the constant `C` in `ε` is large enough. -/
private theorem trace_error_le : exp (-3 ^ n) + n * (110 * n * epsSq n δ ^ 4 + exp (-4 * n)) ≤ 10⁻¹ ^ 4 * δ / n := by
  have large := h.large_real
  have first : exp (-3 ^ n) ≤ exp (-3 * n) := exp_le_exp.2 (by logs [3 * (n : ℝ) ≤ 3 ^ n])
  have second : epsSq n δ ^ 4 ≤ 2 * (n ^ 2 * epsOf n δ) :=
    (pow_le_of_le_one h.epsSq_pos.le (by linarith [h.epsSq_small]) (by decide)).trans h.epsSq_le
  have third : n * exp (-4 * n) ≤ exp (-3 * n) := by logs
  grw [mul_add, first, second, third, h.exp_le]
  logs [h.eps_le, h.toRange.pos_real, h.eps_pos]

/-- `tr (π_V G(s e^λ))` differs from `d/dλ f(s e^λ)` by at most `10^(-4) δ / n`. -/
theorem abs_deriv_sub_trace_le (inp : ProbeInput 𝑀 s σ) : |σ * 𝑓' σ - (𝛱 * 𝐺 σ).trace| ≤ 10⁻¹ ^ 4 * δ / n :=
  (abs_sub_le _ (𝐺 σ).trace _).trans <| le_trans (add_le_add
    ((deriv_fIn inp.large inp.det_ne inp.pos).2 σ ⟨inp.le, inp.le'⟩) (abs_trace_sub_le h hB inp)) (trace_error_le h)

/-- The fundamental theorem of calculus for `λ ↦ f(s e^λ)`. -/
theorem integral_deriv_fIn : IntervalIntegrable (fun l => s * exp l * 𝑓' (s * exp l)) volume 0 𝛶 ∧
    ∫ l in (0 : ℝ)..𝛶, s * exp l * 𝑓' (s * exp l) = 𝑓 (s * exp 𝛶) - 𝑓 s := by
  have nonneg := (ups_mem h hB).nonneg
  have smooth := (deriv_fIn (valid := 𝑉) (E := 𝐸) h.large (det_hatB_ne h hB) (ups_mem h hB).pos).1
  have inside : MapsTo (fun l => s * exp l) (Icc 0 𝛶) (Icc (s : ℝ) (2 ^ (2 * n) * s)) :=
    fun l hl => ⟨(probeInput h hB hl).le, (probeInput h hB hl).le'⟩
  have unique : UniqueDiffOn ℝ (Icc (s : ℝ) (2 ^ (2 * n) * s)) := uniqueDiffOn_Icc
    (lt_mul_left (scale_pos h hB) (one_lt_pow₀ one_lt_two (by have := one_le_of_large h.large; omega)))
  have continuous : ContinuousOn (fun l => s * exp l * 𝑓' (s * exp l)) (Icc 0 𝛶) := .mul (by fun_prop)
    ((smooth.continuousOn_derivWithin unique le_rfl).comp (by fun_prop) inside)
  have chain (l) (hl : l ∈ Icc 0 𝛶) :
      HasDerivWithinAt (fun l => 𝑓 (s * exp l)) (s * exp l * 𝑓' (s * exp l)) (Icc 0 𝛶) l := by
    have outer := (smooth.differentiableOn one_ne_zero _ (inside hl)).hasDerivWithinAt
    exact (outer.comp l ((hasDerivAt_exp l).const_mul (s : ℝ)).hasDerivWithinAt inside).congr_deriv (mul_comm ..)
  have integrable := continuous.intervalIntegrable_of_Icc (μ := volume) nonneg
  refine ⟨integrable, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le nonneg (fun l hl => (chain l hl).continuousWithinAt)
    (fun l hl => (chain l (Ioo_subset_Icc_self hl)).hasDerivAt (Icc_mem_nhds hl.1 hl.2)) integrable, exp_zero, mul_one]

/-- `tr E[R] ≥ (f(s⁺) - f(s)) / 2 - 10^(-3) δ` -/
theorem le_trace_mean : 1 / 2 * (𝑓 (s * exp 𝛶) - 𝑓 s) - 10⁻¹ ^ 3 * δ ≤ (meanMat 𝜇 (·.1)).trace := by
  obtain ⟨-, nonneg, -, le⟩ := ups_mem h hB
  obtain ⟨integrable, calculus⟩ := integral_deriv_fIn (ask := ask) h hB
  have large := h.large_real
  have pos := h.toRange.pos_real
  have main : 𝑓 (s * exp 𝛶) - 𝑓 s - 𝛶 * (10⁻¹ ^ 4 * δ / n) ≤ trace 𝐼 :=
    calc _ = ∫ l in (0 : ℝ)..𝛶, (s * exp l * 𝑓' (s * exp l) - 10⁻¹ ^ 4 * δ / n) := by
          rw [intervalIntegral.integral_sub integrable intervalIntegrable_const, calculus,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ ∫ l in (0 : ℝ)..𝛶, (𝛱 * 𝐺 (s * exp l)).trace :=
          intervalIntegral.integral_mono_on nonneg (integrable.sub intervalIntegrable_const)
            ((continuous_gIn h hB).matrix_trace.intervalIntegrable ..) fun l hl =>
              sub_le_comm.1 (le_of_abs_le (abs_deriv_sub_trace_le h hB (probeInput h hB hl)))
      _ = trace 𝐼 := (map_integral h hB (traceLinearMap _ ℝ ℝ)).symm
  have loss : 𝛶 * (10⁻¹ ^ 4 * δ / n) ≤ 2 * (10⁻¹ ^ 4 * δ) := by
    grw [le]
    exact le_of_eq (by field_simp)
  have error : |(meanMat 𝜇 (·.1) - (1 / 2 : ℝ) • 𝐼).trace| ≤ 10⁻¹ ^ 4 * δ := by
    grw [abs_trace_le_frob, frob_mean_sub_le h hB, Fintype.card_fin, h.exp_le]
    logs
  rw [Matrix.trace_sub, trace_smul, smul_eq_mul] at error
  linarith [neg_le_of_abs_le error]

/-! ## (Subspace avoidance) -/

/-- `M̂` is `s⁺/P`-smooth by Lemma 3.2 (c), as the Gram-Schmidt norms of `B̂` are at most `‖B̃‖ ≤ s⁺/(P η̂)`. -/
theorem isSmooth_hatB : IsSmooth (epsOf n δ) (s * exp 𝛶 / P) (Common.latticeOf 𝑀) := by
  refine (isBasis_cols (det_hatB_ne h hB)).isSmooth h.eps_pos h.eps_lt_one (by positivity) ?_
  rw [le_div_iff₀' h.P_pos, mul_exp_ups h hB, mul_assoc]
  refine le_max_of_le_right (mul_le_mul_of_nonneg_left ?_ h.P_pos.le)
  exact mul_le_mul h.le_eta (gsMax_hatB_le h hB) (maxGramSchmidtNorm_nonneg _) (by linarith [h.one_le_eta])

omit hB in
/-- `p^∨` vanishes on the typical lattices outside `ℰ`. -/
theorem tsum_typical_le :
    ∑' H : {H : IMat n | Typical H}, (WnZ n).real H * pValid 𝑉 H ≤ ∑' H : 𝐸, (WnZ n).real H * pValid 𝑉 H := by
  have nonneg (H) : 0 ≤ (WnZ n).real H * pValid 𝑉 H := mul_nonneg (PMF.real_nonneg ..) (PMF.pr_nonneg ..)
  have summable : Summable fun H => (WnZ n).real H * pValid 𝑉 H := PMF.HasEx.of_bdd (.pr ..)
  rw [tsum_subtype _ fun H => (WnZ n).real H * pValid 𝑉 H, tsum_subtype _ fun H => (WnZ n).real H * pValid 𝑉 H]
  refine (summable.indicator _).tsum_le_tsum (fun H => ?_) (summable.indicator _)
  refine indicator_apply_le' (fun typical : Typical H => ?_) fun _ => indicator_nonneg (fun H _ => nonneg H) H
  refine le_indicator_apply (fun _ => le_rfl) fun outside => (mul_eq_zero_of_right _ (PMF.pr_eq_zero ?_)).le
  rintro (_ | u) hu ne
  exacts [ne rfl, outside (mem_certified h.large h.pos' (typical.eligible h.large).1 hu)]

/-- `f(s⁺) ≥ 0.16 δ`, as `f(s⁺) ≥ 0.17 (δ - 2^(-1.1 n))`. -/
theorem le_fIn_top (ha : Succeeds δ ask (PrimalDualPair n g g')) : 0.16 * δ ≤ 𝑓 (s * exp 𝛶) := by
  have inp := probeInput h hB ⟨(ups_mem h hB).nonneg, le_rfl⟩
  have full := full_ratLat inp.det_ne
  have top := le_fIn (valid := 𝑉) inp eligible_of_certified
    (etaOn_certified_le_of_isSmooth h full.isLattice (full.ne_bot_fin inp.one_le) inp.sigma_pos (isSmooth_hatB h hB))
  have mirror := le_tsum_mirror_held h.large ask fun H => {a | ∃ u ∈ a, (PrimalDualPair n g g').IsSolution (ratM H) u}
  simp only [← pValid_validPair] at mirror
  calc 0.16 * (δ : ℝ) ≤ 0.17 * (δ - 2 ^ (-1.1 * n : ℝ)) := by linarith [h.toRange.pos_real, h.loss_le]
    _ ≤ 0.17 * ∑' H : 𝐸, (WnZ n).real H * pValid 𝑉 H := by
        grw [← tsum_typical_le (ask := ask) h, ← mirror]
        gcongr
        exact ha
    _ ≤ 𝑓 (s * exp 𝛶) := top

omit h hB in
/-- `π_V w ∈ V'` if and only if `w ∈ (V' ∩ V) ⊕ V^⊥`. -/
private theorem starProjection_mem_iff {V V' : Submodule ℝ (Vec (Fin n))} :
    V.starProjection w ∈ V' ↔ w ∈ V' ⊓ V ⊔ Vᗮ := by
  refine ⟨fun mem => mem_sup.2 ⟨_, ⟨mem, starProjection_apply_mem ..⟩, _, sub_starProjection_mem_orthogonal w,
    add_sub_cancel ..⟩, fun mem => ?_⟩
  obtain ⟨x, ⟨inside, along⟩, y, orth, rfl⟩ := mem_sup.1 mem
  rwa [map_add, starProjection_eq_self_iff.2 along, (starProjection_apply_eq_zero_iff _).2 orth, add_zero]

/-- A vector outside `V'` is returned with probability at least `(0.27 f(s) - 2 e^(-20n)) / 2`. -/
theorem le_real_outside {V' : Submodule ℝ (Vec (Fin n))} (hV : ¬∀ y ∈ smoothTerm (epsOf n δ) (latL B) (s / P), y ∈ V') :
    1 / 2 * (0.27 * 𝑓 s - 2 * exp (-20 * n)) ≤ (𝜇).real (Outside V') := by
  have := isProbabilityMeasure_pairTrial (ask := ask) h hB
  have inp := probeInput_self h hB
  obtain ⟨sub, smooth⟩ := smoothTerm_spec h hB
  have h0 : smoothTerm (epsOf n δ) (latL B) (s / P) ≠ ⊥ := fun e => hV fun y hy => mem_bot ℤ |>.1 (e ▸ hy) ▸ zero_mem V'
  have valid := validOk_validPair (g' := g') h.large h.pos ask
  set W := V' ⊓ spanL B ⊔ (spanL B)ᗮ
  have avoid : ¬∀ y ∈ smoothTerm (epsOf n δ) (latL B) (s / P), y ∈ W := fun all => hV fun y hy =>
    starProjection_eq_self_iff.2 (sp_latL B ▸ subset_span (sub hy) : y ∈ spanL B) ▸ starProjection_mem_iff.2 (all y hy)
  have outside := le_pr_outside inp h.pos_real valid eligible_of_certified (sub.trans (latL_le_hatB h hB)) h0
    (etaOn_certified_le_of_isSmooth h (hB.indep.isLat.mono sub) h0 inp.sigma_pos smooth) avoid
  have returned : {r : Run n | ∃ w, r.vec = some w ∧ toSpace w ∉ W ∧ ‖toSpace w‖ ≤ 2 * g * (s : ℝ)} ⊆
      (fun r => ((0, headVec (2 * g) (projL B) s r.vec) : TrialOut n)) ⁻¹' Outside V' := by
    rintro r ⟨w, hw, mem, short⟩
    refine ⟨projL B *ᵥ w, ?_, by rwa [vecR_mulVec, act_projL, SetLike.mem_coe, starProjection_mem_iff]⟩
    have test := (normSq_le_iff (mul_pos (mul_pos two_pos h.pos) inp.pos).le).2 (mod_cast short : ‖toSpace w‖ ≤ _)
    change headVec _ (projL B) s r.vec = some _
    simp [headVec, hw, Option.filter, test]
  refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_add_right le_rfl _))
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ← Measure.real,
    PMF.real_toMeasure _ (measurableSet_outside _), PMF.pr_map, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  linarith [outside.trans (PMF.pr_mono _ returned)]

/-- (Subspace avoidance) -/
theorem le_trace_add (ha : Succeeds δ ask (PrimalDualPair n g g')) {V' : Submodule ℝ (Vec (Fin n))}
    (hV : ¬∀ y ∈ smoothTerm (epsOf n δ) (latL B) (s / P), y ∈ V') :
    1.1 * (0.06 * δ) ≤ (meanMat 𝜇 (·.1)).trace + 10 * (𝜇).real (Outside V') := by
  have pos := h.toRange.pos_real
  have rare : 10 * exp (-20 * n) ≤ 10⁻¹ ^ 3 * δ := by logs [h.le, h.large_real]
  have nonneg : 0 ≤ 𝑓 s := PMF.pr_nonneg ..
  calc 1.1 * (0.06 * δ : ℝ) ≤ 0.07 * δ := by linarith
    _ ≤ 1 / 2 * 𝑓 (s * exp 𝛶) + (1.35 - 0.5) * 𝑓 s - 2 * 10⁻¹ ^ 3 * δ := by linarith [le_fIn_top h hB ha]
    _ ≤ _ := by linarith [le_trace_mean (ask := ask) h hB, le_real_outside (ask := ask) h hB hV]

end

/-- PAPER. P02 Proposition 17.4, with `C = 2^18`; `g'` is `g_*` and `η` is `η̂`. -/
theorem isStrong_pairTrial (hn : nZero ≤ n) (hg : 0 < g) (hg' : 0 < g') (le : 2 * 2⁻¹ ^ n ≤ δ) (le_one : δ ≤ 1)
    {ε : ℝ} (hε : ε = (δ / n) ^ 2 ^ 18)
    {𝒪 : Common.RandomFunction (RatMatrix n n) fun _ => QVec n × (Fin n → QVec n)}
    (success : δ ≤ 𝒪.success (PrimalDualPair n g g') (randomLattice n)) (small : g * g' ≤ 2 ^ n)
    (hP : (P : ℝ) ∈ Icc (16 * √n * g') (32 * √n * g'))
    (hη : (η : ℝ) ∈ Icc (integerSmoothing ε) (2 * integerSmoothing ε)) (hB : TrialPair (2 * g) B s) :
    TrialParams n ε (2 * g) P (0.06 * δ) (800 * n ^ 2) ∧
      IsStrong ε (2 * g) P (0.06 * δ) (800 * n ^ 2) B s (pairTrial (fun H => 𝒪 (ratM H)) g g' P η B s) := by
  obtain rfl : ε = epsOf n δ := hε
  have succeeds : Succeeds δ (fun H => 𝒪 (ratM H)) (PrimalDualPair n g g') := success.trans_eq (success_Wn ..)
  have one_le : 1 ≤ g * g' := Succeeds.one_le ⟨hn, le, le_one⟩ succeeds
  have h : PairParams n δ g g' P η := ⟨⟨hn, le, le_one⟩, hg, hg', one_le, small, hP.1, hP.2, hη.1, hη.2⟩
  refine ⟨h.trialParams (by nlinarith [h.large_real]), ?_⟩
  exact
    { prob := isProbabilityMeasure_pairTrial h hB
      cols := ae_col_mem h hB
      vec := ae_vec_mem h hB
      blind _ := norm_mean_le h hB
      dich _ := le_trace_add h hB succeeds
      mom := ae_entry_le h hB }

end QL.P02.Rand

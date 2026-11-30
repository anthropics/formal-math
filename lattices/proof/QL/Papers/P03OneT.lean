/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P03
public import PaperDefs.Common.Circuits
public import PaperDetails.Common.Letters
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Math.Measure
public import QLStatement.Base.Model.Quantum
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.P03.Extrapolate.Decode
import QL.P03.Extrapolate.Dense
import QL.P03.Limits.Entropy
import QL.P03.Limits.Lower
import QL.P03.PartOneSteps
import QL.P03.Quotient.Gradient
import Mathlib.Probability.Distributions.Gaussian.Fernique
import QL.Analysis.Measure.Integrable
public import PaperDetails.Common.Spans
public import QLStatement.Base.Math.Positive
import QL.Lattice.Torus.Haar

/-! # Paper 3, Sections 7, 10 and 13: the minimal statements follow from the theorems of the development -/

public section

namespace QL.P03

open Euclid MeasureTheory ProbabilityTheory Module Real
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {k m J N : ℕ} {θ : ℝ} {f : V → ℝ} {ζ : Fin m → V} {Ĝ : V →ₗ[ℝ] EuclideanSpace ℝ (Fin m)}

/-- The Gaussian measure is symmetric. -/
private theorem gaussianConvolution_eq (t : ℝ) (F : V → ℝ) : gaussianConvolution t F = smooth t F := by
  ext x
  simpa only [gaussianConvolution, smooth, sub_eq_add_neg] using integral_neg_eq_self (fun z => F (x + z)) _

private theorem lineGradient_eq (f : V → ℝ) (ζ : V) : lineGradient f ζ = grd f ζ :=
  congrArg (gradient · 0) (gaussianConvolution_eq 1 (tilt f ζ))

/-! ## Theorem 7.3 -/

theorem theorem_7_3 : Theorem_7_3 := by
  intro V _ _ _ _ _ f ζ μ hf _ centered variance
  have := FiniteDimensional.complete ℝ V
  have normal_eq : μ = normal (1 + InnerProductSpace.rankOne ℝ ζ ζ) := by
    refine eq_normal (one_add_rankOne_nonneg ζ) fun y => ?_
    have mean : ∫ x, ⟪y, x⟫_ℝ ∂μ = 0 := by
      rw [integral_inner (f := fun x => x) IsGaussian.integrable_id, centered, inner_zero_right]
    rw [IsGaussian.charFun_eq, integral_complex_ofReal, mean, variance, Complex.ofReal_exp]
    congr 1
    simp [Operator.qf_eq, inner_add_right, inner_smul_right, real_inner_comm y ζ]
    field
  rw [lineGradient_eq, normal_eq]
  exact inner_grd hf ζ

/-- A measure as in Theorem 7.3 exists for every `ζ`. -/
example (ζ : V) : ∃ μ : Measure V, IsGaussian μ ∧ ∫ x, x ∂μ = 0 ∧
    ∀ x, Var[(⟪x, ·⟫_ℝ); μ] = (‖x‖ ^ 2 + ⟪ζ, x⟫_ℝ ^ 2) / (2 * π) := by
  refine ⟨normal (1 + InnerProductSpace.rankOne ℝ ζ ζ), inferInstance, integral_odd fun _ => rfl, fun x => ?_⟩
  rw [variance_of_integral_eq_zero (by fun_prop) (integral_odd fun _ => inner_neg_right ..),
    integral_inner_sq_normal (one_add_rankOne_nonneg ζ)]
  simp [Operator.qf_eq, inner_add_right, inner_smul_right, real_inner_comm x ζ, sq]

/-! ## Theorem 10.3 -/

/-- The numbers `1, …, J`, counted from `0`. -/
private def fromOne (J : ℕ) : Fin J ↪ ℕ := ⟨fun i => i + 1, fun _ _ e => Fin.ext (Nat.succ.inj e)⟩

private theorem fromOne_apply (j : Fin J) : fromOne J j = j + 1 := rfl

private theorem Icc_eq_map (J : ℕ) : Finset.Icc 1 J = Finset.univ.map (fromOne J) := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨⟨j - 1, by omega⟩, Nat.sub_add_cancel h.1⟩, fun ⟨i, e⟩ => e ▸ ⟨Nat.le_add_left .., i.2⟩⟩

private theorem extrapolationWeight_eq (j : Fin J) : extrapolationWeight J (fromOne J j) = alpha J j := by
  rw [extrapolationWeight, Icc_eq_map, ← Finset.map_erase, Finset.prod_map]
  simp [alpha, weight, fromOne_apply]

private theorem centralDifferences_eq {ϑ : ℕ → ℝ} (b : Bool) (h : ∀ j : Fin J, ϑ (j + 1) = vth b J j) (u : V) :
    centralDifferences ϑ J f ζ u = extraVec b J f ζ u := by
  ext i
  simp only [centralDifferences, extraVec, extra, Icc_eq_map, Finset.sum_map, extrapolationWeight_eq,
    gaussianConvolution_eq, ← h]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← Nat.cast_add_one]
    rfl

private theorem gaussianDifferences_eq (u : V) : gaussianDifferences J f ζ u = extraVec true J f ζ u :=
  centralDifferences_eq true (fun _ => by simp [vth, vartheta]) u

private theorem worstCaseDifferences_eq (u : V) : worstCaseDifferences J f ζ u = extraVec false J f ζ u :=
  centralDifferences_eq false (fun _ => by simp [vth]) u

private theorem gradientMap_eq (u : V) : gradientMap f ζ u = rowMap (fun i => grd f (ζ i)) u := by
  ext i
  simp only [gradientMap, lineGradient_eq, rowMap_apply]

/-- The rows of `Ĝ`. -/
private noncomputable def rows (Ĝ : V →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (i : Fin m) : V := Ĝ.adjoint (.single i 1)

omit [MeasurableSpace V] [BorelSpace V] in
private theorem rowMap_rows : (rowMap (rows Ĝ) : V →ₗ[ℝ] _) = Ĝ := by
  ext x i
  simp [rows, LinearMap.adjoint_inner_left, EuclideanSpace.inner_single_left]

omit [MeasurableSpace V] [BorelSpace V] in
private theorem rowMap_rows_apply (x : V) : rowMap (rows Ĝ) x = Ĝ x := LinearMap.congr_fun rowMap_rows x

omit [MeasurableSpace V] [BorelSpace V] in
private theorem pseudoinverse_eq (inj : Function.Injective Ĝ) (Y : EuclideanSpace ℝ (Fin m)) :
    pseudoinverse Ĝ Y = pinv (rows Ĝ) Y := by
  have := FiniteDimensional.complete ℝ V
  have unit : IsUnit (Ĝ.adjoint ∘ₗ Ĝ : End ℝ V) := by
    refine (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot'.2 fun x hx => inj ?_)
    rw [map_zero, ← inner_self_eq_zero (𝕜 := ℝ), ← LinearMap.adjoint_inner_left]
    exact hx ▸ inner_zero_left x
  have normalEquation : Ĝ.adjoint (Ĝ (pseudoinverse Ĝ Y)) = Ĝ.adjoint Y :=
    LinearMap.congr_fun (Ring.mul_inverse_cancel _ unit) (Ĝ.adjoint Y)
  have adjoint (Z) : (rowMap (rows Ĝ)).adjoint Z = Ĝ.adjoint Z := ext_inner_right ℝ fun x => by
    rw [ContinuousLinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left, rowMap_rows_apply]
  have inj' : Function.Injective (rowMap (rows Ĝ)) := funext (rowMap_rows_apply (Ĝ := Ĝ)) ▸ inj
  rw [← pinv_rowMap inj' (pseudoinverse Ĝ Y), rowMap_rows_apply]
  simp only [pinv, ContinuousLinearMap.comp_apply, adjoint, normalEquation]

private theorem isDecodingSetting_iff {c : Basis (Fin k) ℝ V} :
    IsDecodingSetting f θ ζ Ĝ J c ↔ Gradients (spannedLattice c) f θ ζ (rows Ĝ) J := by
  have rank : finrank ℝ V = k := by simpa using finrank_eq_card_basis c
  have eps : (J.factorial : ℝ) ^ 2 / (2 * J) ^ (2 * J) = epsJ J := by simp [epsJ]
  have system (hθ : 0 < θ) : IsGradientSystem f θ ζ Ĝ ↔ IsSystem f θ ζ (rows Ĝ) := by
    simp only [IsGradientSystem, lineGradient_eq, ← rowMap_rows_apply (Ĝ := Ĝ)]
    exact ⟨fun ⟨_, norms, inj, near⟩ => ⟨fun i => (norms i).1, fun i => (norms i).2, inj, near⟩,
      fun h => ⟨hθ, fun i => ⟨h.lower i, h.upper i⟩, h.inj, h.near⟩⟩
  have rows_pos (hk : 1 ≤ k) (hθ : 0 < θ) (h : IsSystem f θ ζ (rows Ĝ)) : (0 : ℝ) < 70 * √m := by
    have le := LinearMap.finrank_le_finrank_of_injective (f := (rowMap (rows Ĝ)).toLinearMap)
      (rowMap_injective (by positivity) h.inj)
    have : 0 < m := hk.trans (by simpa [rank] using le)
    positivity
  rw [IsDecodingSetting, eps]
  refine ⟨fun ⟨hk, hf, per, h, hJ, fine⟩ => ?_, fun h => ?_⟩
  · have h' := (system h.1).1 h
    exact ⟨rank ▸ hk, spans_lat c, ⟨hf, per⟩, h.1, h', hJ, (le_div_iff₀ (rows_pos hk h.1 h')).1 fine⟩
  · exact ⟨rank ▸ h.rank, h.accept.toIsAcceptanceFunction, h.accept.per, (system h.pos).2 h.system, h.fine.one_le,
      (le_div_iff₀ (rows_pos (rank ▸ h.rank) h.pos h.system)).2 h.fine.le⟩

private theorem isGoodError_iff {u : V} : IsGoodError f θ ζ Ĝ J u ↔ GoodErr J θ f ζ (rows Ĝ) u := by
  rw [IsGoodError, gaussianDifferences_eq, gradientMap_eq, ← rowMap_rows_apply]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.extra, h.rows⟩⟩

/-- The points `z_i` of a run are those that the text of steps 1 and 2 returns. -/
private theorem IsAccurateDecodingRun.out [Enc V] (inj : Function.Injective Ĝ) {t : V} {z : ℕ → V}
    (h : IsAccurateDecodingRun f θ ζ Ĝ J N t z) :
    (refine ℝ (pinv (rows Ĝ)) N t).Out (accurateDecoding J θ f ζ) (z N) := by
  obtain ⟨⟨Y, hY, first⟩, next⟩ := h
  simp only [gaussianDifferences_eq, worstCaseDifferences_eq, pseudoinverse_eq inj] at hY first next
  refine ⟨Y, hY, Alg.out_step_bind.2 (first ▸ ?_)⟩
  induction N with
  | zero => exact .stop rfl
  | succ N ih =>
    obtain ⟨Y', hY', last⟩ := next N N.lt_succ_self
    rw [List.range_succ]
    exact Alg.out_forEach_snoc (ih fun i hi => next i (hi.trans N.lt_succ_self))
      (Alg.out_step_bind.2 ⟨Y', hY', Alg.out_step.2 last⟩)

theorem theorem_10_3 : Theorem_10_3 := by
  intro V _ _ _ _ _ k m J N c f θ ζ Ĝ h hN
  let _ := Enc.unread V
  have setting := isDecodingSetting_iff.1 h
  have inj : Function.Injective Ĝ :=
    funext (rowMap_rows_apply (Ĝ := Ĝ)) ▸ rowMap_injective (by positivity [setting.pos]) setting.system.inj
  obtain ⟨decodes, likely⟩ := exactDecoding ⟨c.linearIndependent, rfl⟩ setting hN
  simp only [isGoodError_iff]
  refine ⟨fun l hl u hu z run j => ?_, likely⟩
  obtain ⟨near, -, returns⟩ := decodes l hl u hu
  exact ⟨near _ (run.out inj) j, returns _ ⟨_, run.out inj, Alg.out_step.2 rfl⟩ j⟩

/-- The setting of Section 10 occurs. -/
example : ∃ (k m J : ℕ) (c : Basis (Fin k) ℝ ℝ) (f : ℝ → ℝ) (θ : ℝ) (ζ : Fin m → ℝ)
    (Ĝ : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin m)), IsDecodingSetting f θ ζ Ĝ J c := by
  obtain ⟨M, f, θ, ζ, g, J, h⟩ := exists_gradients
  obtain ⟨c, hc⟩ := exists_isBasis h.spans.isLattice
  have same : rows (rowMap g : ℝ →ₗ[ℝ] _) = g := funext fun i => ext_inner_right ℝ fun x => by
    rw [rows, LinearMap.adjoint_inner_left, EuclideanSpace.inner_single_left]
    simp
  refine ⟨_, 1, J, .mk hc.indep (hc.linearSpan_eq ▸ h.spans.top.ge), f, θ, ζ, rowMap g, isDecodingSetting_iff.2 ?_⟩
  rwa [same, Basis.coe_mk, hc.spannedLattice_eq]

/-- For every target there is a run with accurate estimates. -/
example (hθ : 0 < θ) (t : V) : ∃ z, IsAccurateDecodingRun f θ ζ Ĝ J N t z :=
  have exact (Y : EuclideanSpace ℝ (Fin m)) : ‖Y - Y‖ ≤ 1 / 8 * θ * (1 / (2 * J)) := by
    rw [sub_self, norm_zero]
    positivity
  ⟨Nat.rec (pseudoinverse Ĝ (gaussianDifferences J f ζ t)) fun i z =>
    z + (2 ^ i : ℝ)⁻¹ • pseudoinverse Ĝ (worstCaseDifferences J f ζ ((2 ^ i : ℝ) • (t - z))),
    ⟨_, exact _, rfl⟩, fun _ _ => ⟨_, exact _, rfl⟩⟩

/-! ## Remark 10.5, Propositions 13.1 and 13.3 -/

theorem remark_10_5 : Remark_10_5 := by
  obtain ⟨C, elementary⟩ := exists_dense
  obtain ⟨C', sharp⟩ := exists_dense_sharp
  refine ⟨max C C', ?_⟩
  intro n L dz τ δ dense ⟨isLat, top, _, _⟩ hτ hδ distance
  have : IsZLattice ℝ L := ⟨top⟩
  obtain rfl := eq_haar dz
  obtain ⟨L₁, le₁, rank₁, det₁⟩ := elementary n L τ δ ⟨isLat, top⟩ hτ hδ distance
  obtain ⟨L₂, le₂, rank₂, det₂⟩ := sharp n L τ δ ⟨isLat, top⟩ hτ hδ distance
  have : IsProbabilityMeasure (torusGaussian L τ) := inferInstanceAs (IsProbabilityMeasure (.map _ _))
  have δ_le : δ ≤ 1 := distance ▸ Measure.tv_le_one _ _
  have hn : (1 : ℝ) ≤ n := by
    have rank := rank₁.trans ((Submodule.finrank_mono le₁).trans_eq (IsFullRankLattice.mk isLat top).dual.rk_eq)
    exact_mod_cast rank.trans_eq finrank_euclideanSpace_fin
  have log₁ : 0 ≤ log (2 * n / δ) := log_nonneg ((one_le_div hδ).2 (by linarith))
  have log₂ : 0 ≤ log (2 * n) := log_nonneg (by linarith)
  exact ⟨⟨L₁, le₁, rank₁, det₁.trans (by gcongr; exact le_max_left ..)⟩,
    L₂, le₂, rank₂, det₂.trans (by gcongr; exact le_max_right ..)⟩

private theorem exists_basis {n : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (isLat : IsDiscreteLattice L)
    (top : linearSpan L = ⊤) : ∃ b : Basis (Fin n) ℝ _, spannedLattice b = L :=
  have rank : latticeRank L = n := (IsFullRankLattice.mk isLat top).rk_eq.trans finrank_euclideanSpace_fin
  have ⟨_, hc⟩ := exists_isBasis isLat
  have basis := hc.comp_equiv (finCongr rank.symm)
  ⟨.mk basis.indep (basis.linearSpan_eq ▸ top.ge), by rw [Basis.coe_mk, basis.spannedLattice_eq]⟩

theorem proposition_13_1_detailed : Proposition_13_1_detailed := by
  intro n hn
  obtain ⟨L, τ, a, spans, hτ, ha, advantage, long⟩ := normLower n hn
  obtain ⟨_, _⟩ := spans.isZLattice
  refine ⟨L, haar L, τ, fun z => a z.out, ⟨spans.isLattice, spans.top, inferInstance, inferInstance⟩, hτ,
    ⟨ha.per.measurable_out ha.measurable, fun _ => ha.nonneg _, fun _ => ha.le_one _⟩, ?_, long⟩
  rw [torusGaussian, ← spans.map_pr_unif, ha.per.integral_map_pr ha.measurable]
  exact (ha.per.integral_map_pr ha.measurable _).symm ▸ advantage

theorem proposition_13_1 : Proposition_13_1 := by
  intro n hn
  obtain ⟨L, τ, a, spans, hτ, ha, advantage, long⟩ := normLower n hn
  obtain ⟨_, _⟩ := spans.isZLattice
  obtain ⟨b, rfl⟩ := exists_basis spans.isLattice spans.top
  have mean : ⨍ z in ZSpan.fundamentalDomain b, a z = ∫ z, a z ∂unif (spannedLattice b) := by
    rw [← ha.per.integral_map_pr ha.measurable, spans.map_pr_unif,
      ← map_pr_cond (ZSpan.isAddFundamentalDomain b volume), ha.per.integral_map_pr ha.measurable]
    exact setAverage_eq' ..
  refine ⟨b, τ, a, hτ, ha.measurable, ha.mem, fun v hv x => ha.per v hv x, ?_, long⟩
  rwa [mean, ← integral_map (by fun_prop) ha.measurable.aestronglyMeasurable, ← gaussianMeasure_eq_pi]

theorem proposition_13_3 : Proposition_13_3 := by
  intro n L dz τ δ θ a μ₀ 𝒦 Ent IsMaximizer ⟨isLat, top, _, _⟩ hτ ha hδ advantage hθ
  have : IsZLattice ℝ L := ⟨top⟩
  obtain rfl := eq_haar dz
  obtain ⟨b, rfl⟩ := exists_basis isLat top
  obtain ⟨⟨μ, maximizer⟩, all⟩ := entropyMax n b τ δ θ a hτ ha.measurable ha.mem hδ advantage hθ
  exact ⟨⟨μ, maximizer⟩, fun μ h => all μ h.1 h.2⟩

/-- The hypotheses of Proposition 13.3 can be met: `a` or `1 - a` of Proposition 13.1 will do. -/
example : ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 6))) (dz : Measure (QuotientTorus L)) (τ : ℝ)
    (a : QuotientTorus L → ℝ), IsLatticeWithHaar L dz ∧ 0 < τ ∧ IsAcceptanceFunction a ∧
      0.72 ≤ ∫ z, a z ∂torusGaussian L τ - ∫ z, a z ∂dz := by
  obtain ⟨L, dz, τ, a, hL, hτ, ha, advantage, -⟩ := proposition_13_1_detailed 6 le_rfl
  obtain above | below := le_abs.1 advantage
  · exact ⟨L, dz, τ, a, hL, hτ, ha, above⟩
  have := hL.2.2.1
  have : IsProbabilityMeasure (torusGaussian L τ) := inferInstanceAs (IsProbabilityMeasure (.map _ _))
  refine ⟨L, dz, τ, fun z => 1 - a z, hL, hτ, ha.one_sub, ?_⟩
  rw [ha.integral_one_sub, ha.integral_one_sub]
  linarith

/-- The hypotheses of Remark 10.5 can be met: the distance is at least the advantage in Proposition 13.1. -/
example : ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 6))) (dz : Measure (QuotientTorus L)) (τ : ℝ),
    IsLatticeWithHaar L dz ∧ 0 < τ ∧ 0 < (torusGaussian L τ).totalVariation dz := by
  obtain ⟨L, dz, τ, a, hL, hτ, ha, advantage, -⟩ := proposition_13_1_detailed 6 le_rfl
  have := hL.2.2.1
  have : IsProbabilityMeasure (torusGaussian L τ) := inferInstanceAs (IsProbabilityMeasure (.map _ _))
  have near := ha.abs_integral_sub_le_tv (torusGaussian L τ) dz
  exact ⟨L, dz, τ, hL, hτ, by linarith⟩

end QL.P03

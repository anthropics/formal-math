/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import QL.LinAlg.Euclid.Points
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Algebra.Module.ZLattice.Summable
public import QL.Analysis.Fourier.Exp
public import QL.Tactic.Small

/-! # The Poisson summation formula for Schwartz functions on `ℝ^n`

The sum of the translates is continuous on the torus, and its Fourier series, given by the transform, converges. -/

public section

namespace QL

open MeasureTheory SchwartzMap Set WithLp Euclid
open scoped FourierTransform RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

private theorem summable_inv_pow : Summable fun k : ι → ℤ => (1 + ‖integerPoint k‖)⁻¹ ^ (Fintype.card ι + 1) := by
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  let e : (ι → ℤ) → Submodule.span ℤ (range b) :=
    fun k => ⟨integerPoint k, (b.mem_span_iff_repr_mem ℤ _).2 fun i => ⟨k i, rfl⟩⟩
  have he : e.Injective := fun k l h => castPoint_injective Int.cast_injective (congrArg Subtype.val h)
  refine (((ZLattice.summable_norm_pow_inv _ (Fintype.card ι + 1) (by simp [ZLattice.rank ℝ])).comp_injective
    he)).of_norm_bounded_eventually ((Filter.eventually_cofinite_ne 0).mono fun k hk => ?_)
  have : 0 < ‖integerPoint k‖ :=
    norm_pos_iff.2 ((map_ne_zero_iff _ (castPoint_injective Int.cast_injective)).2 hk)
  rw [Real.norm_of_nonneg (by positivity)]
  change _ ≤ ‖integerPoint k‖⁻¹ ^ _
  gcongr
  linarith

/-- The translates by integer vectors are bounded by a summable family, uniformly on every ball. -/
private theorem exists_bound (s : 𝓢(EuclideanSpace ℝ ι, ℂ)) (R : ℝ) :
    ∃ u : (ι → ℤ) → ℝ, Summable u ∧ ∀ k x, ‖x‖ ≤ R → ‖s (x + integerPoint k)‖ ≤ u k := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, (1 + ‖x‖) ^ (Fintype.card ι + 1) * ‖s x‖ ≤ C :=
    ⟨_, fun x => by simpa using one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (Fintype.card ι + 1, 0)) le_rfl le_rfl s x⟩
  refine ⟨_, summable_inv_pow.mul_left ((1 + R) ^ (Fintype.card ι + 1) * C), fun k x hx => ?_⟩
  have h : 1 + ‖integerPoint k‖ ≤ (1 + R) * (1 + ‖x + integerPoint k‖) := by
    have := norm_sub_le (x + integerPoint k) x
    rw [add_sub_cancel_left] at this
    nlinarith [norm_nonneg x, norm_nonneg (x + integerPoint k)]
  have := (norm_nonneg x).trans hx
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc _ ≤ ‖s (x + integerPoint k)‖ * ((1 + R) * (1 + ‖x + integerPoint k‖)) ^ (Fintype.card ι + 1) := by gcongr
    _ = (1 + R) ^ (Fintype.card ι + 1) *
      ((1 + ‖x + integerPoint k‖) ^ (Fintype.card ι + 1) * ‖s (x + integerPoint k)‖) := by
      rw [mul_pow]
      ring
    _ ≤ _ := by gcongr; exact hC _

private theorem summable_add (s : 𝓢(EuclideanSpace ℝ ι, ℂ)) (x) : Summable fun k => s (x + integerPoint k) :=
  have ⟨_, hu, h⟩ := exists_bound s ‖x‖; hu.of_norm_bounded fun k => h k x le_rfl

private theorem continuous_sum (s : 𝓢(EuclideanSpace ℝ ι, ℂ)) : Continuous fun x => ∑' k, s (x + integerPoint k) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨u, hu, h⟩ := exists_bound s (‖x‖ + 1)
  exact (continuousOn_tsum (s := Metric.closedBall 0 (‖x‖ + 1)) (fun k => by fun_prop) hu
    fun k y hy => h k y (by simpa using hy)).continuousAt (Metric.closedBall_mem_nhds_of_mem (by simp))

/-- The cube `k + (0, 1]^n`. -/
private def cube (k : ι → ℤ) : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc (k i : ℝ) (k i + 1)}

private theorem hasSum_cube {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : (ι → ℝ) → F} (hg : Integrable g) :
    HasSum (fun k : ι → ℤ => ∫ x in cube 0, g (x + fun i => (k i : ℝ))) (∫ x, g x) := by
  have mem (k : ι → ℤ) (x : ι → ℝ) : x ∈ cube k ↔ k = fun i => ⌈x i⌉ - 1 := by
    simp [cube, funext_iff, eq_sub_iff_add_eq, eq_comm (b := ⌈_⌉), Int.ceil_eq_iff]
  have meas (k : ι → ℤ) : MeasurableSet (cube k) := by unfold cube; measurability
  have h := hasSum_integral_iUnion meas
    (fun k l h => disjoint_left.2 fun x a b => h (((mem ..).1 a).trans ((mem ..).1 b).symm))
    hg.integrableOn
  rw [iUnion_eq_univ_iff.2 fun x => ⟨_, (mem ..).2 rfl⟩, setIntegral_univ] at h
  convert h using 2 with k
  rw [← (measurePreserving_add_right volume fun i => (k i : ℝ)).setIntegral_preimage_emb
    (measurableEmbedding_addRight _) g]
  congr 2
  ext x
  simp [cube, add_comm (x _)]

private theorem mFourier_coe (m : ι → ℤ) (x : ι → ℝ) :
    UnitAddTorus.mFourier m (fun i => (x i : UnitAddCircle)) = 𝐞 ⟪integerPoint m, toLp 2 x⟫ := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, ← Complex.exp_sum, Real.fourierChar_apply,
    PiLp.inner_apply]
  congr 1
  simp [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem fourierChar_integerPoint (m k : ι → ℤ) : 𝐞 ⟪integerPoint m, integerPoint k⟫ = 1 :=
  Circle.ext (inner_castPoint _ m k ▸ ee_intCast _)

/-- The sum of the translates, as a continuous function on the torus. -/
private theorem exists_periodization (s : 𝓢(EuclideanSpace ℝ ι, ℂ)) : ∃ G : C(UnitAddTorus ι, ℂ),
    ∀ y : ι → ℝ, G (fun i => y i) = ∑' k, s (toLp 2 y + integerPoint k) := by
  let q : (ι → ℝ) → UnitAddTorus ι := fun x i => x i
  have hq : IsOpenQuotientMap q := .piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  let F (t : UnitAddTorus ι) := ∑' k, s (toLp 2 (Function.surjInv hq.surjective t) + integerPoint k)
  have hF (y) : F (q y) = ∑' k, s (toLp 2 y + integerPoint k) := by
    have shift i : ∃ a : ℤ, y i = Function.surjInv hq.surjective (q y) i + a := by
      obtain ⟨a, ha⟩ := QuotientAddGroup.eq.1 (congrFun (Function.surjInv_eq hq.surjective (q y)) i)
      exact ⟨a, by simp at ha; linarith⟩
    choose a ha using shift
    refine ((Equiv.addLeft a).tsum_eq _).symm.trans (tsum_congr fun k => congrArg _ ?_)
    ext i
    simp only [PiLp.add_apply, castPoint_apply, eq_intCast, Equiv.coe_addLeft, Pi.add_apply, Int.cast_add]
    linarith [ha i]
  refine ⟨⟨F, hq.isQuotientMap.continuous_iff.2 ?_⟩, hF⟩
  rw [show F ∘ q = _ from funext hF]
  exact (continuous_sum s).comp (by fun_prop)

/-- Its Fourier coefficients are the values of the transform. -/
private theorem mFourierCoeff_eq {s : 𝓢(EuclideanSpace ℝ ι, ℂ)} {G : C(UnitAddTorus ι, ℂ)}
    (hG : ∀ y : ι → ℝ, G (fun i => y i) = ∑' k, s (toLp 2 y + integerPoint k)) (m : ι → ℤ) :
    UnitAddTorus.mFourierCoeff G m = 𝓕 s (integerPoint m) := by
  let g (y : ι → ℝ) : ℂ := 𝐞 (-⟪toLp 2 y, integerPoint m⟫) • s (toLp 2 y)
  have hg : Integrable g := (PiLp.volume_preserving_toLp ι).integrable_comp_of_integrable
    ((Real.fourierIntegral_convergent_iff (integerPoint m)).2 s.integrable)
  rw [fourier_coe, Real.fourier_eq, ← (PiLp.volume_preserving_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding, UnitAddTorus.mFourierCoeff_eq_integral _ _ fun _ => (0 : ℤ),
    ← (hasSum_cube hg).tsum_eq, integral_tsum_of_summable_integral_norm (fun k => (hg.comp_add_right _).integrableOn)
      (hasSum_cube hg.norm).summable]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [mFourier_coe, smul_eq_mul]
  rw [hG y, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have point : toLp 2 (y + fun i => (k i : ℝ)) = toLp 2 y + integerPoint k := rfl
  simp only [g, point, inner_add_left, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, fourierChar_integerPoint k m,
    Circle.smul_def, smul_eq_mul, map_neg, inner_neg_right, real_inner_comm (toLp 2 y), mul_one]

private theorem poisson_one (s : 𝓢(EuclideanSpace ℝ ι, ℂ)) (x : EuclideanSpace ℝ ι) :
    ∑' k, s (x + integerPoint k) = ∑' m, 𝓕 s (integerPoint m) * 𝐞 ⟪integerPoint m, x⟫ := by
  obtain ⟨G, hG⟩ := exists_periodization s
  have series := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := G)
    (by simpa [funext (mFourierCoeff_eq hG)] using summable_add (𝓕 s) 0) fun i => x.ofLp i
  simp only [mFourierCoeff_eq hG, mFourier_coe, smul_eq_mul] at series
  exact (hG _).symm.trans series.tsum_eq.symm

/-- A Schwartz function is summable over a translate of `A ℤ^n`. -/
theorem summable_schwartz_map (s : 𝓢(EuclideanSpace ℝ ι, ℂ)) (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : Summable fun k => s (x + A (integerPoint k)) := by
  simpa using summable_add (compCLMOfContinuousLinearEquiv ℝ A s) (A.symm x)

/-- The Poisson summation formula for the lattice `A ℤ^n`; `A'` is the inverse of the adjoint of `A`. -/
theorem poisson_schwartz_map (s : 𝓢(EuclideanSpace ℝ ι, ℂ)) (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    {A' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (adj : ∀ ξ y, ⟪A' ξ, A y⟫ = ⟪ξ, y⟫) (x : EuclideanSpace ℝ ι) :
    ∑' k, s (x + A (integerPoint k)) =
      (|LinearMap.det A.toLinearEquiv.toLinearMap|⁻¹ : ℝ) * ∑' m,
        𝓕 s (A' (integerPoint m)) * 𝐞 ⟪A' (integerPoint m), x⟫ := by
  have transform (ξ) : 𝓕 (compCLMOfContinuousLinearEquiv ℝ A s) ξ =
      (|LinearMap.det A.toLinearEquiv.toLinearMap|⁻¹ : ℝ) * 𝓕 s (A' ξ) := by
    have change := integral_map_equiv (μ := volume) A.toHomeomorph.toMeasurableEquiv fun y => 𝐞 (-⟪y, A' ξ⟫) • s y
    rw [show Measure.map A.toHomeomorph.toMeasurableEquiv volume = _ from
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume A.toLinearEquiv.isUnit_det'.ne_zero] at change
    simpa [fourier_coe, Real.fourier_eq, real_inner_comm (A' ξ), adj, real_inner_comm ξ, abs_inv] using change.symm
  have := poisson_one (compCLMOfContinuousLinearEquiv ℝ A s) (A.symm x)
  simp only [transform, ← adj _ (A.symm x)] at this
  simpa [tsum_mul_left, mul_assoc] using this

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Transfer.Overlattice
import QL.P03.Levels.Center
import QL.P02.Lwe.Embedding
public import QL.Gauss.Continuous.Normal
import QL.P03.Quotient.Accept
public import QLStatement.P03.Lemmas.Pairs

/-! # Paper 3, Lemma 16.2 and (16.1): pairs from challenges, the two distinguishers with real numbers

The space `F` is the span `V` of `X`. Distributions that depend on a random point are composed with `Measure.bind`. -/

public section

namespace QL.P03

open P02 Euclid MeasureTheory Real
open scoped InnerProductSpace Pointwise

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Submodule ℤ F} {k k' m q p : ℕ}

/-! ## The maps `J`, `K` and `Σ'` -/

theorem mapK_apply (v : F) : mapK F v = WithLp.toLp 2 (v, 0) := rfl

theorem mapJ_apply (ub v : F) : mapJ ub v = WithLp.toLp 2 (v, -⟪ub, v⟫_ℝ) := rfl

private theorem norm_mapJ_sq (ub v : F) : ‖mapJ ub v‖ ^ 2 = ‖v‖ ^ 2 + ⟪ub, v⟫_ℝ ^ 2 := by
  simp [mapJ_apply, WithLp.prod_norm_sq_eq_of_L2]

theorem norm_mapJ_sq_le (ub v : F) : ‖mapJ ub v‖ ^ 2 ≤ (1 + ‖ub‖ ^ 2) * ‖v‖ ^ 2 := by
  grw [norm_mapJ_sq, ← sq_abs ⟪ub, v⟫_ℝ, abs_real_inner_le_norm]
  exact le_of_eq (by ring)

section
variable [FiniteDimensional ℝ F]

theorem adjoint_mapK (G : Ext F) : LinearMap.adjoint (mapK F) G = G.fst :=
  ext_inner_left ℝ fun v => by simp [LinearMap.adjoint_inner_right, mapK_apply]

theorem adjoint_mapJ (ub : F) (G : Ext F) : LinearMap.adjoint (mapJ ub) G = G.fst - G.snd • ub := by
  refine ext_inner_left ℝ fun v => ?_
  rw [LinearMap.adjoint_inner_right, inner_sub_right, real_inner_smul_right, real_inner_comm ub]
  simp [mapJ_apply, sub_eq_add_neg]

theorem inner_sigma' (ub : F) (G G' : Ext F) : ⟪sigma' ub G, G'⟫_ℝ =
    ⟪G, G'⟫_ℝ - 1 / 2 * ⟪G.fst, G'.fst⟫_ℝ - 1 / 4 * ⟪G.fst - G.snd • ub, G'.fst - G'.snd • ub⟫_ℝ := by
  rw [← adjoint_mapJ, ← adjoint_mapJ, ← adjoint_mapK, ← adjoint_mapK, LinearMap.adjoint_inner_right,
    LinearMap.adjoint_inner_right]
  simp only [sigma', LinearMap.sub_apply, inner_sub_left, LinearMap.smul_apply, real_inner_smul_left]
  rfl

/-- Proof of Lemma 16.2: `‖J‖² = 1 + ‖ū‖²`, for `V ≠ 0`. -/
theorem opNorm_mapJ_sq [Nontrivial F] (ub : F) : ‖(mapJ ub).toContinuousLinearMap‖ ^ 2 = 1 + ‖ub‖ ^ 2 := by
  have pos : 0 ≤ 1 + ‖ub‖ ^ 2 := by positivity
  have upper : ‖(mapJ ub).toContinuousLinearMap‖ ≤ √(1 + ‖ub‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _) fun v => le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt pos]
    exact norm_mapJ_sq_le ub v
  obtain ⟨v, hv, parallel⟩ : ∃ v : F, v ≠ 0 ∧ ⟪ub, v⟫_ℝ ^ 2 = ‖ub‖ ^ 2 * ‖v‖ ^ 2 := by
    obtain rfl | h := eq_or_ne ub 0
    · exact (exists_ne 0).imp fun v hv => ⟨hv, by simp⟩
    · exact ⟨ub, h, by rw [real_inner_self_eq_norm_sq, ← sq]⟩
  refine le_antisymm ((le_sqrt (ContinuousLinearMap.opNorm_nonneg _) pos).1 upper)
    (le_of_mul_le_mul_right ?_ (pow_pos (norm_pos_iff.2 hv) 2))
  calc (1 + ‖ub‖ ^ 2) * ‖v‖ ^ 2 = ‖mapJ ub v‖ ^ 2 := by rw [norm_mapJ_sq, parallel, add_mul, one_mul]
    _ ≤ (‖(mapJ ub).toContinuousLinearMap‖ * ‖v‖) ^ 2 := by
      gcongr
      exact (mapJ ub).toContinuousLinearMap.le_opNorm v
    _ = _ := mul_pow ..

/-- PAPER. P03 Lemma 16.2, proof: `Σ' ⪰ 0`, because `‖J‖² = 1 + ‖ū‖² ≤ 2`. -/
theorem isPositive_sigma' {ub : F} (h : ‖ub‖ ≤ 1) : (sigma' ub).IsPositive := by
  refine ⟨fun G G' => ?_, fun G => ?_⟩
  · rw [real_inner_comm _ G, inner_sigma', inner_sigma', real_inner_comm G, real_inner_comm G.fst,
      real_inner_comm (G.fst - _)]
  set v := LinearMap.adjoint (mapJ ub) G with hv
  have adjoint : ‖v‖ ^ 2 ≤ ‖mapJ ub v‖ * ‖G‖ := by
    rw [← real_inner_self_eq_norm_sq, hv, LinearMap.adjoint_inner_right]
    exact real_inner_le_norm ..
  have bound : ‖mapJ ub v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
    obtain trivial | _ := subsingleton_or_nontrivial F
    · simp [Subsingleton.elim v 0]
    calc ‖mapJ ub v‖ ^ 2 ≤ (‖(mapJ ub).toContinuousLinearMap‖ * ‖v‖) ^ 2 := by
          gcongr
          exact (mapJ ub).toContinuousLinearMap.le_opNorm v
      _ = (1 + ‖ub‖ ^ 2) * ‖v‖ ^ 2 := by rw [mul_pow, opNorm_mapJ_sq]
      _ ≤ 2 * ‖v‖ ^ 2 := by grw [h, one_pow, one_add_one_eq_two]
  simp only [RCLike.re_to_real, inner_sigma', ← adjoint_mapJ, ← hv, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg (‖mapJ ub v‖ / 2 - ‖G‖), sq_nonneg ‖G.snd‖, WithLp.prod_norm_sq_eq_of_L2 G]

end

/-! ## Pairs from challenges -/

instance : MeasurableAdd₂ (P02.Pair k q) :=
  have : Countable (ZMod q) := (ZMod.intCast_surjective (n := q)).countable
  ⟨(measurable_fst.fst.add measurable_snd.fst).prodMk (measurable_fst.snd.add measurable_snd.snd)⟩

section
variable (O : Over X k q) (σ χ : ℝ)

variable {σ χ} {ε₁ : ℝ} {x ub : F}

instance (G : Ext F) : IsProbabilityMeasure (pairAt O σ χ x G) := PMF.toMeasure.isProbabilityMeasure _

instance : IsProbabilityMeasure (O.pairLaw x σ χ) := by
  unfold Over.pairLaw
  infer_instance

theorem measurable_pair (x : F) (z : O.Y) : Measurable (O.pair x z) :=
  measurable_const.prodMk (AddCircle.measurable_mk'.comp (measurable_const_add _))

private theorem Smooth.eta_le_div {O : Over X k q} (h : Smooth O σ χ ε₁) : smoothingParameter ε₁ O.Y ≤ σ / √2 :=
  (le_div_iff₀' (by positivity)).2 h.eta_le

variable [FiniteDimensional ℝ F]

/-- Lemma 16.2: `z̄` is drawn from the discrete Gaussian of width `1/√2` on `σ⁻¹ Y` with center `c`. -/
theorem map_barLaw {Y : Submodule ℤ F} (h : IsDiscreteLattice Y) (hσ : 0 < σ) (c : F) :
    (barLaw Y σ c).map (fun z : Y => σ⁻¹ • (z : F)) = (latticeGaussian (σ⁻¹ • Y) (1 / √2) c).map (↑) := by
  rw [barLaw, map_smul_latticeGaussian h (by positivity) (inv_pos.2 hσ), inv_smul_smul₀ hσ.ne', ← mul_div_assoc,
    inv_mul_cancel₀ hσ.ne']

instance : Countable O.Y := have := O.isLat; countable_of_Lindelof_of_discrete

/-- A translation of `G` by `(y / σ, r)` adds `(𝖺(y), ⟨x, y⟩ + χ r)` to the pair. -/
theorem pairAt_add (hσ : 0 < σ) (G : Ext F) (y : O.Y) (r : ℝ) :
    pairAt O σ χ x (G + WithLp.toLp 2 (σ⁻¹ • (y : F), r)) = (pairAt O σ χ x G).map (· + O.pair x y (χ * r)) := by
  have center : σ • (G + WithLp.toLp 2 (σ⁻¹ • (y : F), r)).fst = σ • G.fst + y := by simp [hσ.ne']
  have pair (z : O.Y) : O.pair x (z + y) (χ * (G + WithLp.toLp 2 (σ⁻¹ • (y : F), r)).snd) =
      O.pair x z (χ * G.snd) + O.pair x y (χ * r) := by
    simp [Over.pair, inner_add_right, mul_add, add_add_add_comm]
  rw [pairAt, pairAt, PMF.toMeasure_map _ _ (measurable_add_const _), barLaw, barLaw, center,
    latticeGaussian_add O.isLat (by positivity), PMF.map_comp, PMF.map_comp]
  simp only [Function.comp_def, pair]

theorem sigma'_nonneg {ub : F} (h : ‖ub‖ ≤ 1) : 0 ≤ (sigma' ub).toContinuousLinearMap :=
  ContinuousLinearMap.nonneg_iff_isPositive.2 ((ContinuousLinearMap.isPositive_toLinearMap_iff _).1
    (isPositive_sigma' h))

theorem qf_sigma' (ub : F) : Operator.qf (sigma' ub).toContinuousLinearMap = fun G => ⟪sigma' ub G, G⟫_ℝ :=
  funext fun G => (Operator.qf_eq _ G).trans (real_inner_comm ..)

variable [MeasurableSpace F] [BorelSpace F]

theorem pairAt_eq (x : F) (G : Ext F) :
    pairAt O σ χ x G = (barLaw O.Y σ G.fst).toMeasure.map fun z => O.pair x z (χ * G.snd) :=
  (PMF.toMeasure_map _ _ .of_discrete).symm

theorem pairLaw_eq_bind :
    O.pairLaw x σ χ = (latticeGaussian O.Y σ 0).toMeasure.bind fun z => (gaussianMeasure ℝ χ).map (O.pair x z) := by
  ext B hB
  rw [Over.pairLaw, PMF.mix_apply _ _ hB, Measure.bind_apply hB Measurable.of_discrete.aemeasurable, ← PMF.mix_dirac,
    PMF.lintegral_mix]
  simp only [lintegral_dirac]

@[fun_prop] theorem measurable_pairAt : Measurable (pairAt O σ χ x) := by
  rw [funext (pairAt_eq O x)]
  exact measurable_map_latticeGaussian O.isLat _ (by fun_prop) fun z => (measurable_pair O x z).comp (by fun_prop)

@[fun_prop] theorem measurable_mapJ : Measurable (mapJ ub) := (mapJ ub).continuous_of_finiteDimensional.measurable

theorem measurable_chEmb : Measurable (chEmb O σ χ x) :=
  Measurable.measurable_bind_left ((measurable_pairAt O).comp (by fun_prop))

theorem measurable_chTorus : Measurable (chTorus O σ χ ub) :=
  Measurable.measurable_bind_left ((measurable_pairAt O).comp (by fun_prop))

instance (P : Ext F) : IsProbabilityMeasure (chEmb O σ χ x P) :=
  Measure.isProbabilityMeasure_bind_of_measurable (by fun_prop)

instance (c : F) : IsProbabilityMeasure (chTorus O σ χ ub c) :=
  Measure.isProbabilityMeasure_bind_of_measurable (by fun_prop)

instance (μ : Measure (Ext F)) [IsProbabilityMeasure μ] : IsProbabilityMeasure (μ.bind (chEmb O σ χ x)) :=
  Measure.isProbabilityMeasure_bind_of_measurable (measurable_chEmb O)

instance (μ : Measure F) [IsProbabilityMeasure μ] : IsProbabilityMeasure (μ.bind (chTorus O σ χ ub)) :=
  Measure.isProbabilityMeasure_bind_of_measurable (measurable_chTorus O)

theorem chEmb_add (hσ : 0 < σ) (P : Ext F) (y : O.Y) (r : ℝ) :
    chEmb O σ χ x (P + WithLp.toLp 2 (σ⁻¹ • (y : F), r)) = (chEmb O σ χ x P).map (· + O.pair x y (χ * r)) := by
  rw [chEmb, chEmb, Measure.map_bind _ (by fun_prop) (measurable_add_const _)]
  simp only [← pairAt_add O hσ, add_right_comm P]

/-- A translation of `c` by `y` adds `(𝖺(y), 0)` to the pair. -/
theorem chTorus_add (hσ : 0 < σ) (c : F) (y : O.Y) :
    chTorus O σ χ ub (c + y) = (chTorus O σ χ ub c).map (· + (O.lab y, 0)) := by
  have summand : O.pair ((χ / σ) • ub) y (χ * (σ⁻¹ * -⟪ub, (y : F)⟫_ℝ)) = (O.lab y, 0) := by
    rw [Over.pair, real_inner_smul_left, ← AddCircle.coe_zero]
    congr 2
    ring
  rw [chTorus, chTorus, Measure.map_bind _ (by fun_prop) (measurable_add_const _), ← summand]
  simp only [map_add, smul_add, add_right_comm (σ⁻¹ • mapJ ub c), ← pairAt_add O hσ]
  rfl

/-- For the vectors of `Λ(x)` the summand is `0`. -/
private theorem per_chEmb (hσ : 0 < σ) (hχ : 0 < χ) : Periodic (lamOf X σ χ x) (chEmb O σ χ x) := by
  rintro _ ⟨v, hv, i, rfl⟩ P
  rw [chEmb_add O hσ P ⟨v, O.le hv⟩, mul_div_cancel₀ _ hχ.ne', (O.pair_eq_zero_iff hσ hχ _ _).2 ⟨v, hv, i, rfl⟩]
  simp

/-- The same, as `σ⁻¹ J X ⊆ Λ(u)`. -/
private theorem per_chTorus (hσ : 0 < σ) : Periodic X (chTorus O σ χ ub) := fun y hy c => by
  rw [chTorus_add O hσ c ⟨y, O.le hy⟩, (O.ker _).2 hy]
  simp [← Prod.zero_eq_mk]

/-! ### Gaussian challenges -/

variable (F) in
/-- The distribution of `G` for Gaussian challenges: `G_V ∼ ν_(1/√2)` and `G_ℝ ∼ ν_1` are independent. -/
private noncomputable def lawG : Measure (Ext F) :=
  ((gaussianMeasure F (1 / √2)).prod (gaussianMeasure ℝ 1)).map (WithLp.toLp 2)

private instance : IsProbabilityMeasure (lawG F) := by
  unfold lawG
  infer_instance

private theorem half_width : (1 / √2) ^ 2 = 1 / 2 := by simp

/-- The covariance of `G` is `(Id - K Kᵀ / 2) / 2π`. -/
private theorem centered_lawG : Centered (lawG F) fun t => ‖t‖ ^ 2 - 1 / 2 * ‖t.fst‖ ^ 2 := by
  unfold lawG
  convert (centered_gaussianMeasure (1 / √2)).map_prod (centered_gaussianMeasure 1) (W := Ext F)
    (WithLp.measurable_toLp ..)
    WithLp.fst WithLp.snd fun _ _ _ => rfl using 2 with t
  rw [half_width, WithLp.prod_norm_sq_eq_of_L2]
  ring

private theorem centered_sigma' (hu : ‖ub‖ ≤ 1) : Centered (normal (sigma' ub).toContinuousLinearMap) fun t =>
    ‖t‖ ^ 2 - 1 / 2 * ‖t.fst‖ ^ 2 - 1 / 4 * ‖t.fst - t.snd • ub‖ ^ 2 := by
  simpa only [qf_sigma', inner_sigma', real_inner_self_eq_norm_sq] using centered_normal (sigma'_nonneg hu)

variable {O}

private theorem Smooth.maxLog_lawG (h : Smooth O σ χ ε₁) :
    MaxLog ((lawG F).bind (pairAt O σ χ x)) (O.pairLaw x σ χ) (eps₂ ε₁) := by
  have hs : 0 < σ / √2 := div_pos h.σ_pos (by positivity)
  have draw : Measurable fun c => (latticeGaussian O.Y (σ / √2) c).toMeasure :=
    measurable_toMeasure_latticeGaussian O.isLat _
  have noise : Measurable fun z => (gaussianMeasure ℝ χ).map (O.pair x z) := .of_discrete
  have pair : Measurable fun w : O.Y × ℝ => O.pair x w.1 (χ * w.2) :=
    measurable_from_prod_countable_right fun z => (measurable_pair O x z).comp (measurable_const_mul χ)
  have center : gaussianMeasure F (σ / √2) = (gaussianMeasure F (1 / √2)).map (σ • ·) := by
    rw [gaussianMeasure_map_smul, mul_one_div]
  have error (z : O.Y) :
      (gaussianMeasure ℝ χ).map (O.pair x z) = (gaussianMeasure ℝ 1).map fun r => O.pair x z (χ * r) := by
    rw [← mul_one χ, ← gaussianMeasure_map_smul, Measure.map_map (measurable_pair O x z) (measurable_const_smul χ),
      mul_one]
    rfl
  have given (c : F) : ((gaussianMeasure ℝ 1).bind fun r => pairAt O σ χ x (WithLp.toLp 2 (c, r))) =
      (barLaw O.Y σ c).toMeasure.bind fun z => (gaussianMeasure ℝ χ).map (O.pair x z) := by
    simpa only [pairAt_eq, error, WithLp.toLp_fst, WithLp.toLp_snd] using
      Measure.bind_map_comm (barLaw O.Y σ c).toMeasure (gaussianMeasure ℝ 1) pair
  have := Measure.isProbabilityMeasure_bind_of_measurable (μ := gaussianMeasure F (σ / √2)) draw
  have := Measure.isProbabilityMeasure_bind_of_measurable
    (μ := (gaussianMeasure F (σ / √2)).bind fun c => (latticeGaussian O.Y (σ / √2) c).toMeasure) noise
  have := Measure.isProbabilityMeasure_bind_of_measurable (μ := (latticeGaussian O.Y (√2 * (σ / √2)) 0).toMeasure) noise
  have near := maxLog_of_proportional
    ((proportional_bind_gauss (spans_over O h.spans) hs h.ε_pos h.ε_lt h.eta_le_div).bind noise) h.ε_pos h.ε_lt
  rw [mul_div_cancel₀ _ (by positivity), ← pairLaw_eq_bind, Measure.bind_bind draw.aemeasurable noise.aemeasurable,
    center, Measure.bind_map _ (measurable_const_smul σ) ((Measure.measurable_bind' noise).fun_comp draw)] at near
  rwa [lawG, Measure.bind_map _ (WithLp.measurable_toLp ..) (measurable_pairAt O),
    Measure.prod_bind _ _ ((measurable_pairAt O).fun_comp (WithLp.measurable_toLp ..)), funext given]

private theorem Smooth.maxLog_chEmb (h : Smooth O σ χ ε₁) :
    MaxLog ((gaussianMeasure (Ext F) (1 / √2)).bind (chEmb O σ χ x)) (O.pairLaw x σ χ) (eps₂ ε₁) := by
  have hf : Measurable fun w : Ext F × ℝ => w.1 + WithLp.toLp 2 (0, w.2) := by fun_prop
  have law : lawG F = ((gaussianMeasure (Ext F) (1 / √2)).prod (gaussianMeasure ℝ (1 / √2))).map
      fun w => w.1 + WithLp.toLp 2 (0, w.2) := by
    refine centered_lawG.ext ((centered_gaussianMeasure _).map_prod (centered_gaussianMeasure _) hf id WithLp.snd ?_)
      fun t => ?_
    · simp [inner_add_left]
    · rw [half_width, id, WithLp.prod_norm_sq_eq_of_L2]
      ring
  have near := h.maxLog_lawG (x := x)
  rwa [law, Measure.bind_map _ hf (by fun_prop), Measure.prod_bind _ _ (by fun_prop)] at near

private theorem Smooth.maxLog_chTorus (h : Smooth O σ χ ε₁) (hu : ‖ub‖ ≤ 1) :
    MaxLog ((gaussianMeasure F (σ / 2)).bind (chTorus O σ χ ub)) (O.pairLaw ((χ / σ) • ub) σ χ) (eps₂ ε₁) := by
  have hσ : 0 < σ := h.σ_pos
  have hf : Measurable fun w : F × Ext F => σ⁻¹ • mapJ ub w.1 + w.2 := by fun_prop
  have adjoint (t : Ext F) (c : F) (P : Ext F) :
      ⟪σ⁻¹ • mapJ ub c + P, t⟫_ℝ = ⟪c, σ⁻¹ • (t.fst - t.snd • ub)⟫_ℝ + ⟪P, t⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, ← adjoint_mapJ, LinearMap.adjoint_inner_right]
  have law : lawG F = ((gaussianMeasure F (σ / 2)).prod (normal
    (sigma' ub).toContinuousLinearMap)).map fun w => σ⁻¹ • mapJ ub w.1 + w.2 := by
    refine centered_lawG.ext ((centered_gaussianMeasure _).map_prod (centered_sigma' hu) hf _ id adjoint) fun t => ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hσ.le, id]
    field
  have near := h.maxLog_lawG (x := (χ / σ) • ub)
  rwa [law, Measure.bind_map _ hf (by fun_prop), Measure.prod_bind _ _ (by fun_prop)] at near

/-! ### Uniform challenges -/

variable (O)

/-- The number `b' = ⟨𝐧, P'⟩ + ⟨ū, ω⟩`, as a function of `P'` and `σ ω`. -/
private noncomputable def secondEntry (σ : ℝ) (ub : F) (w : Ext F × F) : ℝ :=
  ⟪(WithLp.toLp 2 (ub, 1) : Ext F), w.1⟫_ℝ + ⟪ub, σ⁻¹ • w.2⟫_ℝ

/-- The map `b' ↦ χ b' mod 1`. -/
private noncomputable def scaleMod (χ b : ℝ) : UnitAddCircle := (χ • b : ℝ)

omit [FiniteDimensional ℝ F] in
@[fun_prop] private theorem measurable_second : Measurable (secondEntry σ ub) := by
  unfold secondEntry
  fun_prop

@[fun_prop] private theorem measurable_scaleMod : Measurable (scaleMod χ) :=
  AddCircle.measurable_mk'.comp (measurable_const_smul χ)

/-- For `ω ∼ ν_(1/√2)` the number `b'` is Gaussian of squared width `1 + ‖ū‖²`. -/
private theorem map_second (hu : ‖ub‖ ≤ 1) (hσ : 0 < σ) :
    ((normal (sigma' ub).toContinuousLinearMap).prod (gaussianMeasure F (σ / √2))).map
      (secondEntry σ ub) = gaussianMeasure ℝ √(1 + ‖ub‖ ^ 2) := by
  have adjoint (t : ℝ) (P : Ext F) (c : F) :
      ⟪secondEntry σ ub (P, c), t⟫_ℝ = ⟪P, t • WithLp.toLp 2 (ub, 1)⟫_ℝ + ⟪c, (t * σ⁻¹) • ub⟫_ℝ := by
    simp only [secondEntry, real_inner_smul_right, Real.inner_apply, real_inner_comm P, real_inner_comm c]
    ring
  refine ((centered_sigma' hu).map_prod (centered_gaussianMeasure _) measurable_second _ _ adjoint).ext
    (centered_gaussianMeasure _) fun t => ?_
  rw [sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2]
  simp [norm_smul, mul_pow, div_pow]
  field

private theorem map_snd_pairAt (hσ : 0 < σ) (c : F) (P : Ext F) :
    (pairAt O σ χ ((χ / σ) • ub) (σ⁻¹ • mapJ ub c + P)).map Prod.snd =
      (offset O.Y (σ / √2) (c + σ • P.fst)).map fun ω => scaleMod χ (secondEntry σ ub (P, ω)) := by
  have center : σ • (σ⁻¹ • mapJ ub c + P).fst = c + σ • P.fst := by simp [mapJ_apply, hσ.ne']
  have entry (z : F) : ⟪(χ / σ) • ub, z⟫_ℝ + χ * (σ⁻¹ • mapJ ub c + P).snd =
      χ • secondEntry σ ub (P, z - (c + σ • P.fst)) := by
    simp [secondEntry, mapJ_apply, inner_smul_left, inner_smul_right, inner_sub_right, inner_add_right]
    field
  rw [pairAt_eq, offset_eq O.isLat, Measure.map_map measurable_snd .of_discrete,
    Measure.map_map (by fun_prop) .of_discrete, barLaw, center]
  simp only [Function.comp_def, Over.pair, entry, scaleMod]

/-- Given `P'`, the coset `G_V + σ⁻¹ Y` is uniform; so `ω` is independent of `P'`. -/
private theorem map_snd_bind_unif_chTorus (h : IsFullRankLattice X) (hσ : 0 < σ) :
    ((unif X).bind (chTorus O σ χ ub)).map Prod.snd =
    ((normal (sigma' ub).toContinuousLinearMap).prod ((unif O.Y).bind (offset O.Y (σ / √2)))).map fun w => scaleMod χ
      (secondEntry σ ub w) := by
  have := h.isProbabilityMeasure_unif
  have := (spans_over O h).isProbabilityMeasure_unif
  have ho : Measurable (offset O.Y (σ / √2)) := measurable_offset O.isLat _
  have per : Periodic O.Y (offset O.Y (σ / √2)) := per_offset O.isLat (by positivity)
  have := Measure.isProbabilityMeasure_bind_of_measurable (μ := unif O.Y) ho
  have hL : Measurable fun w : F × Ext F => pairAt O σ χ ((χ / σ) • ub) (σ⁻¹ • mapJ ub w.1 + w.2) := by fun_prop
  have hL' : Measurable fun w : Ext F × F => pairAt O σ χ ((χ / σ) • ub) (σ⁻¹ • mapJ ub w.2 + w.1) := by fun_prop
  have swap : (unif X).bind (chTorus O σ χ ub) = (normal (sigma' ub).toContinuousLinearMap).bind fun P =>
    (unif X).bind fun c =>
      pairAt O σ χ ((χ / σ) • ub) (σ⁻¹ • mapJ ub c + P) := by
    rw [← Measure.bind_comm (μ := unif X)
      (f := fun c P => pairAt O σ χ ((χ / σ) • ub) (σ⁻¹ • mapJ ub c + P)) hL]
    unfold chTorus
    dsimp only
  have given (P : Ext F) : ((unif X).bind fun c => pairAt O σ χ ((χ / σ) • ub) (σ⁻¹ • mapJ ub c + P)).map Prod.snd =
      ((unif O.Y).bind (offset O.Y (σ / √2))).map fun ω => scaleMod χ (secondEntry σ ub (P, ω)) := by
    rw [Measure.map_bind _ (by fun_prop) measurable_snd, ← bind_unif_of_le h (spans_over O h) O.le ho per,
      ← bind_unif_add h ho (fun y hy => per y (O.le hy)) (σ • P.fst), Measure.map_bind _ (by fun_prop) (by fun_prop)]
    simp only [map_snd_pairAt O hσ]
  rw [swap, Measure.map_bind _ (Measurable.measurable_bind_left (f := fun P c => _) hL') measurable_snd,
    Measure.map_prod_eq_bind _ _ (by fun_prop), funext given]

variable [NeZero q]

private theorem map_add_uniformLaw (a : Fin k → ZMod q) :
    (uniformLaw (Fin k → ZMod q)).toMeasure.map (a + ·) = (uniformLaw _).toMeasure := by
  rw [PMF.toMeasure_map _ _ .of_discrete, PMF.map_uniform_of_bijective (f := (a + ·)) (Equiv.addLeft a).bijective]

private theorem map_add_unifPair (a : P02.Pair k q) : (unifPair k q).map (a + ·) = unifPair k q := by
  rw [unifPair]
  conv_rhs => rw [← map_add_uniformLaw a.1, ← map_add_left_eq_self volume a.2,
    Measure.map_prod_map _ _ (measurable_const_add _) (measurable_const_add _)]
  rfl

private theorem bind_unif_chEmb {q : ℕ} (O : Over X k q) [NeZero q] (h : IsFullRankLattice X) (hσ : 0 < σ)
    (hχ : 0 < χ) :
    (unif (lamOf X σ χ x)).bind (chEmb O σ χ x) = unifPair O.k' q := by
  have := (spans_lamOf h hσ hχ x).isProbabilityMeasure_unif
  refine (eq_bind_of_invariant _ (unifPair O.k' q) measurable_add fun (a, b) => ?_).trans (by simp [map_add_unifPair])
  obtain ⟨y, rfl⟩ := O.surj a
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective b
  have summand : O.pair x y (χ * ((t - ⟪x, (y : F)⟫_ℝ) / χ)) = (O.lab y, ↑t) := by
    rw [Over.pair, mul_div_cancel₀ _ hχ.ne', add_sub_cancel]
  simp only [Measure.map_bind _ (measurable_chEmb O) (measurable_add_const _), ← summand, ← chEmb_add O hσ]
  exact bind_unif_add (spans_lamOf h hσ hχ x) (measurable_chEmb O) (per_chEmb O hσ hχ) _

/-- For uniform challenges the first entry is uniform and independent of the second entry. -/
private theorem bind_uniformLaw_chTorus_eq_prod (h : IsFullRankLattice X) (hσ : 0 < σ) :
    (unif X).bind (chTorus O σ χ ub) =
    (uniformLaw _).toMeasure.prod (((unif X).bind (chTorus O σ χ ub)).map Prod.snd) := by
  have := h.isProbabilityMeasure_unif
  have hf : Measurable fun w : P02.Pair O.k' q × (Fin O.k' → ZMod q) => w.1 + (w.2, 0) := by fun_prop
  have shifted (w : P02.Pair O.k' q) : (uniformLaw (Fin O.k' → ZMod q)).toMeasure.map (fun a => w + (a, 0)) =
      (uniformLaw _).toMeasure.map fun a => (a, w.2) := by
    conv_rhs => rw [← map_add_uniformLaw w.1, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Prod.add_def, Function.comp_def]
  refine (eq_bind_of_invariant _ (uniformLaw _).toMeasure hf fun a => ?_).trans ?_
  · obtain ⟨y, rfl⟩ := O.surj a
    simp only [Measure.map_bind _ (measurable_chTorus O) (measurable_add_const _), ← chTorus_add O hσ]
    exact bind_unif_add h (measurable_chTorus O) (per_chTorus O hσ) _
  · rw [← Measure.prod_swap, Measure.map_prod_eq_bind _ _ measurable_swap, Measure.bind_map _ measurable_snd
      (Measure.measurable_map_right _ (f := fun a b => (a, b).swap) measurable_swap)]
    simp only [shifted, Prod.swap]

private theorem Smooth.maxLog_unif_chTorus {q : ℕ} [NeZero q] {O : Over X k q} (h : Smooth O σ χ ε₁) (hu : ‖ub‖ ≤ 1) :
    MaxLog ((unif X).bind (chTorus O σ χ ub)) (sample₀ O.k' q (χ * √(1 + ‖ub‖ ^ 2))) (eps₂ ε₁) := by
  have hs : 0 < σ / √2 := div_pos h.σ_pos (by positivity)
  have hb : Measurable fun w => scaleMod χ (secondEntry σ ub w) := by fun_prop
  have := (spans_over O h.spans).isProbabilityMeasure_unif
  have := Measure.isProbabilityMeasure_bind_of_measurable (μ := unif O.Y) (measurable_offset O.isLat (σ / √2))
  have difference := proportional_bind_offset (spans_over O h.spans) hs h.ε_pos h.ε_lt h.eta_le_div
  have proportional := ((difference.prod_left (normal (sigma' ub).toContinuousLinearMap)).map hb).prod_left
    (uniformLaw (Fin O.k' → ZMod q)).toMeasure
  have near := maxLog_of_proportional proportional h.ε_pos h.ε_lt
  rw [← map_snd_bind_unif_chTorus O h.spans h.σ_pos, ← bind_uniformLaw_chTorus_eq_prod O h.spans h.σ_pos] at near
  rwa [sample₀_eq, ← gaussianMeasure_map_smul, ← map_second hu h.σ_pos,
    Measure.map_map AddCircle.measurable_mk' (measurable_const_smul χ),
    Measure.map_map (AddCircle.measurable_mk'.comp (measurable_const_smul χ)) measurable_second]

/-- PAPER. P03 Lemma 16.2 (a). -/
theorem Smooth.challenge_emb {q : ℕ} [NeZero q] {O : Over X k q} (h : Smooth O σ χ ε₁) (x : F) :
    Periodic (lamOf X σ χ x) (chEmb O σ χ x) ∧ (unif (lamOf X σ χ x)).bind (chEmb O σ χ x) = unifPair O.k' q ∧
      MaxLog ((gaussianMeasure (Ext F) (1 / √2)).bind (chEmb O σ χ x)) (O.pairLaw x σ χ) (eps₂ ε₁) :=
  ⟨per_chEmb O h.σ_pos h.χ_pos, bind_unif_chEmb O h.spans h.σ_pos h.χ_pos, h.maxLog_chEmb⟩

/-- PAPER. P03 Lemma 16.2 (b). -/
theorem Smooth.challenge_torus {q : ℕ} [NeZero q] {O : Over X k q} (h : Smooth O σ χ ε₁) (hu : ‖ub‖ ≤ 1) :
    Periodic X (chTorus O σ χ ub) ∧
      MaxLog ((unif X).bind (chTorus O σ χ ub)) (sample₀ O.k' q (χ * √(1 + ‖ub‖ ^ 2))) (eps₂ ε₁) ∧
      MaxLog ((gaussianMeasure F (σ / 2)).bind (chTorus O σ χ ub)) (O.pairLaw ((χ / σ) • ub) σ χ) (eps₂ ε₁) :=
  ⟨per_chTorus O h.σ_pos, h.maxLog_unif_chTorus hu, h.maxLog_chTorus hu⟩

end

/-! ## The hybrid argument -/

variable [NeZero q] (T : Common.RandomFunction (Common.Samples (ZMod q) (ZMod (2 ^ p)) m k) fun _ => Bool)
  (μ κ ν : Measure (P02.Pair k' q))

/-- The pairs before the place `i` have the distribution `μ`, the pair at `i` has `κ`, the others have `ν`. -/
@[expose] noncomputable def hyb (m i : ℕ) : Measure (Fin m → P02.Pair k' q) :=
  Measure.pi fun j => if j.1 < i then μ else if j.1 = i then κ else ν

/-- The probability that `𝒯` accepts the re-randomization, for a uniform place `i`. -/
@[expose] noncomputable def accHyb : ℝ := (∑ i : Fin m, ∫ y, accR T y ∂hyb μ κ ν m i) / m

/-- The number `θ_i`: `i` pairs with the distribution `μ`, followed by `m - i` pairs with the distribution `ν`. -/
@[expose] noncomputable def thetaHyb (i : ℕ) : ℝ := ∫ y, accR T y ∂Measure.pi fun j : Fin m => if j.1 < i then μ else ν

theorem accHyb_nonneg : 0 ≤ accHyb T μ κ ν :=
  div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg (isAccept_accR T).nonneg) m.cast_nonneg

/-- The mean of `θ_i - θ_(i-1)` is `(θ_m - θ_0) / m`. -/
private theorem accHyb_sub : accHyb T μ μ ν - accHyb T μ ν ν = (thetaHyb T μ ν m - thetaHyb T μ ν 0) / m := by
  have left (i : Fin m) : ∫ y, accR T y ∂hyb μ μ ν m i = thetaHyb T μ ν (i + 1) := by
    refine congrArg (∫ y, accR T y ∂Measure.pi ·) (funext fun j => ?_)
    split_ifs <;> first | rfl | omega
  have right (i : Fin m) : ∫ y, accR T y ∂hyb μ ν ν m i = thetaHyb T μ ν i := by simp only [hyb, thetaHyb, ite_self]
  simp only [accHyb, left, right]
  rw [← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_range fun i => thetaHyb T μ ν (i + 1) - thetaHyb T μ ν i,
    Finset.sum_range_sub]

private theorem thetaHyb_zero : thetaHyb T μ ν 0 = ∫ y, accR T y ∂Measure.pi fun _ => ν := by
  simp [thetaHyb]

private theorem thetaHyb_last : thetaHyb T μ ν m = ∫ y, accR T y ∂Measure.pi fun _ => μ := by
  simp [thetaHyb]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] [IsProbabilityMeasure ν]

instance {c d : Prop} [Decidable c] [Decidable d] : IsProbabilityMeasure (if c then μ else if d then κ else ν) := by
  split_ifs <;> infer_instance

instance (i : ℕ) : IsProbabilityMeasure (hyb μ κ ν m i) := by
  unfold hyb
  infer_instance

theorem accHyb_le_one : accHyb T μ κ ν ≤ 1 := by
  refine div_le_one_of_le₀ ?_ m.cast_nonneg
  simpa using Finset.sum_le_sum (s := .univ) fun (i : Fin m) _ => ((isAccept_accR T).integral_mem (hyb μ κ ν m i)).2

section
variable {α : Type} [MeasurableSpace α] {K : α → Measure (P02.Pair k' q)} (hK : Measurable K)
  [∀ a, IsProbabilityMeasure (K a)]
include hK

omit [NeZero q] in
private theorem measurable_hyb (i : ℕ) : Measurable fun a => hyb μ (K a) ν m i :=
  measurable_measure_pi fun j => by split_ifs; exacts [measurable_const, hK, measurable_const]

private theorem isAccept_slot (i : ℕ) : IsAcceptanceFunction fun a => ∫ y, accR T y ∂hyb μ (K a) ν m i :=
  (isAccept_accR T).integral_left (measurable_hyb μ ν hK i)

theorem measurable_accHyb : Measurable fun a => accHyb T μ (K a) ν :=
  (Finset.measurable_sum _ fun (i : Fin m) _ => (isAccept_slot T μ ν hK i).measurable).div_const _

theorem isAccept_accHyb : IsAcceptanceFunction fun a => accHyb T μ (K a) ν :=
  ⟨measurable_accHyb T μ ν hK, fun _ => accHyb_nonneg .., fun _ => accHyb_le_one ..⟩

variable (ρ : Measure α) [IsProbabilityMeasure ρ]

omit [NeZero q] in
/-- The pair at the place `i` may be drawn first. -/
private theorem hyb_bind (i : Fin m) : hyb μ (ρ.bind K) ν m i = ρ.bind fun a => hyb μ (K a) ν m i := by
  have := Measure.isProbabilityMeasure_bind_of_measurable (μ := ρ) hK
  refine Measure.pi_eq fun s hs => ?_
  have split (κ : Measure (P02.Pair k' q)) : ∏ j : Fin m, (if j.1 < i then μ else if j.1 = i then κ else ν) (s j) =
      κ (s i) * ∏ j ∈ Finset.univ.erase i, (if j.1 < i then μ else ν) (s j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    exact congrArg _ (Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj, Fin.val_inj])
  rw [Measure.bind_apply (.univ_pi hs) (measurable_hyb μ ν hK i).aemeasurable, split,
    Measure.bind_apply (hs i) hK.aemeasurable, ← lintegral_mul_const _ ((Measure.measurable_coe (hs i)).fun_comp hK)]
  simp only [hyb, Measure.pi_pi, split]

theorem integral_accHyb : ∫ a, accHyb T μ (K a) ν ∂ρ = accHyb T μ (ρ.bind K) ν := by
  simp only [accHyb, hyb_bind μ ν hK ρ, (isAccept_accR T).integral_bind ρ (measurable_hyb μ ν hK _)]
  rw [integral_div, integral_finsetSum _ fun (i : Fin m) _ => (isAccept_slot T μ ν hK i).integrable]

end

private theorem abs_accHyb_sub_le (κ' : Measure (P02.Pair k' q)) [IsProbabilityMeasure κ'] :
    |accHyb T μ κ ν - accHyb T μ κ' ν| ≤ κ.totalVariation κ' := by
  have acc := isAccept_accHyb T μ ν Measure.measurable_dirac
  simpa only [integral_accHyb T μ ν Measure.measurable_dirac, Measure.bind_dirac] using
    acc.abs_integral_sub_le_tv κ κ'

/-- The advantage, if the pair at the place `i` is near `μ` in the one case and near `ν` in the other. -/
private theorem abs_adv_sub_le (κ' : Measure (P02.Pair k' q)) [IsProbabilityMeasure κ'] :
    abs (|accHyb T μ κ ν - accHyb T μ κ' ν| - |thetaHyb T μ ν m - thetaHyb T μ ν 0| / m) ≤
      κ.totalVariation μ + κ'.totalVariation ν := by
  rw [← Nat.abs_cast m, ← abs_div, ← accHyb_sub]
  grw [abs_abs_sub_abs_le_abs_sub, sub_sub_sub_comm, abs_sub, abs_accHyb_sub_le, abs_accHyb_sub_le]

/-! ## The two distinguishers -/

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (O : Over X k q) (σ χ : ℝ)

/-- The probability that `𝒯` accepts the re-randomization of `m` pairs associated with `x`, `z ∼ D_(Y,σ)`, `e ∼ ν_χ`. -/
@[expose] noncomputable def aPairs (x : F) : ℝ := ∫ y, accR T y ∂Measure.pi fun _ : Fin m => O.pairLaw x σ χ

/-- The number `a(ū, χ)`. -/
@[expose] noncomputable def aBar (ub : F) : ℝ := aPairs T O σ χ ((χ / σ) • ub)

/-- The probability that `𝒟_(x,χ)` accepts the point `P`. -/
@[expose] noncomputable def accEmb (x : F) (P : Ext F) : ℝ :=
  accHyb T (O.pairLaw x σ χ) (chEmb O σ χ x P) (unifPair O.k' q)

/-- The probability that `𝒟'_(ū,χ)` accepts the point `c`. -/
@[expose] noncomputable def accTorus (ub c : F) : ℝ :=
  accHyb T (O.pairLaw ((χ / σ) • ub) σ χ) (chTorus O σ χ ub c) (sample₀ O.k' q (χ * √(1 + ‖ub‖ ^ 2)))

variable {σ χ} {ε₁ : ℝ} {x u ub : F}

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- For fixed `χ` the number `a(ū, χ)` depends only on the coset `u + X^*`. -/
theorem aPairs_eq (hx : x - u ∈ dual X) : aPairs T O σ χ x = aPairs T O σ χ u := by
  obtain ⟨s, hs, -⟩ := O.existsUnique_secret hx
  have hm := Common.measurable_shiftPair s
  have pair (z : O.Y) : Common.shiftPair s ∘ O.pair u z = O.pair x z := by
    funext e
    simp only [Common.shiftPair, Over.pair, Function.comp, ← hs, ← AddCircle.coe_add, real_inner_comm (x - u),
      inner_sub_left]
    congr 2
    ring
  have law : O.pairLaw x σ χ = (O.pairLaw u σ χ).map (Common.shiftPair s) := by
    simp only [Over.pairLaw, PMF.map_mix _ _ hm, Measure.map_map hm (measurable_pair O u _), pair]
  rw [aPairs, aPairs, law, ← Measure.pi_map_pi fun _ => hm.aemeasurable,
    integral_map (Measurable.of_eval fun i => hm.fun_comp (measurable_pi_apply i)).aemeasurable
      (isAccept_accR T).measurable.aestronglyMeasurable]
  simp only [accR_shift T O.k'_le]

theorem isAcceptOn_accEmb (hσ : 0 < σ) (hχ : 0 < χ) : IsAcceptOn (lamOf X σ χ x) (accEmb T O σ χ x) :=
  ⟨isAccept_accHyb T _ _ (measurable_chEmb O), fun y hy P => by rw [accEmb, per_chEmb O hσ hχ y hy, accEmb]⟩

variable {O} (h : Smooth O σ χ ε₁)
include h

/-- P03 Equation 16.1, first line, for real numbers; the error is at most `2 ε₁`. -/
theorem adv_accEmb (hx : x - (χ / σ) • ub ∈ dual X) :
    |adv (lamOf X σ χ x) (accEmb T O σ χ x) (1 / √2) - |aBar T O σ χ ub - aTop T| / m| ≤ 2 * ε₁ := by
  have := (spans_lamOf h.spans h.σ_pos h.χ_pos x).isProbabilityMeasure_unif
  obtain ⟨-, uniform, gaussian⟩ := h.challenge_emb x
  have hybrid := abs_adv_sub_le T (O.pairLaw x σ χ) ((gaussianMeasure (Ext F) (1 / √2)).bind (chEmb O σ χ x))
    (unifPair O.k' q) (unifPair O.k' q)
  rw [thetaHyb_zero, thetaHyb_last, integral_accR_unifPair T O.k'_le, Measure.tv_self, add_zero] at hybrid
  simp only [adv, mean, accEmb, integral_accHyb T _ _ (measurable_chEmb O), aBar, ← aPairs_eq T O hx, uniform]
  exact hybrid.trans (gaussian.tv_le_two_mul h.ε_pos h.ε_lt)

/-- P03 Equation 16.1, second line, for real numbers; the error is at most `4 ε₁`. -/
theorem adv_accTorus (hu : ‖ub‖ ≤ 1) :
    |adv X (accTorus T O σ χ ub) (σ / 2) - |aBar T O σ χ ub - aT T (χ * √(1 + ‖ub‖ ^ 2))| / m| ≤ 4 * ε₁ := by
  have := h.spans.isProbabilityMeasure_unif
  obtain ⟨-, uniform, gaussian⟩ := h.challenge_torus hu
  have hybrid := abs_adv_sub_le T (O.pairLaw ((χ / σ) • ub) σ χ) ((gaussianMeasure F (σ / 2)).bind (chTorus O σ χ ub))
    (sample₀ O.k' q (χ * √(1 + ‖ub‖ ^ 2))) ((unif X).bind (chTorus O σ χ ub))
  rw [thetaHyb_zero, thetaHyb_last, integral_accR_sample₀ T O.k'_le] at hybrid
  simp only [adv, mean, accTorus, integral_accHyb T _ _ (measurable_chTorus O), aBar, aPairs]
  linarith [gaussian.tv_le_two_mul h.ε_pos h.ε_lt, uniform.tv_le_two_mul h.ε_pos h.ε_lt]

end QL.P03

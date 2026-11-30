/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P02.Lwe.GaussPoint
public import QL.P02.Lwe.Embedding
import QL.Num.Logs.Basic
import QL.P02.Hidden
public import QLStatement.P02.Lemmas.Three.Response
import QL.Prob.Measure.Density
import QL.Analysis.Measure.Inequalities
import QL.Lattice.Smoothing.Smooth
import QL.Gauss.Subgauss.Moments

/-! # Paper 2, Section 20.2: second moments for an invariant function -/

public section

namespace QL.P02

open Euclid InnerProductSpace Real Submodule MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] {m : ℕ}

theorem InvAccept.one [MeasurableSpace E] {G Λ} {ν : Measure E} {Φ : (Fin m → E) → ℝ} (h : InvAccept G Λ ν Φ) :
    InvAccept G Λ ν fun _ : Fin m → E => 1 :=
  { h with meas := measurable_const, mem _ := ⟨zero_le_one, le_rfl⟩, inv _ _ _ _ := rfl }

variable [InnerProductSpace ℝ E]

/-- The `i`-th factor of `𝔈^m`. -/
private noncomputable def factor (i : Fin m) : E →ₗ[ℝ] Tens E (Fin m) :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ LinearMap.single ℝ (fun _ => E) i

private theorem factor_self (i : Fin m) (x : E) : factor i x i = x := by simp [factor]

private theorem inner_factor (i : Fin m) (x : E) (g : Tens E (Fin m)) : ⟪factor i x, g⟫_ℝ = ⟪x, g i⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ e => by simp [factor, e]) (by simp), factor_self]

private theorem norm_factor (i : Fin m) (x : E) : ‖factor i x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, inner_factor, factor_self, ← norm_eq_sqrt_real_inner]

private theorem ker_factor (i : Fin m) : LinearMap.ker (factor (E := E) i) = ⊥ :=
  LinearMap.ker_eq_bot'.2 fun x hx => by simpa [factor_self] using congrArg (· i) hx

variable [FiniteDimensional ℝ E]

private theorem starProjection_factor (Λ : Submodule ℤ E) (i : Fin m) (y : E) :
    (linearSpan (linearImage (factor i) Λ))ᗮ.starProjection (factor i y) =
      factor i ((linearSpan Λ)ᗮ.starProjection y) := by
  rw [linearSpan_linearImage]
  refine eq_starProjection_of_mem_orthogonal ?_ (le_orthogonal_orthogonal _ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    rw [inner_factor, factor_self]
    exact (linearSpan Λ)ᗮ.starProjection_apply_mem y x hx
  · rw [← map_sub]
    exact mem_map_of_mem (by simp)

variable [MeasurableSpace E] [BorelSpace E]

/-- The law of the family `g ∈ 𝔈^m` on an event that has the conditional probability `Φ(g)` given `g`. -/
private noncomputable def eventLaw (ν : Measure E) (Φ : (Fin m → E) → ℝ) : Measure (Tens E (Fin m)) :=
  ((Measure.pi fun _ => ν).withDensity fun g => .ofReal (Φ g)).map (WithLp.toLp 2)

namespace InvAccept

variable {G : AddSubgroup E} {ν : Measure E} {Λ Λ' : Submodule ℤ E} {Φ : (Fin m → E) → ℝ} (h : InvAccept G Λ ν Φ)
include h

/-! ## The bilinear form -/

theorem integrable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F] {f : E → F}
    (hf : Continuous f) {C : ℝ} (le : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖ ^ 2)) (i : Fin m) :
    Integrable (fun g => Φ g • f (g i)) (Measure.pi fun _ => ν) := by
  have := h.gauss.1
  have bound := (measurePreserving_eval (fun _ : Fin m => ν) i).integrable_comp_of_integrable
    (((integrable_const 1).add (h.gauss.integrable_norm_sq h.closed)).const_mul C)
  refine bound.mono' (h.meas.aestronglyMeasurable.smul (hf.comp (continuous_apply i)).aestronglyMeasurable)
    (.of_forall fun g => ?_)
  rw [norm_smul, norm_of_nonneg (h.mem g).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.mem g).2).trans (le _)

private theorem integrable_smul (w : E) (i : Fin m) :
    Integrable (fun g => Φ g • ⟪g i, w⟫_ℝ • g i) (Measure.pi fun _ => ν) := by
  refine h.integrable (f := fun x => ⟪x, w⟫_ℝ • x) (by fun_prop) (C := ‖w‖) (fun x => ?_) i
  grw [norm_smul, norm_inner_le_norm]
  nlinarith [norm_nonneg w]

theorem integrable_mul (w y : E) (i : Fin m) :
    Integrable (fun g => Φ g * (⟪w, g i⟫_ℝ * ⟪y, g i⟫_ℝ)) (Measure.pi fun _ => ν) := by
  refine h.integrable (f := fun x => ⟪w, x⟫_ℝ * ⟪y, x⟫_ℝ) (by fun_prop) (C := ‖w‖ * ‖y‖) (fun x => ?_) i
  grw [norm_mul, norm_inner_le_norm, norm_inner_le_norm]
  nlinarith [mul_nonneg (norm_nonneg w) (norm_nonneg y)]

private theorem inner_integral (w y : E) :
    ⟪y, ∫ g, Φ g • ∑ i, ⟪g i, w⟫_ℝ • g i ∂Measure.pi fun _ => ν⟫_ℝ =
      ∑ i, ∫ g, Φ g * (⟪w, g i⟫_ℝ * ⟪y, g i⟫_ℝ) ∂Measure.pi fun _ => ν := by
  simp only [Finset.smul_sum]
  rw [integral_finsetSum _ fun i _ => h.integrable_smul w i, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_inner (h.integrable_smul w i)]
  simp only [real_inner_smul_right, real_inner_comm w]

/-- The bilinear form of the second-moment difference. -/
theorem inner_response (w y : E) : ⟪y, response ν Φ w⟫_ℝ =
    2 * π * ((∫ g, Φ g ∂Measure.pi fun _ => ν)⁻¹ * ∑ i, ∫ g, Φ g * (⟪w, g i⟫_ℝ * ⟪y, g i⟫_ℝ) ∂(Measure.pi fun _ => ν) -
      ∑ i, ∫ g : Fin m → E, ⟪w, g i⟫_ℝ * ⟪y, g i⟫_ℝ ∂Measure.pi fun _ => ν) := by
  have := h.one.inner_integral w y
  simp only [one_smul, one_mul] at this
  rw [response, real_inner_smul_right, inner_sub_right, real_inner_smul_right, h.inner_integral, this]

omit h in
/-- PAPER. P02 Definition 20.4: the second-moment difference is a self-adjoint linear map. -/
theorem exists_isSymmetric (h : InvAccept G Λ ν Φ) : ∃ Γ : E →ₗ[ℝ] E, Γ.IsSymmetric ∧ ⇑Γ = response ν Φ := by
  have sym (w y) : ⟪y, response ν Φ w⟫_ℝ = ⟪w, response ν Φ y⟫_ℝ := by
    simp only [h.inner_response, mul_comm ⟪w, _⟫_ℝ]
  refine ⟨⟨⟨response ν Φ, fun w w' => ext_inner_left ℝ fun y => ?_⟩, fun c w => ext_inner_left ℝ fun y => ?_⟩,
    fun w y => (real_inner_comm _ _).trans (sym w y), rfl⟩
  · simp only [inner_add_right, sym _ y, inner_add_left]
  · simp only [real_inner_smul_right, sym _ y, real_inner_smul_left, RingHom.id_apply]

omit h in
/-- PAPER. P02 Overview, «Informal description of the method»: `Γ = G / E Φ(g)`, where `G = 2π E[Φ(g) (g gᵀ - E g gᵀ)]`
and `g gᵀ = ∑ᵢ gᵢ gᵢᵀ`; both are applied to `w`. -/
theorem response_eq (h : InvAccept G Λ ν Φ) (pos : 0 < ∫ g, Φ g ∂Measure.pi fun _ => ν) (w : E) :
    response ν Φ w = (∫ g, Φ g ∂Measure.pi fun _ => ν)⁻¹ • (2 * π) • ∫ g, Φ g • (∑ i, ⟪g i, w⟫_ℝ • g i -
      ∫ g : Fin m → E, ∑ i, ⟪g i, w⟫_ℝ • g i ∂Measure.pi fun _ => ν) ∂Measure.pi fun _ => ν := by
  have weighted : Integrable (fun g => Φ g • ∑ i, ⟪g i, w⟫_ℝ • g i) (Measure.pi fun _ => ν) := by
    simpa only [Finset.smul_sum] using integrable_finsetSum _ fun i _ => h.integrable_smul w i
  simp only [smul_sub]
  rw [integral_sub weighted ((Integrable.of_integral_ne_zero pos.ne').smul_const _), integral_smul_const, response,
    smul_comm _ (2 * π), smul_sub _ (∫ g, Φ g • _ ∂_), inv_smul_smul₀ pos.ne']

/-! ## The family is conditionally Gaussian -/

/-- The family `g` is Gaussian along the lattice `Λ` in the `i`-th factor of `𝔈^m`. -/
private theorem condGauss_pi (i : Fin m) :
    CondGauss (linearImage (factor i) Λ) ((Measure.pi fun _ => ν).map (WithLp.toLp 2)) := by
  obtain ⟨hν, μ, _, rfl⟩ := h.gauss
  have := h.closed.locallyCompactSpace
  have : SigmaFinite (μ.map ((↑) : G → E)) := (MeasurableEmbedding.subtype_coe h.closed.measurableSet).sigmaFinite_map
  have toLp : Measurable (WithLp.toLp 2 : (Fin m → E) → Tens E (Fin m)) := (PiLp.continuous_toLp 2 _).measurable
  have shift {y : E} (hy : y ∈ G) : MeasurePreserving (· + y) (μ.map ((↑) : G → E)) (μ.map (↑)) := by
    refine ⟨measurable_add_const _, ?_⟩
    conv_rhs => rw [← map_add_right_eq_self μ ⟨_, hy⟩]
    rw [Measure.map_map (measurable_add_const _) measurable_subtype_coe,
      Measure.map_map measurable_subtype_coe (measurable_add_const _)]
    rfl
  refine ⟨(Measure.pi fun _ => μ.map (↑)).map (WithLp.toLp 2), ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have mem (j) : (Pi.single i y : Fin m → E) j ∈ G := by by_cases e : j = i <;> simp [e, h.le hy]
    conv_rhs => rw [← (measurePreserving_pi _ _ fun j => shift (mem j)).map_eq]
    rw [Measure.map_map (measurable_add_const _) toLp, Measure.map_map toLp (by fun_prop)]
    rfl
  · rw [pi_withDensity _ (by fun_prop), ← map_withDensity_comp _ toLp (by fun_prop)]
    congr 2
    funext g
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (gaussianWeight_pos ..).le]
    simp only [gaussianWeight, ← exp_sum, PiLp.norm_sq_eq_of_L2, Finset.sum_div, Finset.mul_sum]

/-- It stays so on the event, because `Φ` is invariant under `Λ^m`. -/
private theorem condGauss (i : Fin m) : CondGauss (linearImage (factor i) Λ) (eventLaw ν Φ) := by
  have := h.gauss.1
  have toLp := (PiLp.continuous_toLp 2 fun _ : Fin m => E).measurable
  have ofLp := (PiLp.continuous_ofLp 2 fun _ : Fin m => E).measurable
  have meas : Measurable fun g : Tens E (Fin m) => ENNReal.ofReal (Φ g.ofLp) := (h.meas.comp ofLp).ennreal_ofReal
  have carrier : MeasurableSet {g : Tens E (Fin m) | ∀ j, g j ∈ G} := by
    simpa [Set.preimage, Set.pi] using ofLp (.univ_pi fun _ => h.closed.measurableSet)
  have ae : ∀ᵐ g ∂Measure.pi fun _ : Fin m => ν, ∀ j, g j ∈ G := ae_all_iff.2 fun j =>
    (measurePreserving_eval (fun _ : Fin m => ν) j).quasiMeasurePreserving.ae (h.gauss.ae_mem h.closed)
  have mem {y} (hy : y ∈ Λ) (j) : factor i y j ∈ Λ := by by_cases e : j = i <;> simp [factor, e, hy]
  rw [eventLaw, map_withDensity_comp _ toLp meas]
  refine (h.condGauss_pi i).withDensity_on carrier ((ae_map_iff toLp.aemeasurable carrier).2 ae) ?_ meas ?_ <;>
    rintro _ ⟨y, hy, rfl⟩ g
  · exact forall_congr' fun j => G.add_mem_cancel_right (h.le (mem hy j))
  · exact fun hg => congrArg _ (h.inv _ _ hg (mem hy))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem isFiniteMeasure_eventLaw : IsFiniteMeasure (eventLaw ν Φ) := by
  have := h.gauss.1
  have total : ∫⁻ g, .ofReal (Φ g) ∂(Measure.pi fun _ => ν) ≤ 1 :=
    lintegral_le_const (.of_forall fun g => ENNReal.ofReal_le_one.2 (h.mem g).2)
  have := isFiniteMeasure_withDensity (ne_top_of_le_ne_top ENNReal.one_ne_top total)
  unfold eventLaw
  infer_instance

private theorem integral_eventLaw {f : Tens E (Fin m) → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂eventLaw ν Φ = ∫ g, Φ g * f (WithLp.toLp 2 g) ∂Measure.pi fun _ => ν := by
  rw [eventLaw, integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_ofReal h.meas fun g => (h.mem g).1]
  rfl

private theorem integrable_eventLaw : Integrable (fun x => ‖x‖ ^ 2) (eventLaw ν Φ) := by
  have each (j) := h.integrable (f := fun x => ‖x‖ ^ 2) (by fun_prop) (C := 1) (by simp) j
  rw [eventLaw, integrable_map_measure (by fun_prop) (PiLp.continuous_toLp 2 _).measurable.aemeasurable,
    integrable_withDensity_ofReal_iff h.meas fun g => (h.mem g).1]
  simpa [PiLp.norm_sq_eq_of_L2, Finset.mul_sum] using integrable_finsetSum .univ fun j _ => each j

/-! ## Lemma 20.5 -/

/-- `𝔼 |⟨gᵢ, z⟩| ≤ 0.4` on the event, by the inequality of Cauchy and Schwarz. -/
private theorem integral_abs_inner_le {z : E} (hz : ‖z‖ ≤ 1) (i : Fin m) :
    ∫ g, Φ g * |⟪z, g i⟫_ℝ| ∂(Measure.pi fun _ => ν) ≤ 0.4 := by
  have := h.gauss.1
  have sq : MemLp (fun x => ⟪x, z⟫_ℝ) 2 ν := (memLp_two_iff_integrable_sq (by fun_prop)).2
    ((h.gauss.subgauss h.closed).integrable_inner_pow aemeasurable_id' z).1
  have eval := measurePreserving_eval (fun _ : Fin m => ν) i
  have abs := (sq.integrable one_le_two).abs
  calc _ ≤ ∫ g : Fin m → E, |⟪g i, z⟫_ℝ| ∂(Measure.pi fun _ => ν) := by
        refine integral_mono_of_nonneg (.of_forall fun g => mul_nonneg (h.mem g).1 (abs_nonneg _))
          (eval.integrable_comp_of_integrable abs) (.of_forall fun g => ?_)
        exact (mul_le_of_le_one_left (abs_nonneg _) (h.mem g).2).trans_eq (congrArg _ (real_inner_comm ..))
    _ = ∫ x, |⟪x, z⟫_ℝ| ∂ν := eval.hasLaw.integral_comp abs.aestronglyMeasurable
    _ ≤ √(∫ x, ⟪x, z⟫_ℝ ^ 2 ∂ν) := integral_abs_le_sqrt sq
    _ ≤ √(1 / (2 * π)) :=
      sqrt_le_sqrt ((h.gauss.moments h.closed z).2.1.trans (by gcongr; exact pow_le_one₀ (norm_nonneg z) hz))
    _ ≤ 0.4 := by interval

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem integrable_self : Integrable Φ (Measure.pi fun _ => ν) :=
  have := h.gauss.1
  (integrable_const 1).mono' h.meas.aestronglyMeasurable
    (.of_forall fun g => (norm_of_nonneg (h.mem g).1).trans_le (h.mem g).2)

private theorem integral_one_add_abs_inner_le {z : E} (hz : ‖z‖ ≤ 1) (i : Fin m) :
    ∫ g, Φ g * (1 + |⟪z, g i⟫_ℝ|) ∂(Measure.pi fun _ => ν) ≤ ∫ g, Φ g ∂(Measure.pi fun _ => ν) + 0.4 := by
  have int : Integrable (fun g => Φ g * |⟪z, g i⟫_ℝ|) (Measure.pi fun _ => ν) := by
    refine h.integrable (f := fun x => |⟪z, x⟫_ℝ|) (by fun_prop) (C := 1) (fun x => ?_) i
    grw [norm_abs_eq_norm, norm_inner_le_norm, hz]
    nlinarith [sq_nonneg (‖x‖ - 1)]
  simp only [mul_add, mul_one]
  grw [integral_add h.integrable_self int, h.integral_abs_inner_le hz i]

section
variable (le : Λ' ≤ Λ) (he : gaussianMass √2 ((dual Λ' : Set E) \ {0}) ≤ 1 / 2) {w y : E} (hw : w ∈ linearSpan Λ')
  (h₁ : ‖w‖ = 1) (h₂ : ‖y‖ = 1)
include le he hw h₁ h₂

local notation "ε" => gaussianMass √2 ((dual Λ' : Set E) \ {0})
local notation "P" => Measure.pi fun _ : Fin m => ν

/-- Lemma 5.5 for the family on the event, in the `i`-th factor. -/
private theorem stein (i : Fin m) : |∫ g, Φ g * (⟪w, g i⟫_ℝ * ⟪y, g i⟫_ℝ) ∂P - ⟪w, y⟫_ℝ / (2 * π) * ∫ g, Φ g ∂P| ≤
    ε * ∫ g, Φ g * (1 + |⟪(linearSpan Λ')ᗮ.starProjection y, g i⟫_ℝ|) ∂P := by
  have := h.isFiniteMeasure_eventLaw
  have lat : IsDiscreteLattice (linearImage (factor i) Λ') :=
    (h.isLat.mono le).isLat_linearImage (ker_factor (E := E) i ▸ disjoint_bot_right)
  have mass := flatness_linearImage_le (h.isLat.mono le) (s := (√2)⁻¹) (by positivity) one_pos
    (by simp [norm_factor]) lat
  simp only [flatness_eq, one_mul, inv_inv] at mass
  have cond := (h.condGauss i).mono (N' := linearImage (factor i) Λ') fun _ ⟨x, hx, e⟩ => ⟨x, le hx, e⟩
  have key := cond.stein lat h.integrable_eventLaw mass he (linearSpan_linearImage (factor i) Λ' ▸ mem_map_of_mem hw)
    ((norm_factor i w).trans h₁) ((norm_factor i y).trans h₂) 0
  simp only [add_zero, ← inner_starProjection_left_eq_right, starProjection_factor, inner_factor] at key
  rw [h.integral_eventLaw (by fun_prop), h.integral_eventLaw (by fun_prop)] at key
  simp only [mul_sub, factor_self] at key
  rwa [integral_sub (h.integrable_mul w y i) (h.integrable_self.mul_const _), integral_mul_const,
    mul_comm (∫ _, _ ∂_)] at key

/-- The displayed inequality in the proof of Lemma 20.5, whose right side is at most `ε̄ (m 𝔼 Φ + 0.4 m)`. -/
private theorem abs_sum_sub_le :
    |∑ i, ∫ g, Φ g * (⟪w, g i⟫_ℝ * ⟪y, g i⟫_ℝ) ∂P - m / (2 * π) * ⟪w, y⟫_ℝ * ∫ g, Φ g ∂P| ≤
      ε * (m * ∫ g, Φ g ∂P + 0.4 * m) := by
  have short : ‖(linearSpan Λ')ᗮ.starProjection y‖ ≤ 1 := h₂ ▸ norm_starProjection_apply_le _ y
  calc _ = |∑ i, (∫ g, Φ g * (⟪w, g i⟫_ℝ * ⟪y, g i⟫_ℝ) ∂P - ⟪w, y⟫_ℝ / (2 * π) * ∫ g, Φ g ∂P)| := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        congr 2
        ring
    _ ≤ ∑ i, ε * ∫ g, Φ g * (1 + |⟪(linearSpan Λ')ᗮ.starProjection y, g i⟫_ℝ|) ∂P :=
        (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => h.stein le he hw h₁ h₂ i)
    _ ≤ ∑ _ : Fin m, ε * (∫ g, Φ g ∂P + 0.4) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (h.integral_one_add_abs_inner_le short i) (gaussianMass_nonneg ..)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring

/-- The terms with `m / 2π` cancel. -/
private theorem abs_inner_response_le (hF : 1 / 2 ≤ ∫ g, Φ g ∂P) : |⟪y, response ν Φ w⟫_ℝ| ≤ 2 * π * (3.2 * m * ε) := by
  have := h.gauss.1
  have onEvent := h.abs_sum_sub_le le he hw h₁ h₂
  have overall := h.one.abs_sum_sub_le (m := m) le he hw h₁ h₂
  simp only [one_mul, integral_const, probReal_univ, one_smul, mul_one] at overall
  have nonneg : 0 ≤ ε := gaussianMass_nonneg ..
  rw [h.inner_response, abs_mul, abs_of_pos two_pi_pos]
  generalize ∫ g, Φ g ∂P = F, m / (2 * π) * ⟪w, y⟫_ℝ = c, ε = e, ∑ i, ∫ g, Φ g * (⟪w, g i⟫_ℝ * ⟪y, g i⟫_ℝ) ∂P = A,
    ∑ i, ∫ g : Fin m → E, ⟪w, g i⟫_ℝ * ⟪y, g i⟫_ℝ ∂P = B at *
  have me : 0 ≤ m * e := by positivity
  have onEvent' : |A - c * F| ≤ 1.8 * m * e * F := onEvent.trans (by nlinarith)
  have overall' : |B - c| ≤ 1.4 * m * e := overall.trans_eq (by ring)
  have divided : |F⁻¹ * A - c| ≤ 1.8 * m * e := by
    have pos : 0 < F := by linarith
    rwa [← mul_div_cancel_right₀ c pos.ne', inv_mul_eq_div, ← sub_div, abs_div, abs_of_pos pos, div_le_iff₀ pos]
  gcongr
  calc |F⁻¹ * A - B| ≤ |F⁻¹ * A - c| + |c - B| := abs_sub_le ..
    _ ≤ 1.8 * m * e + 1.4 * m * e := add_le_add divided (abs_sub_comm B c ▸ overall')
    _ = 3.2 * m * e := by ring

end

omit h in
/-- PAPER. P02 Lemma 20.5; `ε̄ = ρ_√2(Λ'^* ∖ 0)`. -/
theorem norm_response_le (h : InvAccept G Λ ν Φ) (hF : 1 / 2 ≤ ∫ g, Φ g ∂Measure.pi fun _ => ν) (le : Λ' ≤ Λ)
    (he : gaussianMass √2 ((dual Λ' : Set E) \ {0}) ≤ 1 / 2) {w : E} (hw : w ∈ linearSpan Λ') :
    ‖response ν Φ w‖ ≤ 21 * m * gaussianMass √2 ((dual Λ' : Set E) \ {0}) * ‖w‖ := by
  have nonneg : 0 ≤ gaussianMass √2 ((dual Λ' : Set E) \ {0}) := gaussianMass_nonneg ..
  obtain ⟨Γ, -, hΓ⟩ := h.exists_isSymmetric
  rw [← hΓ]
  refine norm_map_le_of_inner Γ (by positivity) (fun x mem hx y hy => ?_) hw
  rw [hΓ, real_inner_comm]
  refine (le_abs_self _).trans ((h.abs_inner_response_le le he mem hx hy hF).trans ?_)
  nlinarith [pi_lt_d2, mul_nonneg m.cast_nonneg nonneg]

end InvAccept

/-- A witness: the situation of Definition 20.4 holds for every lattice as the group and the constant function `1`. -/
theorem invAccept_one {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Λ : Submodule ℤ E} (h : IsDiscreteLattice Λ) (m : ℕ) :
    ∃ ν, InvAccept Λ.toAddSubgroup Λ ν fun _ : Fin m → E => 1 :=
  ⟨_, AddSubgroup.isClosed_of_discreteTopology, h, le_rfl, isGaussPoint_cosetLaw h, measurable_const,
    fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ _ _ => rfl⟩

end QL.P02

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.LinAlg.Positive.Relative
import QL.P04.Prelim.Wishart
public import QL.P04.Prelim.Basic
public import QL.Prob.Uniform.Measure
import QL.Gauss.Form.Poisson
import QL.Gauss.Family.Tilted
import Mathlib.Probability.ProductMeasure
import QL.Gauss.Continuous.Perturb
import QL.LinAlg.Matrix.Inverse

/-! # Paper 4, tools for Section 3 -/

public section

namespace QL.P04

open MeasureTheory Matrix Real
open scoped ENNReal NNReal

/-! ## The Haar measure of `𝒦` and the discrete Gaussian distribution on `𝒦` -/

/-! ### The Haar measure -/

variable {ι κ : Type} [Fintype ι] [Fintype κ]

open Classical in
/-- The Haar measure of `ℝ` or of `ℤ`. -/
@[expose] noncomputable def lineHaar (p : Prop) : Measure ℝ := if p then volume else (Measure.count : Measure ℤ).map (↑)

instance (p : Prop) : SigmaFinite (lineHaar p) := by
  unfold lineHaar
  split_ifs
  · infer_instance
  · exact Int.isClosedEmbedding_coe_real.measurableEmbedding.sigmaFinite_map

theorem haar_eq (s : Set ι) : haar s = Measure.pi fun a => lineHaar (a ∈ s) := rfl

instance (s : Set ι) : SigmaFinite (haar s) := by rw [haar_eq]; infer_instance

theorem haar_univ : haar (Set.univ : Set ι) = volume := by simp [haar, volume_pi]

theorem count_eq_pi : (Measure.count : Measure (ι → ℤ)) = Measure.pi fun _ => Measure.count :=
  Measure.ext_of_singleton fun z => by simp [Measure.pi_singleton]

theorem haar_empty : haar (∅ : Set ι) = (Measure.count : Measure (ι → ℤ)).map fun z a => (z a : ℝ) := by
  have : SigmaFinite ((Measure.count : Measure ℤ).map ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.measurableEmbedding.sigmaFinite_map
  rw [count_eq_pi, Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable]
  simp [haar]

theorem lintegral_haar_empty {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂haar ∅ = ∑' z : ι → ℤ, f fun a => z a := by
  rw [haar_empty, lintegral_map hf .of_discrete, lintegral_count]

theorem haar_reindex (s : Set ι) (σ : κ ≃ ι) : (haar s).map (· ∘ σ) = haar (σ ⁻¹' s) :=
  (measurePreserving_arrowCongr' (fun a => lineHaar (a ∈ s)) (fun a => lineHaar (a ∈ σ ⁻¹' s)) σ.symm (.refl ℝ)
    fun a => by simpa using ⟨measurable_id, Measure.map_id⟩).map_eq

omit [Fintype ι] [Fintype κ] in
@[fun_prop] theorem measurable_elim {α : Type} [MeasurableSpace α] {x : α → ι → ℝ} {y : α → κ → ℝ} (hx : Measurable x)
    (hy : Measurable y) : Measurable fun a => Sum.elim (x a) (y a) :=
  .of_eval (Sum.forall.2 ⟨fun _ => hx.eval, fun _ => hy.eval⟩)

theorem measurePreserving_elim (s : Set (ι ⊕ κ)) : MeasurePreserving (fun p => Sum.elim p.1 p.2)
    ((haar (Sum.inl ⁻¹' s)).prod (haar (Sum.inr ⁻¹' s))) (haar s) := by
  have h := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : ι ⊕ κ => ℝ) fun a => lineHaar (a ∈ s)
  have e : ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ κ => ℝ).symm = fun p => Sum.elim p.1 p.2 :=
    funext fun p => funext fun a => by cases a <;> rfl
  exact e ▸ h

theorem lintegral_haar_sum (s : Set (ι ⊕ κ)) {f : (ι ⊕ κ → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂haar s = ∫⁻ x, ∫⁻ y, f (Sum.elim x y) ∂haar (Sum.inr ⁻¹' s) ∂haar (Sum.inl ⁻¹' s) := by
  have h := measurePreserving_elim s
  rw [← h.lintegral_comp hf, lintegral_prod _ (hf.fun_comp h.measurable).aemeasurable]

instance (s : Set ι) : NeZero (haar s) := ⟨by
  rw [← Measure.measure_univ_ne_zero, haar_eq, Measure.pi_univ, Finset.prod_ne_zero_iff]
  intro a _
  unfold lineHaar
  split_ifs
  · simp
  · rw [Measure.map_apply .of_discrete .univ]
    simp⟩

/-- The Haar measure is concentrated on `𝒦`. -/
theorem ae_haar_int (s : Set ι) : ∀ᵐ y ∂haar s, ∀ a ∉ s, (round (y a) : ℝ) = y a := by
  refine ae_all_iff.2 fun a => ?_
  by_cases ha : a ∈ s
  · simp [ha]
  have : ∀ᵐ x ∂lineHaar (a ∈ s), (round x : ℝ) = x := by
    rw [lineHaar, ite_eq_right ha, Int.isClosedEmbedding_coe_real.measurableEmbedding.ae_map_iff]
    simp
  filter_upwards [(Measure.quasiMeasurePreserving_eval (fun a => lineHaar (a ∈ s)) a).ae this] with y hy _ using hy

variable [DecidableEq ι] [DecidableEq κ]

/-! ### The discrete Gaussian distribution -/

theorem measurable_exponent : Measurable fun p : Matrix ι ι ℝ × (ι → ℝ) => -π * quad p.1⁻¹ p.2 := by
  simp only [quad_apply]
  fun_prop

theorem measurable_exponent_right (S : Matrix ι ι ℝ) : Measurable fun y => -π * quad S⁻¹ y := by
  simp only [quad_apply]
  fun_prop

theorem measurable_rho (S : Matrix ι ι ℝ) : Measurable fun y => ENNReal.ofReal (rhoM S y) :=
  (measurable_exponent_right S).exp.ennreal_ofReal

theorem rhoM_pos (S : Matrix ι ι ℝ) (y : ι → ℝ) : 0 < rhoM S y := exp_pos _

theorem quad_inv_conj {T : Matrix ι ι ℝ} (hT : IsUnit T.det) (S : Matrix ι ι ℝ) (y : ι → ℝ) :
    quad (T * S * Tᵀ)⁻¹ (T *ᵥ y) = quad S⁻¹ y := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← transpose_nonsing_inv, quad_conj,
    inv_mulVec_cancel _ hT]

/-- The exponent of the Gaussian function splits; so the function factors (`rhoM_elim`). -/
theorem quad_inv_elim {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hΩ : Ω.PosDef) (x : ι → ℝ) (y : κ → ℝ) :
    quad Ω⁻¹ (Sum.elim x y) = quad Ω.toBlocks₁₁⁻¹ x + quad (schurComplement Ω)⁻¹ (y - (regr Ω)ᵀ *ᵥ x) := by
  obtain ⟨h₁, -, h₂⟩ := posDef_blocks hΩ
  have e : Sum.elim x y = shear (regr Ω) *ᵥ Sum.elim x (y - (regr Ω)ᵀ *ᵥ x) := by simp [shear, fromBlocks_mulVec]
  conv_lhs => rw [(ldl hΩ).1, e, quad_inv_conj (by simp [shear])]
  rw [inv_eq_right_inv (B := fromBlocks Ω.toBlocks₁₁⁻¹ 0 0 (schurComplement Ω)⁻¹) (by
    simp [fromBlocks_multiply, mul_nonsing_inv _ h₁.isUnit_det, mul_nonsing_inv _ h₂.isUnit_det]),
    quad_fromBlocks]
  rfl

theorem rhoM_elim {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hΩ : Ω.PosDef) (x : ι → ℝ) (y : κ → ℝ) :
    rhoM Ω (Sum.elim x y) = rhoM Ω.toBlocks₁₁ x * rhoM (schurComplement Ω) (y - (regr Ω)ᵀ *ᵥ x) := by
  rw [rhoM, quad_inv_elim hΩ, mul_add, exp_add, rhoM, rhoM]

theorem integrable_rhoM (s : Set ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) : Integrable (rhoM S) (haar s) := by
  obtain ⟨δ, hδ, h⟩ := hS.inv.exists_mul_sum_sq_le
  have i (p : Prop) : Integrable (fun x : ℝ => exp (-(π * δ) * x ^ 2)) (lineHaar p) := by
    unfold lineHaar
    split_ifs
    · exact integrable_exp_neg_mul_sq (by positivity)
    · rw [Int.isClosedEmbedding_coe_real.measurableEmbedding.integrable_map_iff, integrable_count_iff]
      have := (Equiv.funUnique Unit ℤ).symm.summable_iff.2 (summable_exp_quad (PosDef.one.smul hδ) (0 : Unit → ℝ))
      refine this.congr fun z => ?_
      simp only [Function.comp, map_smul]
      simp [quad_apply, sq, mul_assoc]
  refine (Integrable.fintype_prod fun a => i (a ∈ s)).mono' (measurable_exponent_right S).exp.aestronglyMeasurable
    (.of_forall fun y => ?_)
  rw [norm_of_nonneg (rhoM_pos ..).le, ← exp_sum, ← Finset.mul_sum]
  exact exp_le_exp.2 (by nlinarith [h y, pi_pos])

/-- PAPER. P04 Section 2.1: `D_(𝒦,√Σ)` has the density `ρ_√Σ / ρ_√Σ(𝒦)`. -/
theorem dgauss_eq (s : Set ι) (S : Matrix ι ι ℝ) :
    dgauss s S = (∫⁻ y, .ofReal (rhoM S y) ∂haar s)⁻¹ • (haar s).withDensity fun y => .ofReal (rhoM S y) :=
  tilted_eq_smul _ (measurable_exponent_right S)

/-- PAPER. P04 Section 2.1: `D_(𝒦,√Σ)` is a probability distribution. -/
theorem isProb_dgauss (s : Set ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) : IsProbabilityMeasure (dgauss s S) :=
  isProbabilityMeasure_tilted (integrable_rhoM s hS)

theorem measurable_dgauss (s : Set ι) : Measurable (dgauss s) := measurable_tilted _ measurable_exponent

theorem ae_dgauss_int (s : Set ι) (S : Matrix ι ι ℝ) : ∀ᵐ y ∂dgauss s S, ∀ a ∉ s, (round (y a) : ℝ) = y a :=
  (tilted_absolutelyContinuous ..).ae_le (ae_haar_int s)

theorem dgauss_map {s : Set ι} {s' : Set κ} {S : Matrix ι ι ℝ} {S' : Matrix κ κ ℝ} {φ : (ι → ℝ) → κ → ℝ}
    (hφ : Measurable φ) (h : (haar s).map φ = haar s') (hρ : ∀ y, quad S'⁻¹ (φ y) = quad S⁻¹ y) :
    (dgauss s S).map φ = dgauss s' S' := by
  simp only [dgauss, ← h, ← map_tilted_comp _ hφ (measurable_exponent_right S'), hρ]

theorem dgauss_reindex (s : Set ι) (S : Matrix ι ι ℝ) (σ : κ ≃ ι) :
    (dgauss s S).map (· ∘ σ) = dgauss (σ ⁻¹' s) (S.submatrix σ σ) := by
  refine dgauss_map (by fun_prop) (haar_reindex s σ) fun y => ?_
  simp [quad_apply, inv_submatrix_equiv, submatrix_mulVec_equiv, Function.comp_assoc, comp_equiv_dotProduct_comp_equiv]

theorem lintegral_rhoM {D : Matrix ι ι ℝ} (hD : D.PosDef) (c : ι → ℝ) :
    ∫⁻ y, .ofReal (rhoM D (y - c)) = ENNReal.ofReal √D.det := by
  have root_pos : 0 < √D.det := sqrt_pos.2 hD.det_pos
  have total : ∫⁻ y, ENNReal.ofReal ((√D.det)⁻¹ * rhoM D y) = 1 := by
    rw [← measure_univ (μ := normalVec D), normal_density hD, withDensity_apply _ .univ, Measure.restrict_univ]
  rw [lintegral_sub_right_eq_self fun y => .ofReal (rhoM D y), ← mul_one (ENNReal.ofReal √_), ← total,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [← ENNReal.ofReal_mul root_pos.le, mul_inv_cancel_left₀ root_pos.ne']

theorem dgauss_univ {S : Matrix ι ι ℝ} (hS : S.PosDef) : dgauss Set.univ S = normalVec S := by
  rw [dgauss, haar_univ]
  exact (eq_tilted (measurable_exponent_right S) ((normal_density hS).trans
    (congrArg _ (funext fun _ => ENNReal.ofReal_mul (by positivity))))).symm

/-! ## Product measures (tools for Section 3.2) -/

variable {α : Type} [MeasurableSpace α]

/-- Independent samples, arranged in lists. -/
theorem map_pi_curry {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (R : Measure α) [IsProbabilityMeasure R] :
    MeasurePreserving (fun (ϱ : A × B × C → α) (t : A × B) (j : C) => ϱ (t.1, t.2, j)) (Measure.pi fun _ => R)
      (Measure.pi fun _ => Measure.pi fun _ => R) := by
  have h := Measure.infinitePi_map_curry fun (_ : A × B) (_ : C) => R
  simp only [Measure.infinitePi_eq_pi] at h
  exact (MeasurePreserving.mk (MeasurableEquiv.measurable _) h).comp
    (measurePreserving_piCongrLeft (fun _ => R) (Equiv.prodAssoc A B C)).symm

private theorem smul_pi_fin_le {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ≥0}
    (h : c • μ ≤ ν) : ∀ m : ℕ, c ^ m • (Measure.pi fun _ : Fin m => μ) ≤ Measure.pi fun _ => ν
  | 0 => by rw [pow_zero, one_smul, Subsingleton.elim (fun _ : Fin 0 => μ) fun _ => ν]
  | m + 1 => by
    rw [← (measurePreserving_piFinSuccAbove (fun _ => μ) 0).symm.map_eq,
      ← (measurePreserving_piFinSuccAbove (fun _ => ν) 0).symm.map_eq,
      ← Measure.map_smul _ (MeasurableEquiv.measurable _).aemeasurable, pow_succ', mul_smul,
      ← Measure.prod_smul_right, ← Measure.prod_smul_left]
    exact Measure.map_mono (Measure.prod_mono h (smul_pi_fin_le h m)) (MeasurableEquiv.measurable _)

/-- The density of `D_w^(⊗m)` is at least `(w'/w)^m` times that of `D_w'^(⊗m)`; `U` is an independent further
variable. -/
theorem smul_pi_gaussW_le (U : Measure α) [IsProbabilityMeasure U] {w w' : ℝ} (h₀ : 0 < w') (h : w' ≤ w) (m : ℕ) :
    (w' / w).toNNReal ^ m • (Measure.pi fun _ : Fin m => U.prod (Common.realGaussian w')) ≤ Measure.pi fun _ =>
        U.prod (Common.realGaussian w) := by
  refine smul_pi_fin_le ?_ m
  rw [← Measure.prod_smul_right]
  exact Measure.prod_mono le_rfl (smul_realGaussian_le h₀ h)

theorem tv_le_of_smul_le {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ≥0} (h : c • μ ≤ ν) :
    μ.totalVariation ν ≤ 1 - c :=
  μ.tv_le_of_mul_real_le ν fun B _ => by simpa [Measure.real] using ENNReal.toReal_mono (measure_ne_top ν B) (h B)

end QL.P04

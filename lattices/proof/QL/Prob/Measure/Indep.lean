/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.HasLaw

/-! # Laws and independence of random variables on a measure space -/

public section

namespace QL

open MeasureTheory ProbabilityTheory

variable {Ω α β γ δ ι : Type} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure δ}

/-- Conditioning on an event of positive probability that depends on `X` only does not change the law of a variable `Y`
independent of `X`. -/
theorem hasLaw_cond {X : Ω → α} {Y : Ω → δ} (hi : IndepFun X Y P) (hX : AEMeasurable X P) (hY : HasLaw Y ν P)
    {S : Set α} (hS : MeasurableSet S) (h0 : P (X ⁻¹' S) ≠ 0) : HasLaw Y ν P[|X ⁻¹' S] := by
  have hm := hY.aemeasurable.mono_ac (cond_absolutelyContinuous (s := X ⁻¹' S))
  refine ⟨hm, Measure.ext fun T hT => ?_⟩
  rw [← hY.map_eq, Measure.map_apply_of_aemeasurable hm hT, Measure.map_apply_of_aemeasurable hY.aemeasurable hT,
    ProbabilityTheory.cond,
    Measure.smul_apply, Measure.restrict_apply₀' (hX.nullMeasurableSet_preimage hS), Set.inter_comm,
    hi.measure_inter_preimage_eq_mul _ _ hS hT, smul_eq_mul, ENNReal.inv_mul_cancel_left h0 (measure_ne_top _ _)]

variable [IsProbabilityMeasure ν]

theorem hasLaw_prod_id {X : Ω → α} (hX : AEMeasurable X P) :
    HasLaw (fun z : Ω × δ => (X z.1, z.2)) ((P.map X).prod ν) (P.prod ν) :=
  (indepFun_iff_hasLaw_prodMk_prod (HasLaw.fun_comp ⟨hX, rfl⟩ measurePreserving_fst.hasLaw)
    measurePreserving_snd.hasLaw).1 (indepFun_prod₀ hX aemeasurable_id)

omit [IsProbabilityMeasure P] in
/-- Conditioning on `X`: if `Y` is independent of `X` and `f a Y` has the law `κ` for almost every value `a` of `X`,
then `f X Y` has the law `κ` and is independent of `X`. -/
theorem hasLaw_prodMk_of_ae [Countable α] [Countable β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {ρ : Measure α} {μ : Measure β} {κ : Measure γ} [SFinite μ] [SFinite κ]
    (h : HasLaw (fun x => (X x, Y x)) (ρ.prod μ) P) {f : α → β → γ} (hf : ∀ᵐ a ∂ρ, HasLaw (f a) κ μ) :
    HasLaw (fun x => (X x, f (X x) (Y x))) (ρ.prod κ) P := by
  refine HasLaw.fun_comp (Y := fun z : α × β => (z.1, f z.1 z.2)) ⟨Measurable.aemeasurable .of_discrete, ?_⟩ h
  ext S hS
  rw [Measure.map_apply .of_discrete hS, Measure.prod_apply .of_discrete, Measure.prod_apply hS]
  refine lintegral_congr_ae (hf.mono fun a ha => ?_)
  exact ha.measure_eq (p := fun y => (a, y) ∈ S) (measurable_prodMk_left hS)

/-- Independent variables `X i`, each paired with its own coordinate of a product space, are independent. -/
theorem iIndepFun_prod_pi [Fintype ι] {X : ι → Ω → α} (hX : ∀ i, AEMeasurable (X i) P) (hi : iIndepFun X P) :
    iIndepFun (fun i (z : Ω × (ι → δ)) => (X i z.1, z.2 i)) (P.prod (Measure.pi fun _ => ν)) := by
  have pair_law (i : ι) : HasLaw (fun z : Ω × (ι → δ) => (X i z.1, z.2 i)) ((P.map (X i)).prod ν)
      (P.prod (Measure.pi fun _ => ν)) :=
    (hasLaw_prod_id (hX i)).fun_comp
      ((MeasurePreserving.id P).prod (measurePreserving_eval (fun _ : ι => ν) i)).hasLaw
  rw [iIndepFun_iff_hasLaw_pi_pi pair_law]
  have joint_law := hasLaw_prod_id (ν := Measure.pi fun _ : ι => ν) (AEMeasurable.of_eval hX)
  rw [(iIndepFun_iff_map_fun_eq_pi_map hX).1 hi] at joint_law
  exact ((measurePreserving_arrowProdEquivProdArrow α δ ι _ _).symm _).hasLaw.fun_comp joint_law

/-- Independence of functions of a variable depends on its law only. -/
theorem iIndepFun_of_hasLaw [Fintype ι] {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω → α} {Z' : Ω' → α} {ρ : Measure α} (h : HasLaw Z ρ P) (h' : HasLaw Z' ρ P')
    {g : ι → α → β} (hg : ∀ i, Measurable (g i)) (hi : iIndepFun (fun i x => g i (Z x)) P) :
    iIndepFun (fun i x => g i (Z' x)) P' := by
  have law (i) : HasLaw (g i) (ρ.map (g i)) ρ := ⟨(hg i).aemeasurable, rfl⟩
  have lv : HasLaw (fun w i => g i w) _ ρ := ⟨(Measurable.of_eval hg).aemeasurable, rfl⟩
  have := ((iIndepFun_iff_hasLaw_pi_pi fun i => (law i).fun_comp h).1 hi).map_eq
  exact (iIndepFun_iff_hasLaw_pi_pi fun i => (law i).fun_comp h').2 (this ▸ (lv.fun_comp h).map_eq ▸ lv.fun_comp h')

end QL

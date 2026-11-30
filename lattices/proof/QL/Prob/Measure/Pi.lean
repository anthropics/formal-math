/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import QL.Prob.Measure.Kernel
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Prod
public import QL.Analysis.Measure.Pi

/-! # Finite products of measures -/

public section

open scoped ENNReal

namespace MeasureTheory

open ProbabilityTheory

variable {α β ι κ : Type} [MeasurableSpace α] [MeasurableSpace β] [Fintype ι] [Fintype κ] {N : ℕ}

instance {ι α : Type*} [MeasurableSpace α] [DecidableEq ι] {μ : ι → Measure α} [∀ i, IsProbabilityMeasure (μ i)] {j : ι}
    {ν : Measure α} [IsProbabilityMeasure ν] (i : ι) : IsProbabilityMeasure (Function.update μ j ν i) := by
  rw [Function.update_apply]
  split <;> infer_instance

/-! ## Regrouping independent variables -/

theorem measurePreserving_zip (μ : ι → Measure α) (ν : ι → Measure β) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] : MeasurePreserving (fun (x : (ι → α) × (ι → β)) i => (x.1 i, x.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun i => (μ i).prod (ν i)) :=
  (measurePreserving_arrowProdEquivProdArrow α β ι μ ν).symm

theorem pi_map_curry (μ : ι → κ → Measure α) [∀ i k, IsProbabilityMeasure (μ i k)] :
    (Measure.pi fun p : ι × κ => μ p.1 p.2).map Function.curry = Measure.pi fun i => Measure.pi (μ i) := by
  simpa only [Measure.infinitePi_eq_pi] using! Measure.infinitePi_map_curry μ

theorem measurePreserving_curry (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving Function.curry (Measure.pi fun p => μ p.1) (Measure.pi fun i => Measure.pi fun _ : κ => μ i) :=
  ⟨(MeasurableEquiv.curry ι κ α).measurable, pi_map_curry fun i _ => μ i⟩

theorem measurePreserving_uncurry (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving Function.uncurry (Measure.pi fun i => Measure.pi fun _ : κ => μ i) (Measure.pi fun p => μ p.1) :=
  (measurePreserving_curry μ).symm (.curry ι κ α)

theorem measurePreserving_halves (μ : κ → Measure α) [∀ k, IsProbabilityMeasure (μ k)] :
    MeasurePreserving (fun (y : κ × Fin 2 × ι → α) k => (fun i => y (k, 0, i), fun i => y (k, 1, i)))
      (Measure.pi fun p => μ p.1) (Measure.pi fun k => (Measure.pi fun _ => μ k).prod (Measure.pi fun _ => μ k)) := by
  have two (k) := (measurePreserving_finTwoArrow (Measure.pi fun _ : ι => μ k)).comp
    (measurePreserving_curry fun _ => μ k)
  exact (measurePreserving_pi _ _ two).comp (measurePreserving_curry μ)

theorem measurePreserving_split (μ : Measure α) [IsProbabilityMeasure μ] (m N : ℕ) :
    MeasurePreserving (fun y : Fin (m + N) → α => (fun i => y (.castAdd N i), fun i => y (.natAdd m i)))
      (Measure.pi fun _ => μ) ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
  (measurePreserving_sumPiEquivProdPi fun _ : Fin m ⊕ Fin N => μ).comp
    (measurePreserving_piCongrLeft (fun _ => μ) finSumFinEquiv).symm

theorem measurable_finCons (x : Fin N → α) : Measurable fun a : α => (Fin.cons a x : Fin (N + 1) → α) :=
  measurable_pi_iff.2 (Fin.cases measurable_id fun _ => measurable_const)

theorem Measure.pi_dirac {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (x : ∀ i, X i) :
    (Measure.pi fun i => dirac (x i)) = dirac x := (infinitePi_eq_pi _).symm.trans (infinitePi_dirac x)

/-- Functions of distinct independent variables are independent. -/
theorem pi_map_comp (μ : κ → Measure α) [∀ i, IsProbabilityMeasure (μ i)] {e : ι → κ} (he : e.Injective)
    {g : ι → α → β} (hg : ∀ i, Measurable (g i)) :
    (Measure.pi μ).map (fun x i => g i (x (e i))) = Measure.pi fun i => (μ (e i)).map (g i) := by
  have indep := ((iIndepFun_pi (μ := μ) (X := fun _ => id) fun _ => aemeasurable_id).precomp he).comp g hg
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => ((hg i).comp (measurable_pi_apply (e i))).aemeasurable] at indep
  refine indep.trans (congrArg _ (funext fun i => ?_))
  rw [← (measurePreserving_eval μ (e i)).map_eq, Measure.map_map (hg i) (measurable_pi_apply _)]
  rfl

/-- A product in which the factors of the first kind are points. -/
theorem pi_sum_dirac (x : ι → α) (μ : κ → Measure α) [∀ b, IsProbabilityMeasure (μ b)] :
    Measure.pi (Sum.elim (fun a => .dirac (x a)) μ) = (Measure.pi μ).map (Sum.elim x) := by
  have : ∀ i, IsProbabilityMeasure (Sum.elim (fun a => Measure.dirac (x a)) μ i) := by
    rintro (_ | _) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  rw [← (measurePreserving_sumPiEquivProdPi_symm (Sum.elim (fun a => Measure.dirac (x a)) μ)).map_eq]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Measure.pi_dirac, Measure.dirac_prod, Measure.map_map (MeasurableEquiv.measurable _) measurable_prodMk_left]
  rfl

/-! ## Product densities -/

private theorem lintegral_fin_prod (μ : Fin N → Measure α) [∀ i, SigmaFinite (μ i)] {f : Fin N → α → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) : ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ a, f i a ∂μ i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← (measurePreserving_cons μ).lintegral_comp (by fun_prop), Fin.prod_univ_succ, ← ih _ fun i => hf i.succ,
      ← lintegral_prod_mul (hf 0).aemeasurable (Measurable.aemeasurable (by fun_prop))]
    simp [Fin.prod_univ_succ]

theorem lintegral_pi_prod (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)] {f : ι → α → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) : ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ a, f i a ∂μ i := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft μ e).lintegral_comp (by fun_prop), ← e.prod_comp,
    ← lintegral_fin_prod _ fun i => hf (e i)]
  simp only [← e.prod_comp, MeasurableEquiv.piCongrLeft_apply_apply]

theorem pi_withDensity (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)] {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    (Measure.pi fun i => (μ i).withDensity (f i)) = (Measure.pi μ).withDensity fun x => ∏ i, f i (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  simp only [withDensity_apply _ (.univ_pi hs), withDensity_apply _ (hs _), Measure.restrict_pi_pi]
  exact lintegral_pi_prod _ hf

/-! ## Products of kernels -/

theorem measurable_measure_pi {K : ι → α → Measure β} [∀ i a, IsFiniteMeasure (K i a)]
    (h : ∀ i, Measurable (K i)) :
    Measurable fun a => Measure.pi fun i => K i a := by
  refine .measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_fun_prod _ fun i _ => (Measure.measurable_coe (hs i trivial)).comp (h i)
  · simp only [Measure.pi_univ]
    exact Finset.measurable_fun_prod _ fun i _ => (Measure.measurable_coe .univ).comp (h i)

/-- Independent mixtures. -/
theorem Measure.pi_bind {K : ι → α → Measure β} (h : ∀ i, Measurable (K i)) [∀ i a, IsProbabilityMeasure (K i a)]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi fun i => (μ i).bind (K i)) = (Measure.pi μ).bind fun x => Measure.pi fun i => K i (x i) := by
  have prob (i) := isProbabilityMeasure_bind_of_measurable (μ := μ i) (h i)
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.bind_apply (.univ_pi hs)
    (measurable_measure_pi fun i => (h i).fun_comp (measurable_pi_apply i)).aemeasurable]
  simp only [Measure.pi_pi, Measure.bind_apply (hs _) (h _).aemeasurable]
  exact lintegral_pi_prod _ fun i => (Measure.measurable_coe (hs i)).comp (h i)

end MeasureTheory

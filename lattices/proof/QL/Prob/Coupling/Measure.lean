/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Prob.Measure.Kernel
import QL.Prob.Pmf.Mean
public import QLStatement.Base.Math.Coupling
import QL.Prob.Measure.Density
import QL.Prob.Distance.Mixture
public import PaperDetails.Common.Laws
public import PaperDefs.Common.Probability
public import PaperDetails.Common.Mixtures

/-! # Couplings of measures up to an error -/

public section

namespace MeasureTheory.Measure

variable {α α' β β' : Type} [MeasurableSpace α] [MeasurableSpace α'] [MeasurableSpace β] [MeasurableSpace β']

namespace Coupled

variable {R S : α → β → Prop} {R' : α' → β' → Prop} {μ : Measure α} {μ' : Measure α'} {ν : Measure β}
  {ν' : Measure β'} {ε ε' : ℝ}

private theorem real_preimage_le [IsFiniteMeasure ν] {f : α → β} (hf : MeasurePreserving f μ ν) (s : Set β) :
    μ.real (f ⁻¹' s) ≤ ν.real s := ENNReal.toReal_mono (measure_ne_top _ _) (hf.measure_preimage_le s)

theorem of_measure {γ : Measure (α × β)} [IsProbabilityMeasure γ] (fst : γ.map Prod.fst = μ)
    (snd : γ.map Prod.snd = ν) (bad : γ.real {x | ¬R x.1 x.2} ≤ ε) : Coupled R μ ν ε :=
  ⟨_, _, γ, ‹_›, _, _, ⟨measurable_fst, fst⟩, ⟨measurable_snd, snd⟩, bad⟩

/-- The left variable is a function of the right one. -/
theorem of_map [IsProbabilityMeasure ν] {f : β → α} (hf : MeasurePreserving f ν μ) (bad : ν.real {y | ¬R (f y) y} ≤ ε) :
    Coupled R μ ν ε := ⟨_, _, ν, ‹_›, f, id, hf, .id ν, bad⟩

theorem refl [IsProbabilityMeasure μ] : Coupled Eq μ μ 0 := of_map (.id μ) (by simp)

theorem isProbabilityMeasure_right (h : Coupled R μ ν ε) : IsProbabilityMeasure ν := by
  obtain ⟨_, _, _, _, _, _, -, ⟨hY, rfl⟩, -⟩ := h
  infer_instance

theorem map (h : Coupled R μ ν ε) {f : α → α'} {g : β → β'} (hf : MeasurePreserving f μ μ')
    (hg : MeasurePreserving g ν ν') (hR : ∀ a b, R a b → R' (f a) (g b)) : Coupled R' μ' ν' ε := by
  obtain ⟨_, _, P, _, X, Y, hX, hY, bad⟩ := h
  exact ⟨_, _, P, ‹_›, _, _, hf.comp hX, hg.comp hY, (measureReal_mono fun _ => mt (hR _ _)).trans bad⟩

theorem mono (h : Coupled R μ ν ε) (hR : ∀ a b, R a b → S a b) (le : ε ≤ ε') : Coupled S μ ν ε' := by
  obtain ⟨_, _, P, _, X, Y, hX, hY, bad⟩ := h.map (.id μ) (.id ν) hR
  exact ⟨_, _, P, ‹_›, X, Y, hX, hY, bad.trans le⟩

/-- An exceptional event for the right variable alone. -/
theorem and_notMem (h : Coupled R μ ν ε) {s : Set β} (hs : ν.real s ≤ ε') :
    Coupled (fun a b => R a b ∧ b ∉ s) μ ν (ε + ε') := by
  have := h.isProbabilityMeasure_right
  obtain ⟨_, _, P, _, X, Y, hX, hY, bad⟩ := h
  refine ⟨_, _, P, ‹_›, X, Y, hX, hY, ?_⟩
  calc _ ≤ P.real ({ω | ¬R (X ω) (Y ω)} ∪ Y ⁻¹' s) :=
        measureReal_mono fun ω hω => (not_and_or.1 hω).imp_right not_not.1
    _ ≤ ε + ε' := by grw [measureReal_union_le, bad, real_preimage_le hY s, hs]

theorem prod (h : Coupled R μ ν ε) (h' : Coupled R' μ' ν' ε') :
    Coupled (fun a b => R a.1 b.1 ∧ R' a.2 b.2) (μ.prod μ') (ν.prod ν') (ε + ε') := by
  obtain ⟨_, _, P, _, X, Y, hX, hY, bad⟩ := h
  obtain ⟨_, _, P', _, X', Y', hX', hY', bad'⟩ := h'
  refine ⟨_, _, P.prod P', inferInstance, _, _, hX.prod hX', hY.prod hY', ?_⟩
  calc _ ≤ (P.prod P').real (Prod.fst ⁻¹' {ω | ¬R (X ω) (Y ω)} ∪ Prod.snd ⁻¹' {ω | ¬R' (X' ω) (Y' ω)}) :=
        measureReal_mono fun ω hω => not_and_or.1 hω
    _ ≤ ε + ε' := by
        grw [measureReal_union_le, real_preimage_le measurePreserving_fst, real_preimage_le measurePreserving_snd,
          bad, bad']

theorem pi {ι : Type} [Fintype ι] {α β : ι → Type} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    {R : ∀ i, α i → β i → Prop} {μ : ∀ i, Measure (α i)} {ν : ∀ i, Measure (β i)} {ε : ι → ℝ}
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] (h : ∀ i, Coupled (R i) (μ i) (ν i) (ε i)) :
    Coupled (fun a b => ∀ i, R i (a i) (b i)) (.pi μ) (.pi ν) (∑ i, ε i) := by
  choose Ω _ P _ X Y hX hY bad using h
  refine ⟨_, _, .pi P, inferInstance, _, _, measurePreserving_pi _ _ hX, measurePreserving_pi _ _ hY, ?_⟩
  calc _ ≤ (Measure.pi P).real (⋃ i, Function.eval i ⁻¹' {ω | ¬R i (X i ω) (Y i ω)}) :=
        measureReal_mono fun ω hω => Set.mem_iUnion.2 (not_forall.1 hω)
    _ ≤ ∑ i, (Measure.pi P).real (Function.eval i ⁻¹' {ω | ¬R i (X i ω) (Y i ω)}) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ i, ε i := Finset.sum_le_sum fun i _ => (real_preimage_le (measurePreserving_eval P i) _).trans (bad i)

end Coupled

end MeasureTheory.Measure

/-! ## Common parts, statistical distance, mixtures -/

open scoped ENNReal

namespace MeasureTheory.Measure.Coupled

open Set

variable {α β Ω : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω] {R : α → β → Prop} {μ : Measure α}
  {ν ν' : Measure β} {ε ε' : ℝ}

theorem symm (h : Coupled R μ ν ε) : Coupled (flip R) ν μ ε :=
  have ⟨_, _, P, _, X, Y, hX, hY, bad⟩ := h
  ⟨_, _, P, ‹_›, Y, X, hY, hX, bad⟩

theorem nonneg (h : Coupled R μ ν ε) : 0 ≤ ε :=
  have ⟨_, _, _, _, _, _, _, _, bad⟩ := h
  measureReal_nonneg.trans bad

/-- What is left of two probability measures after a common part of mass `1 - c` is coupled independently. -/
private theorem exists_rest {ρ : Measure α} {ρ' : Measure β} {c : ℝ≥0∞} (hc : c ≠ ∞) (h : ρ univ = c)
    (h' : ρ' univ = c) :
    ∃ γ : Measure (α × β), γ.map Prod.fst = ρ ∧ γ.map Prod.snd = ρ' ∧ γ univ = c := by
  have : IsFiniteMeasure ρ' := ⟨h'.trans_lt hc.lt_top⟩
  obtain rfl | h0 := eq_or_ne c 0
  · exact ⟨0, by simp [measure_univ_eq_zero.1 h], by simp [measure_univ_eq_zero.1 h'], rfl⟩
  refine ⟨c⁻¹ • ρ.prod ρ', ?_, ?_, ?_⟩
  · rw [Measure.map_smul _ measurable_fst.aemeasurable, map_fst_prod, h', smul_smul, ENNReal.inv_mul_cancel h0 hc,
      one_smul]
  · rw [Measure.map_smul _ measurable_snd.aemeasurable, map_snd_prod, h, smul_smul, ENNReal.inv_mul_cancel h0 hc,
      one_smul]
  · rw [smul_apply, ← univ_prod_univ, prod_prod, h, h', smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel h0 hc, one_mul]

/-- A common part of two probability measures extends to a coupling. -/
theorem of_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {κ : Measure Ω} {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (h : κ.map X ≤ μ) (h' : κ.map Y ≤ ν) (h0 : 0 ≤ ε) (h0' : 0 ≤ ε')
    (bad : κ {ω | ¬R (X ω) (Y ω)} ≤ .ofReal ε) (mass : 1 - κ univ ≤ .ofReal ε') : Coupled R μ ν (ε + ε') := by
  have := isFiniteMeasure_of_le μ h
  have := isFiniteMeasure_of_le ν h'
  obtain ⟨γ, fst, snd, rest⟩ := exists_rest (ρ := μ - κ.map X) (ρ' := ν - κ.map Y) (c := 1 - κ univ) (by simp)
    (by simp [sub_apply .univ h, map_apply hX]) (by simp [sub_apply .univ h', map_apply hY])
  have law {δ : Type} [MeasurableSpace δ] {f : Ω → δ} {g : α × β → δ} (hf : Measurable f) (hg : Measurable g) :
      MeasurePreserving (Sum.elim f g) (κ.map .inl + γ.map .inr) (γ.map g + κ.map f) := ⟨hf.sumElim hg, by
    rw [Measure.map_add _ _ (hf.sumElim hg), map_map (hf.sumElim hg) measurable_inl,
      map_map (hf.sumElim hg) measurable_inr, add_comm]
    rfl⟩
  have left := law hX measurable_fst
  have right := law hY measurable_snd
  rw [fst, sub_add_cancel_of_le h] at left
  rw [snd, sub_add_cancel_of_le h'] at right
  refine ⟨_, _, _, ⟨(left.measure_preimage .univ).trans measure_univ⟩, _, _, left, right,
    ENNReal.toReal_le_of_le_ofReal (add_nonneg h0 h0') ?_⟩
  let B : Set (Ω ⊕ α × β) := .inl '' toMeasurable κ {ω | ¬R (X ω) (Y ω)} ∪ range .inr
  have hB : MeasurableSet B := (measurableSet_toMeasurable ..).inl_image.union measurableSet_range_inr
  have cover : {z | ¬R (Sum.elim X Prod.fst z) (Sum.elim Y Prod.snd z)} ⊆ B := by
    rintro (ω | _) unrelated
    exacts [.inl ⟨ω, subset_toMeasurable _ _ unrelated, rfl⟩, .inr ⟨_, rfl⟩]
  calc _ ≤ κ (.inl ⁻¹' B) + γ (.inr ⁻¹' B) := by
        grw [measure_mono cover, add_apply, map_apply measurable_inl hB, map_apply measurable_inr hB]
    _ ≤ .ofReal ε + .ofReal ε' := by
        refine add_le_add ?_ ((measure_mono (subset_univ _)).trans (rest.trans_le mass))
        simpa [B, preimage_image_eq _ Sum.inl_injective] using bad
    _ = _ := (ENNReal.ofReal_add h0 h0').symm

/-- The common part of `ν` and `ν'` has the density `min(1, dν'/dν)` and a mass of at least `1 - tv`. -/
private theorem one_sub_lintegral_min [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    1 - ∫⁻ b, min 1 (ν'.rnDeriv ν b) ∂ν ≤ .ofReal (ν.totalVariation ν') := by
  obtain ⟨S, hS, sing, null⟩ := mutuallySingular_singularPart ν' ν
  let A := S ∩ {b | ν'.rnDeriv ν b < 1}
  have hA : MeasurableSet A := hS.inter (measurableSet_lt (measurable_rnDeriv ..) measurable_const)
  have inside : ν' A ≤ ∫⁻ b in A, min 1 (ν'.rnDeriv ν b) ∂ν := by
    rw [setLIntegral_congr_fun hA fun b hb => min_eq_right hb.2.le, ← withDensity_apply _ hA]
    nth_rw 1 [haveLebesgueDecomposition_add ν' ν]
    rw [add_apply, measure_mono_null inter_subset_left sing, zero_add]
  have outside : ν Aᶜ ≤ ∫⁻ b in Aᶜ, min 1 (ν'.rnDeriv ν b) ∂ν := by
    rw [← setLIntegral_one]
    refine setLIntegral_mono_ae' hA.compl ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 null] with b hb hb'
    exact le_min le_rfl (not_lt.1 fun lt => hb' ⟨not_not.1 hb, lt⟩)
  have diff : ν A ≤ ν' A + .ofReal (ν.totalVariation ν') := by
    simpa [hA] using lintegral_le_add_tv ν ν' (measurable_one.indicator hA) fun _ => indicator_le_self ..
  rw [tsub_le_iff_left, ← lintegral_add_compl _ hA, add_right_comm]
  exact (prob_add_prob_compl (μ := ν) hA).ge.trans (add_le_add (diff.trans (add_le_add_left inside _)) outside)

/-- The right measure is replaced by a close one. -/
theorem of_tv [IsProbabilityMeasure ν'] (h : Coupled R μ ν ε) (tv : ν.totalVariation ν' ≤ ε') :
    Coupled R μ ν' (ε + ε') := by
  have := h.isProbabilityMeasure_right
  have := h.symm.isProbabilityMeasure_right
  have h0 := h.nonneg
  obtain ⟨Ω, _, P, _, X, Y, hX, hY, bad⟩ := h
  have meas : Measurable fun b => min 1 (ν'.rnDeriv ν b) := measurable_const.min (measurable_rnDeriv ..)
  let common := P.withDensity fun ω => min 1 (ν'.rnDeriv ν (Y ω))
  have le : common ≤ P := by simpa using withDensity_mono (μ := P) (g := 1) (.of_forall fun _ => min_le_left ..)
  have left : common.map X ≤ μ := hX.map_eq ▸ map_mono le hX.measurable
  have right : common.map Y ≤ ν' := by
    rw [map_withDensity_comp _ hY.measurable meas, hY.map_eq]
    exact (withDensity_mono (.of_forall fun _ => min_le_right ..)).trans (le_iff'.2 (withDensity_rnDeriv_le _ _))
  have unrelated : common {ω | ¬R (X ω) (Y ω)} ≤ .ofReal ε :=
    (le_iff'.1 le _).trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) h0).2 bad)
  have mass : 1 - common univ ≤ .ofReal ε' := by
    rw [withDensity_apply _ .univ, restrict_univ, hY.lintegral_comp meas]
    exact one_sub_lintegral_min.trans (ENNReal.ofReal_le_ofReal tv)
  exact of_le hX.measurable hY.measurable left right h0 ((tv_nonneg ..).trans tv) unrelated mass

variable (hR : MeasurableSet {p : α × β | R p.1 p.2})
include hR

theorem exists_measure (h : Coupled R μ ν ε) : ∃ γ : Measure (α × β), IsProbabilityMeasure γ ∧ γ.map Prod.fst = μ ∧
    γ.map Prod.snd = ν ∧ γ {p | ¬R p.1 p.2} ≤ .ofReal ε := by
  obtain ⟨_, _, P, _, X, Y, hX, hY, bad⟩ := h
  have hXY := hX.measurable.prodMk hY.measurable
  refine ⟨P.map fun ω => (X ω, Y ω), inferInstance, (map_map measurable_fst hXY).trans hX.map_eq,
    (map_map measurable_snd hXY).trans hY.map_eq, (map_apply hXY hR.compl).trans_le ?_⟩
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (measureReal_nonneg.trans bad)).2 bad

/-- A common choice, and a measurable family of couplings of what follows. -/
theorem bind {l : Measure Ω} [IsProbabilityMeasure l] {Γ : Ω → Measure (α × β)} [∀ t, IsProbabilityMeasure (Γ t)]
    (hΓ : Measurable Γ) (h0 : 0 ≤ ε) (bad : ∀ᵐ t ∂l, Γ t {p | ¬R p.1 p.2} ≤ .ofReal ε) :
    Coupled R (l.bind fun t => (Γ t).map Prod.fst) (l.bind fun t => (Γ t).map Prod.snd) ε := by
  have : IsProbabilityMeasure (l.bind Γ) := isProbabilityMeasure_bind_of_measurable hΓ
  refine of_measure (map_bind l hΓ measurable_fst) (map_bind l hΓ measurable_snd) (ENNReal.toReal_le_of_le_ofReal h0 ?_)
  exact (bind_apply hR.compl hΓ.aemeasurable).trans_le (lintegral_le_const bad)

/-- A common discrete choice, and couplings of what follows. -/
theorem mix {G : Type} (g : PMF G) {μ : G → Measure α} {ν : G → Measure β}
    (h : ∀ x ∈ g.support, Coupled R (μ x) (ν x) ε) : Coupled R (g.mix μ) (g.mix ν) ε := by
  classical
  obtain ⟨x₀, h₀⟩ := g.support_nonempty
  let base (x : G) : g.support := if hx : x ∈ g.support then ⟨x, hx⟩ else ⟨x₀, h₀⟩
  choose γ _ fst snd bad using fun x : g.support => (h x x.2).exists_measure hR
  have congr {δ : Type} [MeasurableSpace δ] {K : g.support → Measure δ} {K' : G → Measure δ} (e : ∀ x, K x = K' x) :
      (g.mix fun x => K (base x)) = g.mix K' := PMF.mix_congr fun x hx => by simp only [base, hx, e, ↓reduceDIte]
  refine of_measure (γ := g.mix fun x => γ (base x)) ((PMF.map_mix _ _ measurable_fst).trans (congr fst))
    ((PMF.map_mix _ _ measurable_snd).trans (congr snd)) (ENNReal.toReal_le_of_le_ofReal (h x₀ h₀).nonneg ?_)
  exact (PMF.mix_apply _ _ hR.compl).trans_le (PMF.tsum_mul_le fun x _ => bad _)

/-- A discrete choice with close distributions, and couplings of what follows. -/
theorem step {G : Type} {g g' : PMF G} {μ : G → Measure α} {ν : G → Measure β} [∀ x, IsProbabilityMeasure (ν x)]
    (tv : g.totalVariation g' ≤ ε') (h : ∀ x ∈ g.support, Coupled R (μ x) (ν x) ε) :
    Coupled R (g.mix μ) (g'.mix ν) (ε + ε') :=
  (mix hR g h).of_tv ((PMF.tv_mix_le ..).trans tv)

/-- A common parameter `t`, then discrete choices with close distributions, on which the variables depend. -/
theorem family {G : Type} {l : Measure Ω} [IsProbabilityMeasure l] {P Q : Ω → PMF G} {f : Ω → G → α} {g : Ω → G → β}
    (hP : Measurable fun t => ((P t).map fun a => (f t a, g t a)).toMeasure)
    (hQ : Measurable fun t => ((Q t).map (g t)).toMeasure) (h0 : 0 ≤ ε)
    (bad : ∀ᵐ t ∂l, (P t).prob {a | ¬R (f t a) (g t a)} ≤ ε) (tv : ∀ᵐ t ∂l, (P t).totalVariation (Q t) ≤ ε') :
    Coupled R (l.bind fun t => ((P t).map (f t)).toMeasure) (l.bind fun t => ((Q t).map (g t)).toMeasure) (ε + ε') := by
  have fst (t) : ((P t).map fun a => (f t a, g t a)).toMeasure.map Prod.fst = ((P t).map (f t)).toMeasure := by
    rw [PMF.toMeasure_map _ _ measurable_fst, PMF.map_comp]; rfl
  have snd (t) : ((P t).map fun a => (f t a, g t a)).toMeasure.map Prod.snd = ((P t).map (g t)).toMeasure := by
    rw [PMF.toMeasure_map _ _ measurable_snd, PMF.map_comp]; rfl
  have same := bind hR (l := l) hP h0 (bad.mono fun t ht => by
    rw [← ofReal_measureReal, PMF.real_toMeasure _ (A := {p : α × β | ¬R p.1 p.2}) hR.compl, PMF.pr_map]
    exact ENNReal.ofReal_le_ofReal ht)
  have hP' := (measurable_map _ measurable_snd).fun_comp hP
  simp only [fst, snd] at same hP'
  have := isProbabilityMeasure_bind_of_measurable (μ := l) hQ
  refine same.of_tv (tv_bind_bind_le l hP' hQ (tv.mono fun t ht => ?_))
  simpa only [PMF.toMeasure_map_eq_mix_dirac] using (PMF.tv_mix_le ..).trans ht

end MeasureTheory.Measure.Coupled

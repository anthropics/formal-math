/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Measure.Circle

/-! # Variables with a bounded density modulo `1`: rounding an approximation rarely changes the result -/

public section

namespace QL

open Common

open MeasureTheory Real Set

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y}
  {g : X → UnitAddCircle} {c c' η : ℝ} {N : ℕ}

/-- The variable `g` with values in `ℝ/ℤ` has a density of at most `c`. -/
structure DensityMod (μ : Measure X) (g : X → UnitAddCircle) (c : ℝ) : Prop where
  measurable : Measurable g
  le : ∀ S, MeasurableSet S → μ (g ⁻¹' S) ≤ .ofReal c * volume S

namespace DensityMod

theorem mono (h : DensityMod μ g c) (le : c ≤ c') : DensityMod μ g c' :=
  ⟨h.measurable, fun S hS => (h.le S hS).trans (by gcongr)⟩

theorem one_le [IsProbabilityMeasure μ] (h : DensityMod μ g c) : 1 ≤ c := by simpa using h.le _ .univ

theorem comp {φ : Y → X} (h : DensityMod μ g c) (hφ : MeasurePreserving φ ν μ) : DensityMod ν (fun y => g (φ y)) c :=
  ⟨h.measurable.comp hφ.measurable, fun S hS =>
    (hφ.measure_preimage (h.measurable hS).nullMeasurableSet).trans_le (h.le S hS)⟩

theorem map {φ : Y → X} (hφ : MeasurePreserving φ ν μ) (hg : Measurable g) (h : DensityMod ν (fun y => g (φ y)) c) :
    DensityMod μ g c :=
  ⟨hg, fun S hS => (hφ.measure_preimage (hg hS).nullMeasurableSet).ge.trans (h.le S hS)⟩

/-- A measure that is dominated. -/
theorem of_le {μ' : Measure X} (h : DensityMod μ g c) (hc' : 0 ≤ c') (le : μ' ≤ ENNReal.ofReal c' • μ) :
    DensityMod μ' g (c' * c) :=
  ⟨h.measurable,
    fun S hS => by grw [le _, Measure.smul_apply, smul_eq_mul, h.le S hS, ENNReal.ofReal_mul hc', mul_assoc]⟩

theorem const_add (h : DensityMod μ g c) (a : UnitAddCircle) : DensityMod μ (fun x => a + g x) c :=
  ⟨h.measurable.const_add a, fun S hS => measure_preimage_add volume a S ▸ h.le _ (measurable_const_add a hS)⟩

theorem bind [IsProbabilityMeasure ν] {K : Y → Measure X} (hK : Measurable K) (h : ∀ y, DensityMod (K y) g c) :
    DensityMod (ν.bind K) g c := by
  obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure ν
  refine ⟨(h y).measurable, fun S hS => ?_⟩
  rw [Measure.bind_apply ((h y).measurable hS) hK.aemeasurable]
  exact lintegral_le_const (.of_forall fun y => (h y).le S hS)

/-- Conditioning on an independent variable. -/
theorem prod [IsProbabilityMeasure ν] [SFinite μ] {f : Y × X → UnitAddCircle} (hf : Measurable f)
    (h : ∀ y, DensityMod μ (fun x => f (y, x)) c) : DensityMod (ν.prod μ) f c :=
  ⟨hf, fun S hS => (Measure.prod_apply (hf hS)).trans_le (lintegral_le_const (.of_forall fun y => (h y).le S hS))⟩

theorem prod_symm [IsProbabilityMeasure ν] [SFinite μ] {f : X × Y → UnitAddCircle} (hf : Measurable f)
    (h : ∀ y, DensityMod μ (fun x => f (x, y)) c) : DensityMod (μ.prod ν) f c :=
  .map Measure.measurePreserving_swap hf (.prod (hf.comp measurable_swap) h)

/-- A sum of independent variables. -/
theorem sum {n : ℕ} {μ : Fin n → Measure X} [∀ i, IsProbabilityMeasure (μ i)] {f : Fin n → X → ℝ}
    (hf : ∀ i, Measurable (f i)) (k : Fin n) (h : DensityMod (μ k) (f k ·) c) :
    DensityMod (Measure.pi μ) (fun x => (∑ i, f i (x i) : ℝ)) c := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 k.pos
  refine .map ((measurePreserving_piFinSuccAbove μ k).symm _) (by fun_prop) (.prod_symm (by fun_prop) fun x => ?_)
  simpa [Fin.sum_univ_succAbove _ k, Fin.insertNthEquiv, add_comm] using
    h.const_add (∑ i, f (k.succAbove i) (x i) : ℝ)

theorem cellEdge_le [NeZero N] (h : DensityMod μ g c) (a : ℝ) (hη : 0 ≤ η) :
    μ (g ⁻¹' cellEdge N a η) ≤ .ofReal (c * (2 * N * η)) := by
  grw [h.le _ measurableSet_cellEdge, volume_cellEdge_le, ← ENNReal.ofReal_mul' (by positivity)]

variable [IsProbabilityMeasure μ]

theorem real_cellEdge_le [NeZero N] (h : DensityMod μ g c) (a : ℝ) (hη : 0 ≤ η) :
    μ.real (g ⁻¹' cellEdge N a η) ≤ c * (2 * N * η) :=
  have := h.one_le
  ENNReal.toReal_le_of_le_ofReal (by positivity) (h.cellEdge_le a hη)

/-- The union bound over the coordinates. -/
theorem real_iUnion_cellEdge_le [NeZero N] {J : Type*} [Fintype J] {g : J → X → UnitAddCircle}
    (h : ∀ j, DensityMod μ (g j) c) (a : ℝ) (hη : 0 ≤ η) :
    μ.real (⋃ j, g j ⁻¹' cellEdge N a η) ≤ Fintype.card J * (c * (2 * N * η)) :=
  (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun j _ => (h j).real_cellEdge_le a hη).trans_eq (by simp))

/-- The integer parts of `g x` and of approximations `φ x`, which are good outside `bad`. -/
theorem real_floor_ne_le {J : Type*} [Fintype J] {g φ : X → J → ℝ} (h : ∀ j, DensityMod μ (g · j) c) (hη : 0 ≤ η)
    {bad : Set X} (near : ∀ x ∉ bad, ∀ j, |φ x j - g x j| ≤ η) :
    μ.real {x | (fun j => ⌊φ x j⌋) ≠ fun j => ⌊g x j⌋} ≤ μ.real bad + Fintype.card J * (c * (2 * η)) := by
  have edges := real_iUnion_cellEdge_le (N := 1) h 0 hη
  rw [Nat.cast_one, mul_one] at edges
  refine (measureReal_mono fun x ne => ?_).trans ((measureReal_union_le ..).trans (add_le_add_right edges _))
  by_contra good
  simp only [mem_union, mem_iUnion, not_or, not_exists, mem_preimage] at good
  exact ne (funext fun j => by simpa using floor_eq_of_notMem_cellEdge (good.2 j) (near x good.1 j))

end DensityMod

theorem densityMod_volume : DensityMod volume id 1 := ⟨measurable_id, by simp⟩

/-- A nonzero integer multiple of a uniform number in `[0, 1)`. -/
theorem densityMod_int_mul {m : ℤ} (hm : m ≠ 0) :
    DensityMod (volume.restrict (Ico 0 1)) (fun x : ℝ => (m * x : ℝ)) 1 := by
  have uniform := (Measure.measurePreserving_zsmul volume hm).comp (UnitAddCircle.measurePreserving_mk 0)
  rw [zero_add, ← restrict_Ico_eq_restrict_Ioc] at uniform
  simpa only [Function.comp, id, ← AddCircle.coe_zsmul, zsmul_eq_mul] using densityMod_volume.comp uniform

end QL

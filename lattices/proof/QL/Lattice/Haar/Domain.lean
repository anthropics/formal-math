/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Haar.Cone

/-! # Fundamental domains of `SL_n(ℤ)` in `SL_n(ℝ)` -/

public section

namespace QL.Haar

open MeasureTheory Matrix QuotientGroup
open scoped ENNReal

variable {n : ℕ}

/-- `F` is a fundamental domain of `SL_n(ℤ)`: a Borel set that meets every coset `B SL_n(ℤ)` in exactly one point. -/
@[expose] def IsDomain (F : Set (SL n)) : Prop :=
  MeasurableSet F ∧ ∀ x : LatticeSpace n, ∃! B, B ∈ F ∧ QuotientGroup.mk B = x

private theorem eq_one_of_near {γ : SpecialLinearGroup (Fin n) ℤ}
    (h : ∀ i j, |(SpecialLinearGroup.map (Int.castRingHom ℝ) γ) i j - (1 : SL n) i j| < 1) : γ = 1 := by
  refine SpecialLinearGroup.ext _ _ fun i j => sub_eq_zero.1 (Int.abs_lt_one_iff.1 ?_)
  have near : |(γ i j : ℝ) - (1 : Matrix (Fin n) (Fin n) ℝ) i j| < 1 := h i j
  have cast_one : (1 : Matrix (Fin n) (Fin n) ℝ) i j = ((1 : SpecialLinearGroup (Fin n) ℤ) i j : ℤ) := by
    simp [one_apply]
  rw [cast_one] at near
  exact_mod_cast near

/-- `SL_n(ℤ)` is discrete: every point has a neighborhood that meets each coset at most once. -/
private theorem exists_nhds (g : SL n) : ∃ U ∈ nhds g, MeasurableSet U ∧ Set.InjOn (mk : SL n → LatticeSpace n) U := by
  have hV : IsOpen {B : SL n | ∀ i j, |B i j - (1 : SL n) i j| < 1} := by
    simp only [Set.ofPred_forall]
    have hc : Continuous fun B : SL n => B.1 := continuous_subtype_val
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt ((hc.matrix_elem i j).sub continuous_const).abs continuous_const
  have hc : Continuous fun p : SL n × SL n => p.1⁻¹ * p.2 := continuous_fst.inv.mul continuous_snd
  obtain ⟨U, V, hU, hV, gU, gV, h⟩ := isOpen_prod_iff.1 (hV.preimage hc) g g
    (by rw [Set.mem_preimage, inv_mul_cancel]; exact fun i j => by simp)
  refine ⟨U ∩ V, (hU.inter hV).mem_nhds ⟨gU, gV⟩, (hU.inter hV).measurableSet, fun a ha b hb e => ?_⟩
  obtain ⟨γ, hγ⟩ := QuotientGroup.eq.1 e
  have near := h (Set.mk_mem_prod ha.1 hb.2)
  rw [Set.mem_preimage, ← hγ] at near
  rw [← inv_mul_eq_one, ← hγ, eq_one_of_near near, map_one]

private theorem mem_image_mk {S : Set (SL n)} {B : SL n} :
    (mk B : LatticeSpace n) ∈ mk '' S ↔ ∃ γ : integerSubgroup n, B * γ ∈ S :=
  ⟨fun ⟨A, hA, e⟩ => ⟨⟨B⁻¹ * A, QuotientGroup.eq.1 e.symm⟩, by simpa⟩, fun ⟨γ, h⟩ => ⟨_, h, mk_mul_of_mem _ γ.2⟩⟩

theorem measurableSet_image_mk {S : Set (SL n)} (hS : MeasurableSet S) :
    MeasurableSet (mk '' S : Set (LatticeSpace n)) := by
  change MeasurableSet {B : SL n | (mk B : LatticeSpace n) ∈ mk '' S}
  simp only [mem_image_mk, Set.ofPred_exists]
  exact .iUnion fun γ => measurable_mul_const γ.1 hS

theorem exists_isDomain (n : ℕ) : ∃ F : Set (SL n), IsDomain F := by
  choose U hU hm hi using exists_nhds (n := n)
  obtain ⟨t, ht, hs⟩ := TopologicalSpace.countable_cover_nhds hU
  obtain ⟨s, rfl⟩ := ht.exists_eq_range (Set.nonempty_iff_ne_empty.2 fun e => by simpa [e] using hs.ge (Set.mem_univ 1))
  rw [Set.biUnion_range] at hs
  refine ⟨⋃ i, U (s i) ∩ mk ⁻¹' disjointed (fun i => (mk '' U (s i) : Set (LatticeSpace n))) i,
    .iUnion fun i => (hm _).inter (measurable_mk (.disjointed (fun i => measurableSet_image_mk (hm _)) i)), fun x => ?_⟩
  have : x ∈ ⋃ i, disjointed (fun i => (mk '' U (s i) : Set (LatticeSpace n))) i := by
    rw [iUnion_disjointed, ← Set.image_iUnion, hs]
    exact ⟨x.out, trivial, x.out_eq⟩
  obtain ⟨i, hx⟩ := Set.mem_iUnion.1 this
  obtain ⟨B, hB, rfl⟩ := disjointed_subset _ i hx
  refine ⟨B, ⟨Set.mem_iUnion.2 ⟨i, hB, hx⟩, rfl⟩, fun A ⟨hA, e⟩ => ?_⟩
  obtain ⟨j, hA, hj⟩ := Set.mem_iUnion.1 hA
  rw [Set.mem_preimage, e] at hj
  obtain rfl : i = j := by_contra fun h => Set.disjoint_left.1 (disjoint_disjointed _ h) hx hj
  exact hi _ hA hB e

variable {F : Set (SL n)}

private theorem IsDomain.existsUnique (hF : IsDomain F) (B : SL n) : ∃! γ : integerSubgroup n, B * γ ∈ F := by
  obtain ⟨A, ⟨hA, e⟩, u⟩ := hF.2 (QuotientGroup.mk B)
  refine ⟨⟨B⁻¹ * A, QuotientGroup.eq.1 e.symm⟩, by simpa, fun γ h => Subtype.ext ?_⟩
  exact eq_inv_mul_iff_mul_eq.2 (u _ ⟨h, mk_mul_of_mem _ γ.2⟩)

theorem IsDomain.iUnion (hF : IsDomain F) : ⋃ γ : integerSubgroup n, (· * γ.1) ⁻¹' F = Set.univ :=
  Set.eq_univ_of_forall fun B => Set.mem_iUnion.2 (hF.existsUnique B).exists

theorem IsDomain.coneMeasure_ne_zero (hF : IsDomain F) : coneMeasure n F ≠ 0 :=
  fun h => Haar.coneMeasure_ne_zero (n := n) <| by
  rw [← Measure.measure_univ_eq_zero, ← hF.iUnion, measure_iUnion_null_iff]
  exact fun γ => (measure_preimage_mul_right _ _ _).trans h

/-- The point of `F` in the coset `x`. -/
@[expose] noncomputable def IsDomain.sec (hF : IsDomain F) (x : LatticeSpace n) : SL n := (hF.2 x).exists.choose

theorem IsDomain.sec_mem (hF : IsDomain F) (x : LatticeSpace n) : hF.sec x ∈ F := (hF.2 x).exists.choose_spec.1

theorem IsDomain.mk_sec (hF : IsDomain F) (x : LatticeSpace n) : QuotientGroup.mk (hF.sec x) = x :=
  (hF.2 x).exists.choose_spec.2

theorem IsDomain.measurable_sec (hF : IsDomain F) : Measurable hF.sec := fun S hS => by
  convert measurableSet_image_mk (hS.inter hF.1) using 1
  ext x
  exact ⟨fun h => ⟨_, ⟨h, hF.sec_mem x⟩, hF.mk_sec x⟩, fun ⟨B, hB, e⟩ =>
    Set.mem_of_eq_of_mem (x := hF.sec x) ((hF.2 x).unique ⟨hF.sec_mem x, hF.mk_sec x⟩ ⟨hB.2, e⟩) hB.1⟩

/-- A measurable choice of a basis. -/
theorem exists_section (n : ℕ) : ∃ σ : LatticeSpace n → SL n, Measurable σ ∧ ∀ x, mk (σ x) = x :=
  have ⟨_, hF⟩ := exists_isDomain n
  ⟨hF.sec, hF.measurable_sec, hF.mk_sec⟩

theorem tsum_out_mk (f : SL n → ℝ≥0∞) (B : SL n) :
    ∑' γ : integerSubgroup n, f ((mk B : LatticeSpace n).out * γ) = ∑' γ : integerSubgroup n, f (B * γ) := by
  obtain ⟨h, e⟩ := mk_out_eq_mul (integerSubgroup n) B
  simp only [e, mul_assoc, ← Subgroup.coe_mul]
  exact (Equiv.mulLeft h).tsum_eq fun γ => f (B * γ)

theorem IsDomain.tsum_indicator (hF : IsDomain F) (φ : LatticeSpace n → ℝ≥0∞) (B : SL n) :
    ∑' γ : integerSubgroup n, F.indicator (fun A => φ (QuotientGroup.mk A)) (B * γ) = φ (QuotientGroup.mk B) := by
  obtain ⟨γ, h, u⟩ := hF.existsUnique B
  rw [tsum_eq_single γ fun δ hδ => Set.indicator_of_notMem (fun h => hδ (u δ h)) _, Set.indicator_of_mem h,
    mk_mul_of_mem _ γ.2]

/-- The sum over a fiber is a measurable function on the space of lattices. -/
theorem measurable_tsum_out {f : SL n → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun x : LatticeSpace n => ∑' γ : integerSubgroup n, f (x.out * γ) := by
  simp only [measurable_iff_mk, tsum_out_mk]
  exact .tsum fun γ => hf.comp (measurable_mul_const _)

theorem IsDomain.isFundamentalDomain (hF : IsDomain F) : IsFundamentalDomain (integerSubgroup n).op F (coneMeasure n) :=
  .mk' hF.1.nullMeasurableSet fun B => ((integerSubgroup n).equivOp.existsUnique_congr fun _ => Iff.rfl).1
    (hF.existsUnique B)

/-- Unfolding on a fundamental domain. -/
theorem IsDomain.unfold (hF : IsDomain F) {f : SL n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ B in F, ∑' γ : integerSubgroup n, f ((mk B : LatticeSpace n).out * γ) ∂coneMeasure n =
      ∫⁻ B, f B ∂coneMeasure n := by
  have : Countable (integerSubgroup n).op := (integerSubgroup n).equivOp.countable_iff.1 inferInstance
  simp only [tsum_out_mk]
  rw [lintegral_tsum fun γ => (hf.fun_comp (measurable_mul_const _)).aemeasurable,
    hF.isFundamentalDomain.lintegral_eq_tsum'', ← (integerSubgroup n).equivOp.tsum_eq]
  rfl

private theorem IsDomain.preimage_mul (hF : IsDomain F) (g : SL n) : IsDomain ((g⁻¹ * ·) ⁻¹' F) :=
  ⟨measurable_const_mul _ hF.1, fun x => ((Equiv.mulLeft g).existsUnique_congr fun B => by
    simp only [Equiv.coe_mulLeft, Set.mem_preimage, inv_mul_cancel_left, eq_inv_smul_iff]
    rfl).1 (hF.2 (g⁻¹ • x))⟩

/-- A fundamental domain of finite measure gives an invariant probability measure. -/
theorem IsDomain.isHaarRandom (hF : IsDomain F) (h : coneMeasure n F ≠ ∞) :
    IsHaarRandom ((coneMeasure n F)⁻¹ • ((coneMeasure n).restrict F).map QuotientGroup.mk) where
  isProbability := ⟨by simp [Measure.map_apply measurable_mk, ENNReal.inv_mul_cancel hF.coneMeasure_ne_zero h]⟩
  invariant g := by
    ext A hA
    have hg := measurable_const_smul g hA
    simp only [Measure.map_apply (measurable_const_smul g) hA, Measure.smul_apply, Measure.map_apply measurable_mk hA,
      Measure.map_apply measurable_mk hg, Measure.restrict_apply (measurable_mk hA),
      Measure.restrict_apply (measurable_mk hg)]
    rw [hF.isFundamentalDomain.measure_set_eq (hF.preimage_mul g).isFundamentalDomain (measurable_mk hA) fun γ => ?_,
      ← measure_preimage_mul _ g (_ ∩ (g⁻¹ * ·) ⁻¹' F)]
    · congr 2
      ext B
      simp only [Set.mem_inter_iff, Set.mem_preimage, inv_mul_cancel_left]
      rfl
    · ext B
      exact iff_of_eq (congrArg (· ∈ A) (mk_mul_of_mem B γ.2))

end QL.Haar

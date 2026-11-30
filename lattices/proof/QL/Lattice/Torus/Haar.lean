/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Torus.Periodic
public import QL.Lattice.Euclid.Volume.Fundamental
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.Floor

/-! # The Haar probability measure of the torus; uniform points of fundamental domains -/

public section

namespace QL.Euclid

open Module MeasureTheory ProbabilityTheory Real Set
open scoped Pointwise

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {L : Submodule ℤ V}
  [DiscreteTopology L] [IsZLattice ℝ L] [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {f : V → ℝ} {F : Set V}

private theorem haar_spec : IsProbabilityMeasure (haar L) ∧ (haar L).IsAddLeftInvariant :=
  Classical.epsilon_spec (p := fun ν : Measure (Torus L) => IsProbabilityMeasure ν ∧ ν.IsAddLeftInvariant)
    ⟨Measure.addHaarMeasure ⊤, ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩, inferInstance⟩

private theorem eq_addHaarMeasure (ν : Measure (Torus L)) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant] :
    ν = Measure.addHaarMeasure ⊤ := by
  rw [Measure.addHaarMeasure_unique ν ⊤, TopologicalSpace.PositiveCompacts.coe_top, measure_univ, one_smul]

instance : IsProbabilityMeasure (haar L) := haar_spec.1

instance : (haar L).IsAddHaarMeasure := by
  have := (haar_spec (L := L)).2
  rw [eq_addHaarMeasure (haar L)]
  infer_instance

theorem eq_haar (ν : Measure (Torus L)) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant] : ν = haar L :=
  (eq_addHaarMeasure ν).trans (eq_addHaarMeasure _).symm

theorem isProbabilityMeasure_cond (hF : IsAddFundamentalDomain L F volume) :
    IsProbabilityMeasure (volume[|F]) :=
  cond_isProbabilityMeasure_of_finite (by simpa [volume_eq_covol hF] using IsDiscreteLattice.covol_pos L)
    (by simp [volume_eq_covol hF])

/-- A vector that is uniformly distributed in a fundamental domain is uniform modulo `L`. -/
theorem map_pr_cond (hF : IsAddFundamentalDomain L F volume) : (volume[|F]).map (pr L) = haar L := by
  have := isProbabilityMeasure_cond hF
  have : ((volume[|F]).map (pr L)).IsAddLeftInvariant := ⟨fun g => by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective g
    ext S hS
    have hS' := measurable_const_add (pr L y) hS
    have shifted : IsAddFundamentalDomain L ((fun x => -y + x) ⁻¹' F) volume :=
      hF.preimage_of_equiv (measurePreserving_add_left volume (-y)).quasiMeasurePreserving Function.bijective_id
        fun g x => add_left_comm (-y) g x
    rw [Measure.map_apply (measurable_const_add _) hS, Measure.map_apply measurable_pr hS',
      Measure.map_apply measurable_pr hS, ProbabilityTheory.cond, Measure.smul_apply, Measure.smul_apply,
      Measure.restrict_apply (measurable_pr hS'), Measure.restrict_apply (measurable_pr hS),
      hF.measure_set_eq shifted (measurable_pr hS) fun g => Set.ext fun x =>
          iff_of_eq (congrArg (· ∈ S) (pr_mem_add g.2 x)), ← measure_preimage_add volume y (pr L ⁻¹' S ∩ _)]
    congr 2
    ext x
    simp⟩
  exact eq_haar _

/-- The image of a set `A` on the torus has measure at most `vol(A) / det L`. -/
theorem haar_image_le {A : Set V} (hA : MeasurableSet A) :
    MeasurableSet (pr L '' A) ∧ haar L (pr L '' A) ≤ (ENNReal.ofReal (covolume L))⁻¹ * volume A := by
  have saturate : pr L ⁻¹' (pr L '' A) = ⋃ g : L, g +ᵥ A := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion, mem_vadd_set]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨⟨-a + x, QuotientAddGroup.eq.1 h⟩, a, ha, by change -a + x + a = x; abel⟩,
      fun ⟨g, a, ha, e⟩ => ⟨a, ha, e ▸ (pr_mem_add g.2 a).symm⟩⟩
  have hB : MeasurableSet (pr L '' A) := measurableSet_quotient.2 (by
    change MeasurableSet (pr L ⁻¹' (pr L '' A))
    exact saturate ▸ .iUnion fun g => hA.const_vadd g)
  obtain ⟨F, hFm, -, hF⟩ := exists_isAddFundamentalDomain L
  refine ⟨hB, ?_⟩
  rw [← map_pr_cond hF, Measure.map_apply measurable_pr hB, cond_apply hFm, volume_eq_covol hF, saturate,
    hF.measure_eq_tsum A, inter_iUnion]
  gcongr
  simpa only [inter_comm F] using measure_iUnion_le _

/-! ## The parallelepiped of a basis -/

variable {ι : Type} [Fintype ι] (b : Basis ι ℝ V)

/-- The coordinates of a uniform point of the parallelepiped of a basis are independent and uniform in `[0, 1)`. -/
theorem map_equivFun_cond :
    (volume[|ZSpan.fundamentalDomain b]).map b.equivFun = volume.restrict (univ.pi fun _ => Ico (0 : ℝ) 1) := by
  have hm : Measurable b.equivFun := b.equivFunL.continuous.measurable
  have hC : MeasurableSet (univ.pi fun _ : ι => Ico (0 : ℝ) 1) := .univ_pi fun _ => measurableSet_Ico
  have cube : ZSpan.fundamentalDomain b = b.equivFun ⁻¹' univ.pi fun _ => Ico (0 : ℝ) 1 := by
    ext
    simp [ZSpan.mem_fundamentalDomain]
  have : (volume.map b.equivFun).IsAddHaarMeasure := b.equivFunL.isAddHaarMeasure_map _
  have h0 := ZSpan.measure_fundamentalDomain_ne_zero b (μ := volume)
  rw [cube, ← Measure.map_apply hm hC] at h0
  rw [ProbabilityTheory.cond, cube, ← Measure.map_apply hm hC, Measure.map_smul _ hm.aemeasurable,
    ← Measure.restrict_map hm hC]
  rw [Measure.isAddLeftInvariant_eq_smul (volume.map b.equivFun) volume] at h0 ⊢
  simp only [Measure.smul_apply, volume_pi_Ico, Measure.restrict_smul, sub_zero, ENNReal.ofReal_one,
    Finset.prod_const_one, ENNReal.smul_one] at h0 ⊢
  rw [ENNReal.smul_def, smul_smul, ENNReal.inv_mul_cancel h0 ENNReal.coe_ne_top, one_smul]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem periodic_fract : Periodic (.span ℤ (range b)) (ZSpan.fract b) := fun _ hv y => ZSpan.fract_add_ZSpan b y hv

theorem measurable_fract_zspan : Measurable (ZSpan.fract b) := by
  have coords : ZSpan.fract b = fun x => ∑ i, Int.fract (b.repr x i) • b i := by
    ext1 x
    simpa [ZSpan.repr_fract_apply] using (b.sum_repr (ZSpan.fract b x)).symm
  exact coords ▸ Finset.measurable_sum _ fun i _ =>
    (measurable_fract.comp (b.coord i).continuous_of_finiteDimensional.measurable).smul_const _

/-- The representative in the parallelepiped of a uniform class is uniform. -/
theorem haar_map_fract :
    (haar (.span ℤ (range b))).map (fun t => ZSpan.fract b t.out) = volume[|ZSpan.fundamentalDomain b] := by
  rw [← map_pr_cond (ZSpan.isAddFundamentalDomain b volume),
    Measure.map_map ((periodic_fract b).measurable_out (measurable_fract_zspan b)) measurable_pr]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_cond_mem (ZSpan.fundamentalDomain_measurableSet b)] with x hx
  exact ((periodic_fract b).out x).trans (ZSpan.fract_eq_self.2 hx)

end QL.Euclid

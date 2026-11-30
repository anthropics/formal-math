/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import QL.Prob.Pmf.ToMeasure
public import Mathlib.Probability.CDF

/-! # The unit interval as a probability space: parts of equal length, coins, distribution functions -/

public section

namespace MeasureTheory

open Set
open scoped ENNReal

instance : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩

instance : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := ⟨by simp⟩

variable {N : ℕ} {B : Set ℝ}

/-- The map `u ↦ (y + u) / N` carries `[0, 1)` to the `y`-th part. -/
private theorem map_restrict_Ico_apply (hN : 0 < N) (hB : MeasurableSet B) (y : ℕ) :
    (volume.restrict (Ico (0 : ℝ) 1)).map (fun u : ℝ => (y + u) / N) B =
      N * volume.restrict (Ico (y / N : ℝ) ((y + 1) / N)) B := by
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have preimage : (fun u : ℝ => (y + u) / N) ⁻¹' B ∩ Ico 0 1 =
      ((y : ℝ) + ·) ⁻¹' ((· * (N : ℝ)⁻¹) ⁻¹' (B ∩ Ico (y / N : ℝ) ((y + 1) / N))) := by
    ext u
    simp [← div_eq_mul_inv, div_le_div_iff_of_pos_right N_pos, div_lt_div_iff_of_pos_right N_pos]
  rw [Measure.map_apply (by fun_prop) hB, Measure.restrict_apply (hB.preimage (by fun_prop)), preimage,
    measure_preimage_add, Real.volume_preimage_mul_right (inv_pos.2 N_pos).ne', inv_inv, abs_of_pos N_pos,
    ENNReal.ofReal_natCast, Measure.restrict_apply hB]

/-- The first `n` parts make up `[0, n / N)`. -/
theorem sum_restrict_Ico (N n : ℕ) :
    ∑ y ∈ Finset.range n, volume.restrict (Ico (y / N : ℝ) ((y + 1) / N)) = volume.restrict (Ico 0 (n / N : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← Measure.restrict_union Ico_disjoint_Ico_same measurableSet_Ico,
      Ico_union_Ico_eq_Ico (by positivity) (by gcongr; simp), Nat.cast_succ]

/-- A uniform part and a uniform point of that part give a uniform point of `[0, 1)`. -/
theorem sum_map_Ico (hN : 0 < N) :
    ∑ y ∈ Finset.range N, (volume.restrict (Ico (0 : ℝ) 1)).map (fun u : ℝ => (y + u) / N) =
      (N : ℝ≥0∞) • volume.restrict (Ico (0 : ℝ) 1) := by
  have N_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  ext B hB
  simp only [Measure.finsetSum_apply, map_restrict_Ico_apply hN hB, ← Finset.mul_sum]
  rw [← Measure.finsetSum_apply, sum_restrict_Ico, div_self N_ne, Measure.smul_apply, smul_eq_mul]

/-- A uniform integer vector below `N` and a uniform point of the cube give a uniform point of the cube. -/
theorem pi_Ico_eq_sum_map {m : ℕ} (hN : 0 < N) :
    (Measure.pi fun _ : Fin m => volume.restrict (Ico (0 : ℝ) 1)) = ((N : ℝ≥0∞) ^ m)⁻¹ • ∑ A : Fin m → Fin N,
      (Measure.pi fun _ => volume.restrict (Ico (0 : ℝ) 1)).map fun ω i => (((A i : ℕ) + ω i) / N : ℝ) := by
  set part := fun a : ℕ => (volume.restrict (Ico (0 : ℝ) 1)).map fun ω : ℝ => (a + ω) / N
  have parts (s : Set ℝ) : ∑ a : Fin N, part a s = N * volume.restrict (Ico (0 : ℝ) 1) s := by
    rw [Fin.sum_univ_eq_sum_range fun a => part a s, ← Measure.finsetSum_apply, sum_map_Ico hN, Measure.smul_apply,
      smul_eq_mul]
  refine Measure.pi_eq fun s _ => ?_
  have box (A : Fin m → Fin N) : ((Measure.pi fun _ => volume.restrict (Ico (0 : ℝ) 1)).map
      fun (ω : Fin m → ℝ) i => (((A i : ℕ) + ω i) / N : ℝ)) (univ.pi s) = ∏ i, part (A i) (s i) := by
    rw [Measure.pi_map_pi (f := fun i (ω : ℝ) => ((A i : ℕ) + ω) / N) fun _ => by fun_prop, Measure.pi_pi]
  simp only [Measure.smul_apply, Measure.finsetSum_apply, box]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum _ fun i (a : Fin N) => part a (s i)]
  simp only [parts, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [ENNReal.inv_mul_cancel_left (by simp [hN.ne']) (by finiteness)]

end MeasureTheory

open MeasureTheory Set in
/-- A coin shows `true` if a uniform number in `[0, 1]` is less than the probability of `true`. -/
theorem PMF.measurePreserving_toss (μ : PMF Bool) :
    MeasurePreserving (fun u : ℝ => decide (u < μ.real true)) (volume.restrict (Icc 0 1)) μ.toMeasure := by
  have heads : (fun u : ℝ => decide (u < μ.real true)) ⁻¹' {true} = Iio (μ.real true) := by ext; simp
  have meas : Measurable fun u : ℝ => decide (u < μ.real true) := measurable_to_bool (heads ▸ measurableSet_Iio)
  have cell : Iio (μ.real true) ∩ Icc 0 1 = Ico 0 (μ.real true) :=
    Set.ext fun u => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans (μ.real_le_one true)⟩⟩
  refine ⟨meas, ?_⟩
  rw [← Measure.toPMF_toMeasure (Measure.map ..), toMeasure_inj]
  refine ext_bool ?_
  rw [← real_toMeasure _ (.singleton _), Measure.toPMF_toMeasure, map_measureReal_apply meas (.singleton _), heads,
    measureReal_restrict_apply measurableSet_Iio, cell]
  simp [μ.real_nonneg]

open MeasureTheory Set in
/-- The value of a continuous, strictly increasing distribution function at a sample is uniform. -/
theorem ProbabilityTheory.measurePreserving_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ] (cont : Continuous (cdf μ))
    (mono : StrictMono (cdf μ)) : MeasurePreserving (cdf μ) μ (volume.restrict (Ico 0 1)) := by
  refine ⟨cont.measurable, Measure.ext_of_Iic _ _ fun a => ?_⟩
  rw [Measure.map_apply cont.measurable measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases le_or_gt a 0 with h₀ | h₀
  · have pos x : a < cdf μ x := (h₀.trans (cdf_nonneg ..)).trans_lt (mono (sub_one_lt x))
    rw [eq_empty_of_forall_notMem (s := cdf μ ⁻¹' Iic a) fun x => (pos x).not_ge, measure_empty,
      measure_mono_null (t := Icc 0 a) (fun _ h => ⟨h.2.1, h.1⟩) (by simpa)]
  rcases le_or_gt 1 a with h₁ | h₁
  · rw [eq_univ_of_forall (s := cdf μ ⁻¹' Iic a) fun x => (cdf_le_one ..).trans h₁,
      inter_eq_right.2 fun _ h => h.2.le.trans h₁]
    simp
  obtain ⟨u, hu⟩ := ((tendsto_cdf_atBot μ).eventually_lt_const h₀).exists
  obtain ⟨v, hv⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt h₁).exists
  obtain ⟨x, rfl⟩ := intermediate_value_univ u v cont ⟨hu.le, hv.le⟩
  rw [show cdf μ ⁻¹' Iic (cdf μ x) = Iic x from Set.ext fun _ => mono.le_iff_le,
    show Iic (cdf μ x) ∩ Ico 0 1 = Icc 0 (cdf μ x) by grind, Real.volume_Icc, sub_zero, ofReal_cdf]

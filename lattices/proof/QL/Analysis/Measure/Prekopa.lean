/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Layercake
import QL.Analysis.Measure.Pi
public import QL.Tactic.Small

/-! # The Prékopa–Leindler inequality -/

public section

namespace QL

open MeasureTheory Set Filter Topology
open scoped Pointwise ENNReal

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Brunn–Minkowski inequality on the line, for compact sets. -/
private theorem brunnMinkowski_compact {K L C : Set ℝ} (hK : IsCompact K) (hL : IsCompact L)
    (hK0 : K.Nonempty) (hL0 : L.Nonempty) (h : ∀ x ∈ K, ∀ y ∈ L, x + y ∈ C) : volume K + volume L ≤ volume C := by
  obtain ⟨k, hk, hk'⟩ := hK.exists_isGreatest hK0
  obtain ⟨l, hl, hl'⟩ := hL.exists_isLeast hL0
  rw [← measure_preimage_add_right volume (-l) K, ← measure_preimage_add_right volume (-k) L,
    ← measure_union₀ (hL.measurableSet.preimage (by fun_prop)).nullMeasurableSet]
  · refine measure_mono ?_
    rintro z (hz | hz)
    · simpa using h _ hz _ hl
    · simpa using h _ hk _ hz
  · refine measure_mono_null (fun z hz => ?_) (measure_singleton (k + l))
    have left := hk' hz.1
    have right := hl' hz.2
    simp only [mem_singleton_iff] at *
    linarith

/-- The Brunn–Minkowski inequality on the line, by inner regularity. -/
private theorem brunnMinkowski {A B C : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) (h : ∀ x ∈ A, ∀ y ∈ B, x + y ∈ C) : volume A + volume B ≤ volume C := by
  obtain ⟨x, hx⟩ := hA0
  obtain ⟨y, hy⟩ := hB0
  rw [hA.measure_eq_iSup_isCompact, hB.measure_eq_iSup_isCompact]
  simp only [iSup_and', iSup_subtype']
  have : Nonempty {K : Set ℝ // K ⊆ A ∧ IsCompact K} := ⟨⟨∅, by simp⟩⟩
  have : Nonempty {K : Set ℝ // K ⊆ B ∧ IsCompact K} := ⟨⟨∅, by simp⟩⟩
  refine ENNReal.iSup_add_iSup_le fun K L => ?_
  refine le_trans ?_ (brunnMinkowski_compact (K.2.2.insert x) (L.2.2.insert y) (by simp) (by simp) fun u hu v hv =>
    h u (insert_subset hx K.2.1 hu) v (insert_subset hy L.2.1 hv))
  gcongr <;> exact subset_insert _ _

private theorem brunnMinkowski_smul {A B C : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hA0 : A.Nonempty)
    (hB0 : B.Nonempty) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) :
    ENNReal.ofReal a * volume A + ENNReal.ofReal b * volume B ≤ volume C := by
  have := brunnMinkowski (C := C) (hA.const_smul₀ a) (hB.const_smul₀ b) hA0.smul_set hB0.smul_set (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact h x hx y hy)
  simpa [Measure.addHaar_smul, abs_of_pos, ha, hb] using this

/-- The layer-cake formula, below the level 1. -/
private theorem layer {u : ℝ → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x, min (u x) 1 = ∫⁻ t in Ioi 0, volume {x | ENNReal.ofReal t < min (u x) 1} := by
  have hne (x) : min (u x) 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have cake := lintegral_eq_lintegral_meas_lt volume (f := fun x => (min (u x) 1).toReal)
    (.of_forall fun _ => ENNReal.toReal_nonneg) (by fun_prop)
  simp only [ENNReal.ofReal_toReal (hne _)] at cake
  rw [cake]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) (hne _)]

private theorem amgm (x y : ℝ≥0∞) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    x ^ a * y ^ b ≤ ENNReal.ofReal a * x + ENNReal.ofReal b * y := by
  simpa [← ENNReal.rpow_mul, ha.ne', hb.ne', ENNReal.ofReal_inv_of_pos, ha, hb, div_eq_mul_inv, mul_comm] using
    ENNReal.young_inequality (x ^ a) (y ^ b) (Real.HolderConjugate.inv_inv ha hb hab)

/-- Dimension one, functions with supremum 1. -/
private theorem line_normalized {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) {f g h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf1 : ⨆ x, f x = 1) (hg1 : ⨆ x, g x = 1) (H : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    (∫⁻ x, f x) ^ a * (∫⁻ x, g x) ^ b ≤ ∫⁻ x, h x := by
  have ef (x) : f x = min (f x) 1 := (min_eq_left (hf1 ▸ le_iSup f x)).symm
  have eg (x) : g x = min (g x) 1 := (min_eq_left (hg1 ▸ le_iSup g x)).symm
  have hm {u : ℝ → ℝ≥0∞} : Measurable fun t : ℝ => volume {x | ENNReal.ofReal t < min (u x) 1} :=
    Antitone.measurable fun s t hst => measure_mono fun x hx => (ENNReal.ofReal_le_ofReal hst).trans_lt hx
  refine (amgm _ _ ha hb hab).trans (le_trans ?_ (lintegral_mono fun x => min_le_left (h x) 1))
  rw [lintegral_congr ef, lintegral_congr eg, layer hf, layer hg, layer hh, ← lintegral_const_mul _ hm,
    ← lintegral_const_mul _ hm, ← lintegral_add_left (hm.const_mul _)]
  refine setLIntegral_mono hm fun t ht => ?_
  by_cases h1 : ENNReal.ofReal t < 1
  · refine brunnMinkowski_smul (measurableSet_lt measurable_const (by fun_prop))
      (measurableSet_lt measurable_const (by fun_prop)) ?_ ?_ ha hb
      fun x hx y hy => lt_min (lt_of_lt_of_le ?_ (H x y)) h1
    · simpa only [← ef, Set.Nonempty, mem_ofPred_eq, ← lt_iSup_iff, hf1]
    · simpa only [← eg, Set.Nonempty, mem_ofPred_eq, ← lt_iSup_iff, hg1]
    · have h0 : ENNReal.ofReal t ≠ 0 := by simpa using ht
      rw [← ENNReal.rpow_one (ENNReal.ofReal t), ← hab, ENNReal.rpow_add _ _ h0 ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_mul (ENNReal.rpow_lt_rpow (lt_min_iff.1 hx).1 ha)
        (ENNReal.rpow_lt_rpow (lt_min_iff.1 hy).1 hb)
  · simp [h1]

/-- Dimension one, bounded functions. -/
private theorem line_bounded {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) {f g h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf1 : ⨆ x, f x ≠ ⊤) (hg1 : ⨆ x, g x ≠ ⊤) (H : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    (∫⁻ x, f x) ^ a * (∫⁻ x, g x) ^ b ≤ ∫⁻ x, h x := by
  by_cases hf0 : ⨆ x, f x = 0
  · simp [ENNReal.iSup_eq_zero.1 hf0, ha]
  by_cases hg0 : ⨆ x, g x = 0
  · simp [ENNReal.iSup_eq_zero.1 hg0, hb]
  set F := ⨆ x, f x
  set G := ⨆ x, g x
  have scaled := line_normalized ha hb hab
    (f := fun x => F⁻¹ * f x) (g := fun x => G⁻¹ * g x) (h := fun x => F⁻¹ ^ a * G⁻¹ ^ b * h x)
    (by fun_prop) (by fun_prop) (by fun_prop) (by rw [← ENNReal.mul_iSup, ENNReal.inv_mul_cancel hf0 hf1])
    (by rw [← ENNReal.mul_iSup, ENNReal.inv_mul_cancel hg0 hg1]) fun x y => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le, mul_mul_mul_comm]
      gcongr; exact H x y
  rw [lintegral_const_mul _ hf, lintegral_const_mul _ hg, lintegral_const_mul _ hh,
    ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le, mul_mul_mul_comm] at scaled
  refine (ENNReal.mul_le_mul_iff_right ?_ ?_).1 scaled
  · simp [hf1, hg1, ha, hb, ha.not_gt, hb.not_gt]
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha.le (by simpa))
      (ENNReal.rpow_ne_top_of_nonneg hb.le (by simpa))

/-- The Prékopa–Leindler inequality for the measure `μ`. -/
private def PrekopaLeindler {E : Type} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] (μ : Measure E) (a b : ℝ) :
    Prop :=
  ∀ f g h : E → ℝ≥0∞, Measurable f → Measurable g → Measurable h → (∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) →
    (∫⁻ x, f x ∂μ) ^ a * (∫⁻ x, g x ∂μ) ^ b ≤ ∫⁻ x, h x ∂μ

/-- A bound for `(∫ f)^a (∫ g)^b` follows from the same bound for the truncated functions. -/
theorem lintegral_rpow_mul_le_of_min {α : Type} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {c : ℝ≥0∞}
    (h : ∀ n : ℕ, (∫⁻ x, min (f x) n ∂μ) ^ a * (∫⁻ x, min (g x) n ∂μ) ^ b ≤ c) :
    (∫⁻ x, f x ∂μ) ^ a * (∫⁻ x, g x ∂μ) ^ b ≤ c := by
  have lim {u : α → ℝ≥0∞} (hu : Measurable u) :
      Tendsto (fun n : ℕ => ∫⁻ x, min (u x) n ∂μ) atTop (𝓝 (∫⁻ x, u x ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => by fun_prop)
      (.of_forall fun x m n hmn => min_le_min_left _ (by exact_mod_cast hmn)) (.of_forall fun x => ?_)
    simpa using (tendsto_const_nhds (x := u x)).min ENNReal.tendsto_nat_nhds_top
  by_cases hf0 : ∫⁻ x, f x ∂μ = 0
  · simp [hf0, ha]
  by_cases hg0 : ∫⁻ x, g x ∂μ = 0
  · simp [hg0, hb]
  exact le_of_tendsto' (ENNReal.Tendsto.mul ((lim hf).ennrpow_const a) (.inl (by simp [hf0, ha.not_gt]))
    ((lim hg).ennrpow_const b) (.inl (by simp [hg0, hb.not_gt]))) h

/-- Dimension one, by truncation. -/
private theorem prekopaLeindler_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    PrekopaLeindler (volume : Measure ℝ) a b := by
  intro f g h hf hg hh H
  have bd (u : ℝ → ℝ≥0∞) (n : ℕ) : ⨆ x, min (u x) n ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (iSup_le fun _ => min_le_right _ _)
  refine lintegral_rpow_mul_le_of_min hf hg ha hb fun n => ?_
  refine line_bounded ha hb hab (by fun_prop) (by fun_prop) hh (bd f n) (bd g n) fun x y => le_trans ?_ (H x y)
  gcongr <;> exact min_le_left _ _

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] [AddCommGroup F] [Module ℝ F]
  [MeasurableSpace F] {μ : Measure E} {ν : Measure F} {a b : ℝ}

private theorem PrekopaLeindler.map (h : PrekopaLeindler μ a b) {φ : E → F} (hφ : MeasurePreserving φ μ ν)
    (hl : ∀ x y, φ (a • x + b • y) = a • φ x + b • φ y) : PrekopaLeindler ν a b := fun f g k hf hg hk H => by
  rw [← hφ.lintegral_comp hf, ← hφ.lintegral_comp hg, ← hφ.lintegral_comp hk]
  exact h _ _ _ (hf.comp hφ.measurable) (hg.comp hφ.measurable) (hk.comp hφ.measurable) fun x y => by
    simpa [hl] using H _ _

private theorem PrekopaLeindler.prod [SFinite ν] (h : PrekopaLeindler μ a b) (h' : PrekopaLeindler ν a b) :
    PrekopaLeindler (μ.prod ν) a b := fun f g k hf hg hk H => by
  rw [lintegral_prod _ hf.aemeasurable, lintegral_prod _ hg.aemeasurable, lintegral_prod _ hk.aemeasurable]
  exact h _ _ _ hf.lintegral_prod_right' hg.lintegral_prod_right' hk.lintegral_prod_right' fun x y =>
    h' _ _ _ (by fun_prop) (by fun_prop) (by fun_prop) fun z w => H (x, z) (y, w)

end

private theorem prekopaLeindler_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (n : ℕ) :
    PrekopaLeindler (volume : Measure (Fin n → ℝ)) a b :=
  Measure.pi_induction (P := fun _ μ => PrekopaLeindler μ a b) (fun f g h _ _ _ H => by simpa using H 0 0)
    (fun _ _ _ _ _ he ih => ((prekopaLeindler_real ha hb hab).prod ih).map he (by simp)) n

private theorem prekopaLeindler_volume {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    PrekopaLeindler (volume : Measure V) a b :=
  ((prekopaLeindler_pi ha hb hab _).map (PiLp.volume_preserving_toLp _) (by simp)).map
    (stdOrthonormalBasis ℝ V).measurePreserving_repr_symm (by simp)

/-- The Prékopa–Leindler inequality. It asks no measurability of `f` and `g`, and of `h` only up to a null set. -/
theorem prekopa_leindler {f g h : V → ℝ≥0∞} (hh : AEMeasurable h) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (combo : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    (∫⁻ x, f x) ^ a * (∫⁻ x, g x) ^ b ≤ ∫⁻ x, h x := by
  classical
  obtain ⟨f', f_meas, f_le, f_eq⟩ := exists_measurable_le_lintegral_eq volume f
  obtain ⟨g', g_meas, g_le, g_eq⟩ := exists_measurable_le_lintegral_eq volume g
  obtain ⟨N, bad, N_meas, null⟩ := exists_measurable_superset_of_null (ae_iff.1 hh.ae_eq_mk)
  have agree {x : V} (hx : x ∉ N) : N.piecewise ⊤ (hh.mk h) x = h x := by
    rw [piecewise_eq_of_notMem _ _ _ hx]
    exact (not_not.1 fun ne => hx (bad ne)).symm
  have le_version (x : V) : h x ≤ N.piecewise ⊤ (hh.mk h) x := by
    by_cases hx : x ∈ N
    · simp [hx]
    · exact (agree hx).ge
  calc (∫⁻ x, f x) ^ a * (∫⁻ x, g x) ^ b = (∫⁻ x, f' x) ^ a * (∫⁻ x, g' x) ^ b := by rw [f_eq, g_eq]
    _ ≤ ∫⁻ x, N.piecewise ⊤ (hh.mk h) x :=
        prekopaLeindler_volume ha hb hab _ _ _ f_meas g_meas (.piecewise N_meas measurable_const hh.measurable_mk)
          fun x y => le_trans (by gcongr; exacts [f_le x, g_le y]) ((combo x y).trans (le_version _))
    _ = ∫⁻ x, h x := lintegral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 null).mono fun _ => agree)

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Haar.SL
public import QLStatement.Base.Math.Measure

/-! # The cone measure, a left and right Haar measure of `SL_n(ℝ)`; polar coordinates -/

public section

namespace QL.Haar

open MeasureTheory Matrix
open scoped ENNReal

variable {n : ℕ}

/-- `A / det(A)^(1/n)` -/
@[expose] noncomputable def normalize (A : Matrix (Fin n) (Fin n) ℝ) : SL n := toSL ((A.det ^ (n : ℝ)⁻¹)⁻¹ • A)

/-- The cone measure on `SL_n(ℝ)`. -/
@[expose] noncomputable def coneMeasure (n : ℕ) : Measure (SL n) :=
  ((lebesgue n).restrict {A | A.det ∈ Set.Ioc 0 1}).map normalize

theorem measurable_normalize : Measurable (normalize : _ → SL n) :=
  measurable_toSL.comp (((measurable_det measurable_id).pow_const _).inv.smul measurable_id)

theorem coe_normalize {A : Matrix (Fin n) (Fin n) ℝ} (hA : 0 < A.det) :
    (normalize A).1 = (A.det ^ (n : ℝ)⁻¹)⁻¹ • A := by
  refine coe_toSL ?_
  rcases n with _ | n
  · exact det_isEmpty
  · rw [det_smul, Fintype.card_fin, inv_pow, Real.rpow_inv_natCast_pow hA.le n.succ_ne_zero, inv_mul_cancel₀ hA.ne']

theorem normalize_smul {A : Matrix (Fin n) (Fin n) ℝ} (hn : n ≠ 0) (hA : 0 < A.det) {r : ℝ} (hr : 0 < r) :
    normalize (r • A) = normalize A := Subtype.ext <| by
  rw [coe_normalize hA, coe_normalize (by rw [det_smul]; positivity), det_smul, Fintype.card_fin,
    Real.mul_rpow (by positivity) hA.le, Real.pow_rpow_inv_natCast hr.le hn, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ hr.ne', one_mul]

theorem normalize_mul {A B : Matrix (Fin n) (Fin n) ℝ} (hA : 0 < A.det) (hB : 0 < B.det) :
    normalize (A * B) = normalize A * normalize B := Subtype.ext <| by
  rw [SpecialLinearGroup.coe_mul, coe_normalize hA, coe_normalize hB, coe_normalize (by rw [det_mul]; positivity),
    det_mul, Real.mul_rpow hA.le hB.le, smul_mul_smul_comm, mul_inv]

theorem normalize_coe (B : SL n) : normalize B.1 = B := Subtype.ext <| by
  rw [coe_normalize (by simp), B.2]
  simp

theorem coneMeasure_eq_lebesgue {S : Set (SL n)} (hS : MeasurableSet S) :
    coneMeasure n S = lebesgue n (normalize ⁻¹' S ∩ {A | A.det ∈ Set.Ioc 0 1}) := by
  rw [coneMeasure, Measure.map_apply measurable_normalize hS, Measure.restrict_apply (measurable_normalize hS)]

theorem coneMeasure_apply {S : Set (SL n)} (hS : MeasurableSet S) : coneMeasure n S = lebesgue n (cone S) := by
  rw [coneMeasure_eq_lebesgue hS]
  have h1 : normalize ⁻¹' S ∩ {A | A.det ∈ Set.Ioc 0 1} ⊆ cone S := fun A ⟨hA, h0, h1⟩ =>
    ⟨A.det ^ (n : ℝ)⁻¹, ⟨by positivity, Real.rpow_le_one h0.le h1 (by positivity)⟩, _, hA, by
      rw [coe_normalize h0, smul_inv_smul₀ (by positivity)]⟩
  rcases n with _ | n
  · refine congrArg _ (h1.antisymm ?_)
    rintro A ⟨u, -, B, hB, -⟩
    exact ⟨by rwa [Set.mem_preimage, Subsingleton.elim (normalize A) B], by simp⟩
  · refine (measure_mono h1).antisymm (measure_mono_ae ?_)
    filter_upwards [(lebesgue (n + 1)).ae_ne 0]
    rintro _ h0 ⟨u, ⟨hu0, hu1⟩, B, hB, rfl⟩
    have hu : 0 < u := hu0.lt_of_ne' fun e => h0 (by rw [e, zero_smul])
    have hd : (u • B.1).det = u ^ (n + 1) := by rw [det_smul, B.2, Fintype.card_fin, mul_one]
    have hn : normalize (u • B.1) = B := by rw [normalize_smul n.succ_ne_zero (by simp) hu, normalize_coe]
    exact ⟨by rwa [Set.mem_preimage, hn], by rw [Set.mem_ofPred_eq, hd]; exact ⟨by positivity, pow_le_one₀ hu0 hu1⟩⟩

/-- The cone over `S`, cut at determinant `t`. -/
theorem lebesgue_cone (hn : n ≠ 0) {S : Set (SL n)} (hS : MeasurableSet S) {t : ℝ} (ht : 0 < t) :
    lebesgue n (normalize ⁻¹' S ∩ {A | A.det ∈ Set.Ioc 0 t}) = .ofReal (t ^ n) * coneMeasure n S := by
  have hs : 0 < t⁻¹ ^ (n : ℝ)⁻¹ := by positivity
  have e := Real.rpow_inv_natCast_pow (inv_pos.2 ht).le hn
  have h := Measure.addHaar_preimage_smul (volume : Measure (Fin n → Fin n → ℝ)) hs.ne'
    (normalize ⁻¹' S ∩ {A : Matrix (Fin n) (Fin n) ℝ | A.det ∈ Set.Ioc 0 1})
  rw [Module.finrank_pi_fintype, Finset.sum_const, Module.finrank_fin_fun, Finset.card_fin, smul_eq_mul, pow_mul, e,
    inv_pow, inv_inv, abs_of_pos (by positivity)] at h
  rw [coneMeasure_eq_lebesgue hS]
  refine (congrArg _ (Set.ext fun A => ?_)).trans h
  change normalize A ∈ S ∧ A.det ∈ Set.Ioc 0 t ↔
    normalize (t⁻¹ ^ (n : ℝ)⁻¹ • A) ∈ S ∧ det (t⁻¹ ^ (n : ℝ)⁻¹ • A) ∈ Set.Ioc 0 1
  rw [det_smul, Fintype.card_fin, e, Set.mem_Ioc, Set.mem_Ioc, mul_pos_iff_of_pos_left (inv_pos.2 ht),
    inv_mul_le_iff₀ ht, mul_one]
  exact and_congr_left fun h => by rw [normalize_smul hn h.1 hs]

private theorem map_coneMeasure {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hT : MeasurePreserving T (lebesgue n) (lebesgue n)) (hd : ∀ A, (T A).det = A.det) {σ : SL n → SL n}
    (hm : Measurable σ) (hσ : ∀ B, (σ B).1 = T B.1) : (coneMeasure n).map σ = coneMeasure n := by
  ext S hS
  rw [Measure.map_apply hm hS, coneMeasure_eq_lebesgue (hm hS), coneMeasure_eq_lebesgue hS,
    ← hT.measure_preimage ((measurable_normalize hS).inter measurableSet_det_mem_Ioc).nullMeasurableSet]
  congr 1
  ext A
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hd]
  refine and_congr_left fun h => ?_
  rw [show σ (normalize A) = normalize (T A) from Subtype.ext <| by
    rw [hσ, coe_normalize h.1, coe_normalize (hd A ▸ h.1), hd, map_smul]]

private theorem preserving_mul (g : SL n) : MeasurePreserving (· * g.1) (lebesgue n) (lebesgue n) :=
  ⟨by fun_prop, by simp [lebesgue_map_mul_right]⟩

instance : (coneMeasure n).IsMulLeftInvariant := ⟨fun g => map_coneMeasure (T := LinearMap.mulLeft ℝ g.1) (by
    convert preserving_transpose.comp ((preserving_mul g.transpose).comp preserving_transpose) using 1
    ext1 A
    simp [SpecialLinearGroup.transpose])
  (fun A => by simp) (measurable_const_mul g) fun _ => rfl⟩

instance : (coneMeasure n).IsMulRightInvariant :=
  ⟨fun g => map_coneMeasure (T := LinearMap.mulRight ℝ g.1) (preserving_mul g)
    (fun A => by simp) (measurable_mul_const g) fun _ => rfl⟩

/-- The cone over a bounded set is bounded. -/
theorem coneMeasure_lt_top {S : Set (SL n)} (hS : MeasurableSet S) {r : ℝ}
    (h : ∀ B ∈ S, (B.1 : Fin n → Fin n → ℝ) ∈ Metric.closedBall (0 : Fin n → Fin n → ℝ) r) : coneMeasure n S < ∞ := by
  refine (coneMeasure_apply hS).trans_lt ((measure_mono (t := Metric.closedBall (0 : Fin n → Fin n → ℝ) r) ?_).trans_lt
    (measure_closedBall_lt_top (μ := (volume : Measure (Fin n → Fin n → ℝ)))))
  rintro _ ⟨u, hu, B, hB, rfl⟩
  exact (convex_closedBall _ r).smul_mem_of_zero_mem (Metric.mem_closedBall_self (dist_nonneg.trans (h B hB)))
    (h B hB) hu

instance : SigmaFinite (coneMeasure n) := by
  let K (k : ℕ) : Set (Fin n → Fin n → ℝ) := Metric.closedBall 0 k
  refine ⟨⟨⟨fun k => (fun B : SL n => B.1) ⁻¹' K k, fun _ => trivial, fun k => ?_, Set.eq_univ_of_forall fun B => ?_⟩⟩⟩
  · exact coneMeasure_lt_top (measurable_coe (measurableSet_closedBall (α := Fin n → Fin n → ℝ))) fun _ => id
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 ((Metric.iUnion_closedBall_nat (0 : Fin n → Fin n → ℝ)).ge (Set.mem_univ B.1))
    exact Set.mem_iUnion.2 ⟨k, hk⟩

theorem coneMeasure_ne_zero : coneMeasure n ≠ 0 := by
  rw [← Measure.measure_univ_ne_zero, coneMeasure_eq_lebesgue .univ, Set.preimage_univ, Set.univ_inter]
  rcases n with _ | n
  · simpa using isOpen_univ.measure_ne_zero (lebesgue 0) Set.univ_nonempty
  · refine fun h => ((isOpen_Ioo (a := 0) (b := 1)).preimage continuous_id.matrix_det).measure_ne_zero
      (lebesgue (n + 1)) ⟨(1 / 2 : ℝ) • 1, ?_⟩ (measure_mono_null (Set.preimage_mono Set.Ioo_subset_Ioc_self) h)
    simp only [Set.mem_preimage, id, det_smul, det_one, mul_one, Fintype.card_fin]
    exact ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) n.succ_ne_zero⟩

instance : (coneMeasure n).IsHaarMeasure where
  lt_top_of_isCompact K hK := by
    have compact := hK.image (Y := Fin n → Fin n → ℝ) (f := fun B : SL n => B.1) continuous_subtype_val
    obtain ⟨r, hr⟩ := compact.isBounded.subset_closedBall 0
    exact coneMeasure_lt_top hK.measurableSet fun B hB => hr ⟨B, hB, rfl⟩
  open_pos U hU := fun ⟨g, hg⟩ null => coneMeasure_ne_zero (n := n) <| by
    obtain ⟨s, countable, cover⟩ := TopologicalSpace.countable_cover_nhds (f := fun x : SL n => (g * x⁻¹ * ·) ⁻¹' U)
      fun x => (hU.preimage (continuous_const_mul _)).mem_nhds (by simpa)
    rw [← Measure.measure_univ_eq_zero, ← cover, measure_biUnion_null_iff countable]
    exact fun x _ => (measure_preimage_mul _ _ _).trans null

/-! ## Polar coordinates -/

/-- The measure `n τ^(n-1) dτ` on `τ > 0`. -/
@[expose] noncomputable def radial (n : ℕ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity fun τ => .ofReal (n * τ ^ (n - 1))

instance : SFinite (radial n) := by
  unfold radial
  infer_instance

theorem radial_Iic (hn : 1 ≤ n) (t : ℝ) : radial n (Set.Iic t) = .ofReal (max t 0 ^ n) := by
  rw [radial, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Set.inter_comm,
    Set.Ioi_inter_Iic]
  rcases le_total t 0 with h | h
  · simp [Set.Ioc_eq_empty (not_lt.2 h), max_eq_right h, zero_pow (by omega : n ≠ 0)]
  have nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioc 0 t), (0 : ℝ) ≤ n * x ^ (n - 1) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => mul_nonneg n.cast_nonneg (pow_nonneg hx.1.le _)
  rw [max_eq_left h, ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop)) nonneg,
    ← intervalIntegral.integral_of_le h, intervalIntegral.integral_const_mul, integral_pow, Nat.sub_add_cancel hn,
    zero_pow (by omega), Nat.cast_pred hn, sub_add_cancel, sub_zero, mul_div_cancel₀ _ (by positivity)]

theorem lintegral_radial (hn : 1 ≤ n) : ∫⁻ t in Set.Iic 1, .ofReal t ∂radial n = .ofReal (n / (n + 1)) := by
  have next := radial_Iic (Nat.le_add_left 1 n) 1
  rw [radial, withDensity_apply _ measurableSet_Iic, max_eq_left zero_le_one, one_pow] at next
  rw [← mul_one (ENNReal.ofReal _), ← ENNReal.ofReal_one, ← next, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    radial, setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (by fun_prop) measurableSet_Iic]
  refine lintegral_congr_ae (ae_restrict_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) => ?_))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Pi.mul_apply, Nat.add_sub_cancel]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  field

theorem measurable_polar : Measurable fun A : Matrix (Fin n) (Fin n) ℝ => (A.det, normalize A) :=
  .prodMk (measurable_det measurable_id) measurable_normalize

theorem map_polar (hn : 1 ≤ n) :
    (radial n).prod (coneMeasure n) = ((lebesgue n).restrict {A | 0 < A.det}).map fun A => (A.det, normalize A) := by
  have spanning : (radial n).FiniteSpanningSetsIn (Set.range Set.Iic) :=
    ⟨fun k => Set.Iic k, fun k => ⟨_, rfl⟩, fun k => radial_Iic hn k ▸ ENNReal.ofReal_lt_top,
      Set.iUnion_eq_univ_iff.2 fun x => exists_nat_ge x⟩
  refine Measure.prod_eq_generateFrom (D := {s | MeasurableSet s})
    ((borel_eq_generateFrom_Iic ℝ).symm.trans BorelSpace.measurable_eq.symm) MeasurableSpace.generateFrom_measurableSet
    isPiSystem_Iic MeasurableSpace.isPiSystem_measurableSet spanning (coneMeasure n).toFiniteSpanningSetsIn ?_
  rintro _ ⟨t, rfl⟩ S hS
  have sector : (fun A : Matrix (Fin n) (Fin n) ℝ => (A.det, normalize A)) ⁻¹' Set.Iic t ×ˢ S ∩ {A | 0 < A.det} =
      normalize ⁻¹' S ∩ {A | A.det ∈ Set.Ioc 0 t} := by
    ext A
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iic, Set.mem_Ioc]
    tauto
  rw [Measure.map_apply measurable_polar (measurableSet_Iic.prod hS),
    Measure.restrict_apply (measurable_polar (measurableSet_Iic.prod hS)), sector, radial_Iic hn]
  rcases le_or_gt t 0 with h | h
  · simp [Set.Ioc_eq_empty h.not_gt, max_eq_right h, zero_pow (by omega : n ≠ 0)]
  · rw [lebesgue_cone (by omega) hS h, max_eq_left h.le]

/-- Polar coordinates in the cone over `SL_n(ℝ)`. -/
theorem lintegral_cone (hn : 1 ≤ n) {G : ℝ × SL n → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ A in {A | A.det ∈ Set.Ioc 0 1}, G (A.det, normalize A) ∂lebesgue n =
      ∫⁻ t in Set.Iic 1, ∫⁻ g, G (t, g) ∂coneMeasure n ∂radial n := by
  rw [← lintegral_prod _ hG.aemeasurable, ← Measure.restrict_univ (μ := coneMeasure n), Measure.prod_restrict,
    map_polar hn, setLIntegral_map (measurableSet_Iic.prod .univ) hG measurable_polar,
    Measure.restrict_restrict (measurable_polar (measurableSet_Iic.prod .univ))]
  congr 2
  ext A
  simp [and_comm]

end QL.Haar

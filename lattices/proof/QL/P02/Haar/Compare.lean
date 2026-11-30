/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Haar.Lattices
public import QL.P02.Haar.Hom
import QL.P02.Background.Basic
import QL.Num.Logs.Basic
import QL.Prob.Measure.Density
import QL.Lattice.Euclid.Sub.Primitive
public import QL.Prob.Tail.Rare

/-! # Paper 2, Section 13.3: comparison of `𝒲_n` with the Haar measure -/

public section

namespace QL.P02.Rand

open Euclid Module Real Submodule MeasureTheory Matrix End Haar
open scoped ENNReal Matrix.Norms.L2Operator Pointwise

variable {n : ℕ} {μ : Measure (LatticeSpace n)}

/-! ## (13.2): short vectors of Haar-random lattices -/

/-- A map whose inverse stretches by at most `a` shrinks `λ₁` by at most the factor `a`. -/
theorem lam_latM_le {A B : RMat n} {a : ℝ} (hA : A.det ≠ 0) (hB : B.det ≠ 0) (le : ‖A⁻¹‖ ≤ a) :
    successiveMinimum (latM B) 1 ≤ a * successiveMinimum (latM (A * B)) 1 := by
  conv_lhs => rw [← nonsing_inv_mul_cancel_left A B hA.isUnit, latM_mul]
  refine lam_map_le (isFullRankLattice_latM (by simp [hA, hB])).isLattice ?_ ((norm_nonneg _).trans le)
    (fun x _ => by grw [norm_lin_le, le]) 1
  exact LinearMap.ker_eq_bot.2 (lin_injective (det_inv_ne_zero hA).isUnit) ▸ disjoint_bot_right

/-- The same for the dual lattices and `‖A‖ ≤ a`, as `(A Y)^* = A⁻ᵀ Y^*`. -/
theorem lam_dual_latM_le {A B : RMat n} {a : ℝ} (hA : A.det ≠ 0) (hB : B.det ≠ 0) (le : ‖A‖ ≤ a) :
    successiveMinimum (dual (latM B)) 1 ≤ a * successiveMinimum (dual (latM (A * B))) 1 := by
  rw [dual_latM (B := A * B) (by simp [hA, hB]), Matrix.mul_inv_rev, transpose_mul, dual_latM hB]
  refine lam_latM_le (by simpa using hA) (by simpa using hB) ?_
  rwa [transpose_nonsing_inv, nonsing_inv_nonsing_inv _ (by simpa using hA), l2_opNorm_transpose]

theorem lam_lat {Y : Lats n} (h : 0 < Y.1) (j : ℕ) :
    successiveMinimum Y.lat j = Y.1 ^ (n : ℝ)⁻¹ * successiveMinimum (lattice Y.2) j :=
  (lam_smul (isLat_lattice _) _ j).trans (by rw [abs_of_pos (by positivity)])

theorem lam_dual_lat {Y : Lats n} (h : 0 < Y.1) (j : ℕ) :
    successiveMinimum (dual Y.lat) j = Y.1⁻¹ ^ (n : ℝ)⁻¹ * successiveMinimum (dual (lattice Y.2)) j := by
  rw [inv_rpow h.le, ← abs_of_pos (a := _⁻¹) (by positivity), ← lam_smul (isFullRankLattice_lattice _).dual.isLattice,
    ← dual_smul (by positivity)]
  rfl

theorem measurableSet_short (hn : 1 ≤ n) (t : ℝ) :
    MeasurableSet {Y : Lats n | 0 < Y.1 ∧ successiveMinimum Y.lat 1 < t} ∧
    MeasurableSet {Y : Lats n | 0 < Y.1 ∧ successiveMinimum (dual Y.lat) 1 < t} := by
  obtain ⟨ν, hν⟩ := exists_family
  obtain ⟨σ, preserving, dualize⟩ := (hν n hn).exists_dual
  have scaled {f : Lats n → ℝ} {c : ℝ → ℝ} {g : LatticeSpace n → ℝ} (hc : Measurable c) (hg : Measurable g)
      (e : ∀ Y, 0 < Y.1 → f Y = c Y.1 * g Y.2) : MeasurableSet {Y : Lats n | 0 < Y.1 ∧ f Y < t} := by
    rw [show {Y : Lats n | 0 < Y.1 ∧ f Y < t} = {Y | 0 < Y.1} ∩ {Y | c Y.1 * g Y.2 < t} from
      Set.ext fun Y => and_congr_right fun h => e Y h ▸ .rfl]
    exact (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt (by fun_prop) measurable_const)
  have primal := measurable_lam_lattice (k := n) 1
  have dualized : Measurable fun x : LatticeSpace n => successiveMinimum (dual (lattice x)) 1 := by
    simpa only [← dualize] using primal.fun_comp preserving.measurable
  exact ⟨scaled (c := (· ^ (n : ℝ)⁻¹)) (by fun_prop) primal fun _ h => lam_lat h 1,
    scaled (c := (·⁻¹ ^ (n : ℝ)⁻¹)) (by fun_prop) dualized fun _ h => lam_dual_lat h 1⟩

/-- PAPER. P02, after Definition 13.3: the dual of a lattice with the distribution `μ_(W,v)` has the distribution
`μ_(W,1/v)`. -/
theorem mean_comp_dual {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : ∀ k, Measure (LatticeSpace k)} {W : Submodule ℝ E} {v : ℝ}
    (hν : Family ν) (hW : 1 ≤ finrank ℝ W) (hv : 0 < v)
    {F : Submodule ℤ E → ℝ≥0∞} (hF : LatMeas fun _ : Unit => F) :
    Haar.mean ν W v (fun M => F (dual M)) = Haar.mean ν W v⁻¹ F :=
  mean_dual hν hW hv hF

private theorem encard_short_eq {E : Type} [NormedAddCommGroup E] (M : Submodule ℤ E) (t : ℝ) :
    ({y ∈ M | y ≠ 0 ∧ ‖y‖ < t}.encard : ℝ≥0∞) =
      ∑' y : {y // y ∈ M ∧ y ≠ 0}, (Metric.ball (0 : E) t).indicator 1 y.1 := by
  rw [← ENNReal.tsum_set_one, tsum_subtype _ fun _ => (1 : ℝ≥0∞)]
  refine .trans ?_ (tsum_subtype {y | y ∈ M ∧ y ≠ 0} ((Metric.ball (0 : E) t).indicator 1)).symm
  simp only [Set.indicator_indicator]
  exact tsum_congr fun y => congrArg (Set.indicator · _ y) (Set.ext fun _ => by simp [and_assoc])

/-- PAPER. P02, before (13.2): the expected number of nonzero points of norm below `t` of `M ∼ μ_(W,v)`. -/
theorem mean_count_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : ∀ k, Measure (LatticeSpace k)} {W : Submodule ℝ E} {v : ℝ}
    (hν : Family ν) (hW : 2 ≤ finrank ℝ W) (hv : 0 < v) {t : ℝ}
    (ht : 0 < t) : Haar.mean ν W v (fun M => {y ∈ M | y ≠ 0 ∧ ‖y‖ < t}.encard) ≤
      .ofReal ((2 * π * exp 1 / finrank ℝ W) ^ (finrank ℝ W / 2 : ℝ) * t ^ finrank ℝ W / v) := by
  simpa only [encard_short_eq] using mean_count_short_le hν hW hv ht

open Classical in
/-- PAPER. P02 (13.2), for `M ∼ μ_(W,v)`: the short points come in pairs `±x`. -/
theorem mean_lam_lt_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : ∀ k, Measure (LatticeSpace k)} {W : Submodule ℝ E} {v : ℝ}
    (hν : Family ν) (hW : 2 ≤ finrank ℝ W) (hv : 0 < v) {t : ℝ}
    (ht : 0 < t) : Haar.mean ν W v (fun M => if successiveMinimum M 1 < t then 1 else 0) ≤
      .ofReal (1 / 2 * (2 * π * exp 1 / finrank ℝ W) ^ (finrank ℝ W / 2 : ℝ) * t ^ finrank ℝ W / v) := by
  have pairs : Haar.mean ν W v (fun M => if successiveMinimum M 1 < t then 1 else 0) ≤
      .ofReal (1 / 2) * Haar.mean ν W v fun M => {y ∈ M | y ≠ 0 ∧ ‖y‖ < t}.encard := by
    simpa only [encard_short_eq] using mean_short_le_half (by omega) hv t
  grw [pairs, mean_count_le hν hW hv ht, mul_assoc (1 / 2), mul_div_assoc (1 / 2), ENNReal.ofReal_mul one_half_pos.le]

/-- (13.2) for determinant `1`, in `ℝ^n`. -/
theorem measure_short_le (hn : 2 ≤ n) (hμ : IsHaarRandom μ) {r : ℝ} (hr : 0 < r) :
    μ {x | successiveMinimum (lattice x) 1 < r} ≤ .ofReal (1 / 2 * (2 * π * exp 1 / n) ^ (n / 2 : ℝ) * r ^ n) := by
  obtain ⟨m, W, rfl⟩ : ∃ (m : ℕ) (W : Submodule ℝ (Vec (Fin m))), finrank ℝ W = n := ⟨n, ⊤, by simp⟩
  obtain ⟨ν, hν⟩ := exists_family
  obtain rfl := (hν _ (by omega)).unique hμ
  refine le_trans ?_ ((mean_lam_lt_le hν hn one_pos hr).trans_eq (by rw [div_one]))
  rw [← lintegral_indicator_one (measurableSet_lt (measurable_lam_lattice 1) measurable_const)]
  exact lintegral_mono fun x => by simp [Set.indicator, place, ((isLat_lattice _).isometric_map _).lam_eq]

private theorem real_le_of_fibres {ν : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (null : ν (Set.Iic 0) = 0) {p : Lats n → Prop} {q : ℝ → Prop} (hp : MeasurableSet {Y : Lats n | 0 < Y.1 ∧ p Y})
    (hq : ∀ᵐ Y ∂ν.prod μ, q Y.1) {c : ℝ} (hc : 0 ≤ c) (h : ∀ τ, 0 < τ → q τ → μ {x | p (τ, x)} ≤ .ofReal c) :
    (ν.prod μ).real {Y | p Y} ≤ c := by
  have pos : ∀ᵐ τ ∂ν, 0 < τ := by
    simp only [ae_iff, not_lt]
    exact null
  have same : {Y | p Y} =ᵐ[ν.prod μ] {Y : Lats n | 0 < Y.1 ∧ p Y} := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae pos] with Y hY using propext (and_iff_right hY).symm
  refine ENNReal.toReal_le_of_le_ofReal hc ?_
  rw [measure_congr same, Measure.prod_apply hp]
  refine (lintegral_mono_ae (g := fun _ => .ofReal c) ?_).trans (by simp)
  filter_upwards [pos, Measure.ae_ae_of_ae_prod hq] with τ hτ fiber
  exact (measure_mono fun x hx => hx.2).trans (h τ hτ fiber.exists.choose_spec)

/-- (13.2) for lattices in `ℝ^n` that are Haar-random up to scaling with determinant at least `v`. -/
theorem HaarScaled.short_le (hn : 2 ≤ n) {P : Measure (Lats n)} (h : HaarScaled P) {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (large : ∀ᵐ Y ∂P, v ≤ Y.1) :
    P.real {Y | 0 < Y.1 ∧ successiveMinimum Y.lat 1 < t} ≤ 1 / 2 * (2 * π * exp 1 / n) ^ (n / 2 : ℝ) * t ^ n / v := by
  obtain ⟨ν, μ, hν, null, hμ, rfl⟩ := h
  have prob := hμ.isProbability
  refine (measureReal_mono fun Y h => h.2).trans (real_le_of_fibres null (measurableSet_short (by omega) t).1 large
    (by positivity) fun τ hτ le => ?_)
  calc _ ≤ μ {x | successiveMinimum (lattice x) 1 < t / τ ^ (n : ℝ)⁻¹} := measure_mono fun x hx =>
        (lt_div_iff₀' (by positivity)).2 ((lam_lat (Y := (τ, x)) hτ 1).symm.trans_lt hx)
    _ ≤ .ofReal (1 / 2 * (2 * π * exp 1 / n) ^ (n / 2 : ℝ) * (t / τ ^ (n : ℝ)⁻¹) ^ n) :=
        measure_short_le hn hμ (by positivity)
    _ ≤ _ := by
        rw [div_pow, rpow_inv_natCast_pow hτ.le (by omega), mul_div_assoc _ _ v]
        gcongr

/-- PAPER. P02, after Definition 13.3, for `E = ℝ^n` and points of `Lats n`, where `μ_(E,v)` is the image of `μ_n` under
`x ↦ (v, x)`: the map `σ` takes a lattice to its dual, and `μ_(E,v)` to `μ_(E,1/v)`. -/
theorem exists_dual_point {n : ℕ} {μ : Measure (LatticeSpace n)} (hμ : IsHaarRandom μ) :
    ∃ σ : Lats n → Lats n, Measurable σ ∧ (∀ Y, (σ Y).1 = Y.1⁻¹ ∧ (0 < Y.1 → (σ Y).lat = dual Y.lat)) ∧
      ∀ v : ℝ, (μ.map (Prod.mk v)).map σ = μ.map (Prod.mk v⁻¹) := by
  obtain ⟨σ, preserving, dualize⟩ := hμ.exists_dual
  have measurable : Measurable (Prod.map (·⁻¹) σ : Lats n → Lats n) := measurable_inv.prodMap preserving.measurable
  refine ⟨Prod.map (·⁻¹) σ, measurable, fun Y => ⟨rfl, fun hY => ?_⟩, fun v => ?_⟩
  · change (Y.1⁻¹ ^ (n : ℝ)⁻¹) • lattice (σ Y.2) = dual (Y.1 ^ (n : ℝ)⁻¹ • lattice Y.2)
    rw [dualize, dual_smul (by positivity), inv_rpow hY.le]
  · rw [Measure.map_map measurable measurable_prodMk_left]
    conv_rhs => rw [← preserving.map_eq, Measure.map_map measurable_prodMk_left preserving.measurable]
    rfl

/-- The dual of a lattice that is Haar-random up to scaling is Haar-random up to scaling. -/
theorem HaarScaled.exists_dual {P : Measure (Lats n)} (h : HaarScaled P) : ∃ σ : Lats n → Lats n, Measurable σ ∧
    HaarScaled (P.map σ) ∧ ∀ Y, (σ Y).1 = Y.1⁻¹ ∧ (0 < Y.1 → (σ Y).lat = dual Y.lat) := by
  obtain ⟨ν, μ, hν, null, hμ, rfl⟩ := h
  have prob := hμ.isProbability
  obtain ⟨σ, hσ, dualize, fiber⟩ := exists_dual_point hμ
  refine ⟨σ, hσ, ⟨ν.map (·⁻¹), μ, inferInstance, ?_, hμ, Measure.ext fun E hE => ?_⟩, dualize⟩
  · rw [Measure.map_apply measurable_inv measurableSet_Iic, ← null]
    exact congrArg _ (Set.ext fun _ => inv_nonpos)
  · rw [Measure.map_apply hσ hE, Measure.prod_apply (hσ hE), Measure.prod_apply hE,
      lintegral_map (measurable_measure_prodMk_left hE) measurable_inv]
    refine lintegral_congr fun v => ?_
    rw [← Measure.map_apply measurable_prodMk_left (hσ hE), ← Measure.map_apply hσ hE, fiber,
      Measure.map_apply measurable_prodMk_left hE]

/-- The lattices `Y` with `λ₁(Y) < t` or `λ₁(Y^*) < t`. -/
@[expose] def shortLats (n : ℕ) (t : ℝ) : Set (Lats n) :=
  {Y | 0 < Y.1 ∧ successiveMinimum Y.lat 1 < t} ∪ {Y | 0 < Y.1 ∧ successiveMinimum (dual Y.lat) 1 < t}

theorem measurableSet_shortLats (hn : 1 ≤ n) (t : ℝ) : MeasurableSet (shortLats n t) :=
  (measurableSet_short hn t).1.union (measurableSet_short hn t).2

/-- Both `Y` and `Y^*` are Haar-random up to scaling, with determinant greater than `1/2`; so each of `λ₁(Y) ≥ t` and
`λ₁(Y^*) ≥ t` fails with probability at most `(2πe/n)^(n/2) t^n`, and one of them with at most twice that. -/
theorem HaarScaled.real_shortLats_le (hn : 2 ≤ n) {P : Measure (Lats n)} [IsFiniteMeasure P] (h : HaarScaled P)
    (det : ∀ᵐ Y ∂P, Y.1 ∈ Set.Ioo (1 / 2 : ℝ) 2) {t : ℝ} (ht : 0 < t) :
    P.real (shortLats n t) ≤ 2 * (√(2 * π * exp 1 / n) * t) ^ n := by
  have each {Q : Measure (Lats n)} (hQ : HaarScaled Q) (large : ∀ᵐ Y ∂Q, 1 / 2 ≤ Y.1) :
      Q.real {Y | 0 < Y.1 ∧ successiveMinimum Y.lat 1 < t} ≤ (√(2 * π * exp 1 / n) * t) ^ n := by
    refine (HaarScaled.short_le hn hQ one_half_pos ht large).trans_eq ?_
    rw [rpow_half (by positivity)]
    ring
  obtain ⟨σ, hσ, scaled, dualize⟩ := HaarScaled.exists_dual h
  have primal := each h (det.mono fun Y h => h.1.le)
  have dual := each scaled ((ae_map_iff hσ.aemeasurable (measurableSet_le measurable_const measurable_fst)).2
    (det.mono fun Y h => (dualize Y).1 ▸ one_div (2 : ℝ) ▸ inv_anti₀ (one_half_pos.trans h.1) h.2.le))
  rw [map_measureReal_apply hσ (measurableSet_short (by omega) t).1] at dual
  have preimage : {Y | 0 < Y.1 ∧ successiveMinimum (Euclid.dual Y.lat) 1 < t} ⊆
      σ ⁻¹' {Y | 0 < Y.1 ∧ successiveMinimum Y.lat 1 < t} := fun Y h =>
    ⟨(dualize Y).1 ▸ inv_pos.2 h.1, (dualize Y).2 h.1 ▸ h.2⟩
  exact (measureReal_union_le ..).trans
    ((add_le_add primal ((measureReal_mono preimage).trans dual)).trans_eq (two_mul _).symm)

/-! ## The distribution `μ_ω` -/

@[fun_prop] theorem measurable_tent : Measurable tent := by
  unfold tent logb
  fun_prop

/-- The distribution of the determinant under `μ_ω`, with density `ω(τ) / (τ ln 2)`. -/
noncomputable def detMeasure : Measure ℝ :=
  ((volume.restrict (Set.Ioi 0)).withDensity fun τ => ENNReal.ofReal τ⁻¹).withDensity
    fun τ => ENNReal.ofReal (tent τ / log 2)

theorem omegaMeasure_eq_prod [SFinite μ] : omegaMeasure μ = detMeasure.prod μ := by
  rw [detMeasure, prod_withDensity_left (by fun_prop), omegaMeasure, latMeasure]

instance : IsProbabilityMeasure detMeasure where
  measure_univ := by
    have log_pos := log_pos one_lt_two
    have far (τ : ℝ) (h : 2 < τ) : ENNReal.ofReal τ⁻¹ * ENNReal.ofReal (tent τ / log 2) = 0 := by
      simp [(tent_eq_zero (two_pos.trans h)).2 (.inr h.le)]
    have near (τ : ℝ) (h : τ ∈ Set.Ioc (0 : ℝ) 2) :
        ENNReal.ofReal τ⁻¹ * ENNReal.ofReal (tent τ / log 2) = .ofReal (tent τ / τ / log 2) := by
      rw [← ENNReal.ofReal_mul (inv_pos.2 h.1).le, div_right_comm, div_eq_inv_mul _ τ]
    have nonneg : ∀ᵐ τ ∂volume.restrict (Set.Ioc (0 : ℝ) 2), 0 ≤ tent τ / τ / log 2 :=
      (ae_restrict_mem measurableSet_Ioc).mono fun τ h => div_nonneg (div_nonneg (tent_mem τ).1 h.1.le) log_pos.le
    rw [detMeasure, withDensity_apply _ .univ, Measure.restrict_univ,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    simp only [Pi.mul_apply]
    rw [← Set.Ioc_union_Ioi_eq_Ioi two_pos.le, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same,
      setLIntegral_congr_fun measurableSet_Ioi far, setLIntegral_congr_fun measurableSet_Ioc near,
      ← ofReal_integral_eq_lintegral_ofReal (integral_tent_div.1.1.div_const _) nonneg,
      ← intervalIntegral.integral_of_le two_pos.le, intervalIntegral.integral_div, integral_tent_div.2,
      div_self log_pos.ne']
    simp

private theorem tent_eq_zero_of_notMem {τ : ℝ} (pos : 0 < τ) (h : τ ∉ Set.Ioo (1 / 2 : ℝ) 2) : tent τ = 0 :=
  (tent_eq_zero pos).2 (by simpa only [Set.mem_Ioo, not_and_or, not_lt] using h)

theorem ae_detMeasure : ∀ᵐ τ ∂detMeasure, τ ∈ Set.Ioo (1 / 2 : ℝ) 2 := by
  rw [detMeasure, ae_withDensity_iff (by fun_prop)]
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)] with τ pos ne
  exact by_contra fun h => ne (by simp [tent_eq_zero_of_notMem pos h])

theorem haarScaled_omegaMeasure (hμ : IsHaarRandom μ) : HaarScaled (omegaMeasure μ) ∧
    IsProbabilityMeasure (omegaMeasure μ) ∧ ∀ᵐ Y ∂omegaMeasure μ, Y.1 ∈ Set.Ioo (1 / 2 : ℝ) 2 := by
  have prob := hμ.isProbability
  have null : detMeasure (Set.Iic 0) = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (ae_detMeasure.mono fun τ h => (one_half_pos.trans h.1).not_ge)
  rw [omegaMeasure_eq_prod]
  exact ⟨⟨_, μ, inferInstance, null, hμ, rfl⟩, inferInstance, Measure.quasiMeasurePreserving_fst.ae ae_detMeasure⟩

/-- PAPER. P02, before Proposition 13.5: `μ_ω` is the distribution of a lattice that is Haar-random up to scaling and
whose determinant `τ` has the density `ω(τ) / (τ ln 2)`. -/
theorem omegaMeasure_spec (hμ : IsHaarRandom μ) : HaarScaled (omegaMeasure μ) ∧
    (omegaMeasure μ).fst = (volume.restrict (Set.Ioi 0)).withDensity fun τ => .ofReal (tent τ / (τ * log 2)) := by
  have prob := hμ.isProbability
  refine ⟨(haarScaled_omegaMeasure hμ).1, ?_⟩
  rw [omegaMeasure_eq_prod, Measure.fst_prod, detMeasure, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  refine withDensity_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun τ (pos : 0 < τ) => ?_)
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (inv_pos.2 pos).le]
  exact congrArg _ (by ring)

/-- The set `1/2 < det Y < 2` has measure `2 ln 2`. -/
theorem latMeasure_Ioo (hμ : IsHaarRandom μ) :
    latMeasure μ {Y | Y.1 ∈ Set.Ioo (1 / 2 : ℝ) 2} = .ofReal (2 * log 2) := by
  have prob := hμ.isProbability
  have positive : Set.Ioo (1 / 2 : ℝ) 2 ⊆ Set.Ioi 0 := fun τ h => one_half_pos.trans h.1
  have integrable : IntervalIntegrable (fun τ : ℝ => τ⁻¹) volume (1 / 2) 2 :=
    intervalIntegrable_inv_iff.2 (.inr (Set.notMem_uIcc_of_lt one_half_pos two_pos))
  have nonneg : ∀ᵐ τ ∂volume.restrict (Set.Ioc (1 / 2 : ℝ) 2), 0 ≤ τ⁻¹ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun τ h => (inv_pos.2 (one_half_pos.trans h.1)).le
  rw [show {Y : Lats n | Y.1 ∈ Set.Ioo (1 / 2 : ℝ) 2} = Set.Ioo (1 / 2 : ℝ) 2 ×ˢ Set.univ from Set.prod_univ.symm,
    latMeasure, Measure.prod_prod, measure_univ, mul_one, withDensity_apply _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.2 positive,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal integrable.1 nonneg,
    ← intervalIntegral.integral_of_le (by norm_num), integral_inv_of_pos one_half_pos two_pos,
    show (2 : ℝ) / (1 / 2) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]

/-! ## The random matrix `T` -/

theorem measurePreserving_ofMat : MeasurePreserving (ofMat : RMat n → MS n) (lebesgue n) volume := by
  let b := Pi.orthonormalBasis fun _ : Fin n => EuclideanSpace.basisFun (Fin n) ℝ
  let e : (Fin n → Fin n → ℝ) ≃ₗ[ℝ] MS n :=
    { toFun := ofMat, invFun := Tens.mat, map_add' := ofMat_add, map_smul' := ofMat_smul, left_inv := mat_ofMat,
      right_inv := ofMat_mat }
  have cube : {x | ∀ i, (b.toBasis.map e.symm).repr x i ∈ Set.Icc (0 : ℝ) 1} =
      Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1 :=
    Set.ext fun A => ⟨fun h i _ j _ => h ⟨j, i⟩, fun h p => h p.2 trivial p.1 trivial⟩
  have haar : (b.toBasis.map e.symm).addHaar = volume := by
    rw [Basis.addHaar_eq_iff, Basis.coe_parallelepiped, parallelepiped_basis_eq, cube]
    simp only [volume_pi_pi, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one]
  have basis : (b.toBasis.map e.symm).map e.toContinuousLinearEquiv.toLinearEquiv = b.toBasis :=
    DFunLike.ext _ _ fun i => e.apply_symm_apply _
  have image := Basis.map_addHaar (b.toBasis.map e.symm) e.toContinuousLinearEquiv
  rw [haar, basis, b.addHaar_eq_volume] at image
  exact ⟨continuous_ofMat.measurable, image⟩

/-- Almost every matrix is nonsingular: a line `A + t Id` contains finitely many singular matrices. -/
theorem ae_det_ne : ∀ᵐ A ∂lebesgue n, A.det ≠ 0 := by
  have invariant : (lebesgue n).IsAddRightInvariant :=
    inferInstanceAs (volume : Measure (Fin n → Fin n → ℝ)).IsAddRightInvariant
  have measurable : MeasurableSet {p : RMat n × ℝ | (p.1 + p.2 • (1 : RMat n)).det ≠ 0} :=
    (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  have line (A : RMat n) : ∀ᵐ t : ℝ, (A + t • (1 : RMat n)).det ≠ 0 := by
    refine ((Polynomial.finite_setOfPred_isRoot (-A).charpoly_monic.ne_zero).countable.ae_notMem _).mono
      fun t ht singular => ht ?_
    rwa [Set.mem_ofPred_eq, Polynomial.IsRoot, eval_charpoly, sub_neg_eq_add, add_comm, scalar_apply,
      ← smul_one_eq_diagonal]
  obtain ⟨t, ht⟩ := ((Measure.ae_ae_comm (μ := lebesgue n) measurable).1 (.of_forall line)).exists
  simpa using (measurePreserving_add_right (lebesgue n) (-(t • (1 : RMat n)))).quasiMeasurePreserving.ae ht

/-- `s^(-n²) ρ_s(T - Id)` is the density of the continuous Gaussian with center `Id` and width `s`. -/
theorem measurePreserving_sub_one {s : ℝ} (hs : 0 < s) : MeasurePreserving (fun T => ofMat (T - 1))
    ((lebesgue n).withDensity fun T => .ofReal (s⁻¹ ^ (n ^ 2) * gaussianWeight s (ofMat (T - 1))))
    (gaussianMeasure (MS n) s) := by
  have shift : MeasurePreserving (fun T : RMat n => ofMat (T - 1)) (lebesgue n) volume :=
    (measurePreserving_sub_right volume (ofMat 1)).comp measurePreserving_ofMat
  refine ⟨shift.measurable, ?_⟩
  rw [gaussianMeasure_eq_withDensity_inv hs, finrank_MS, ← shift.map_eq,
    ← map_withDensity_comp _ shift.measurable (by fun_prop)]

/-- PAPER. P02 Section 13: `φ` is the density of the continuous Gaussian with center `Id` and width `r`. -/
theorem measurePreserving_phi (hn : 1 ≤ n) : MeasurePreserving (fun T => ofMat (T - 1))
    ((lebesgue n).withDensity fun T => .ofReal (phi T)) (gaussianMeasure (MS n) (rW n)) :=
  measurePreserving_sub_one (by positivity)

@[fun_prop] theorem measurable_noiseDens : Measurable (noiseDens : RMat n → ℝ) :=
  Continuous.measurable (by unfold noiseDens gaussianWeight; fun_prop)

/-- `T - Id` is a continuous Gaussian of width `r₀`. -/
theorem measurePreserving_noise :
    MeasurePreserving (fun T => ofMat (T - 1)) (noiseMeasure n) (gaussianMeasure (MS n) (noiseWidth n)) :=
  measurePreserving_sub_one (by positivity)

instance : IsProbabilityMeasure (noiseMeasure n) :=
  ⟨(measurePreserving_noise.measure_preimage MeasurableSet.univ.nullMeasurableSet).trans measure_univ⟩

theorem opTail_le (hn : nZero ≤ n) : opTail n (noiseWidth n) (2⁻¹ ^ (5 * n)) ≤ exp (-3 ^ n) := by
  have exponent : 9 * π * ((2 : ℝ)⁻¹ ^ (5 * n)) ^ 2 / (16 * noiseWidth n ^ 2) = 9 * π / 16 * 4 ^ n := by
    logs [noiseWidth]
  refine opTail_le_exp (exponent ▸ ?_)
  logs [large_real hn, (3 : ℝ) ^ n ≤ 4 ^ n, 12 * (n : ℝ) ≤ 4 ^ n]

/-- The first claim of Proposition 13.5, by Lemma 13.1 (a) for `s = r₀` and `t = 2^(-5n)`. -/
theorem noise_far (hn : nZero ≤ n) : (noiseMeasure n).real {T | 2⁻¹ ^ (5 * n) < ‖T - 1‖} ≤ exp (-3 ^ n) := by
  have far := measurableSet_opNorm (n := n) (2⁻¹ ^ (5 * n))
  calc (noiseMeasure n).real {T | 2⁻¹ ^ (5 * n) < ‖T - 1‖}
      ≤ (noiseMeasure n).real ((fun T => ofMat (T - 1)) ⁻¹' {Z : MS n | 2⁻¹ ^ (5 * n) ≤ ‖Z.mat‖}) :=
        measureReal_mono fun T hT => by simpa only [Set.mem_preimage, Set.mem_ofPred_eq, mat_ofMat] using le_of_lt hT
    _ = (∫ Z in {Z : MS n | 2⁻¹ ^ (5 * n) ≤ ‖Z.mat‖}, gaussianWeight (noiseWidth n) Z) / noiseWidth n ^ n ^ 2 := by
        rw [measurePreserving_noise.measureReal_preimage far.nullMeasurableSet,
          gaussianMeasure_real_apply (by positivity) far, integral_div, finrank_MS]
    _ ≤ opTail n (noiseWidth n) (2⁻¹ ^ (5 * n)) :=
        div_le_of_le_mul₀ (by positivity) (by unfold opTail; positivity)
          (integral_opNorm_le (by positivity) (by positivity))
    _ ≤ exp (-3 ^ n) := opTail_le hn

/-! ## Proposition 13.5: the density of `Y` -/

/-- The lattice `Y = T⁻¹ S⁻¹ ℒ`. -/
@[expose] noncomputable def perturb (H : IMat n) (T : RMat n) : Lats n := toLats (T⁻¹ * ((dilation n : ℝ)⁻¹ • realM H))

@[fun_prop] theorem measurable_perturb (H : IMat n) : Measurable (perturb H) := by
  unfold perturb
  fun_prop

/-- The distribution of `Y`. -/
noncomputable abbrev perturbed (n : ℕ) : Measure (Lats n) := (WnZ n).mix fun H => (noiseMeasure n).map (perturb H)

/-- `Γ₀ = S⁻¹ ℤ^n` -/
noncomputable abbrev fineLat (n : ℕ) : Submodule ℤ (Vec (Fin n)) := latM ((dilation n : ℝ)⁻¹ • (1 : RMat n))

private theorem det_fine : ((dilation n : ℝ)⁻¹ • (1 : RMat n)).det = (dilation n ^ n : ℝ)⁻¹ := by
  rw [det_smul, Fintype.card_fin, det_one, mul_one, inv_pow]

private theorem det_fine_ne : ((dilation n : ℝ)⁻¹ • (1 : RMat n)).det ≠ 0 := det_fine ▸ by positivity

/-- `c_𝒲 D(Y)` -/
@[expose] noncomputable def homMass (Y : Lats n) : ℝ≥0∞ := .ofReal (covolume (homLat Y.lat (fineLat n))) *
  ∑' U : Homs Y.lat (fineLat n), ENNReal.ofReal (tent (|U.1.det| * Y.1)) * .ofReal (noiseDens U.1)

/-- `D(Y)` -/
@[expose] noncomputable def density (Y : Lats n) : ℝ≥0∞ := (ENNReal.ofReal (cW n))⁻¹ * homMass Y

/-- `D` is measurable, as `Hom(Y, Γ₀) = S⁻¹ ℤ^(n × n) A⁻¹` for a basis `A` that depends measurably on `Y`. -/
private theorem aemeasurable_density (hn : 1 ≤ n) [SFinite μ] : AEMeasurable density (latMeasure μ) := by
  let hom (N : {N : IMat n // N.det ≠ 0}) (Y : Lats n) : RMat n := (dilation n : ℝ)⁻¹ • 1 * realM N.1 * (bas Y)⁻¹
  let term (Y : Lats n) (U : RMat n) : ℝ≥0∞ := .ofReal (tent (|U.det| * Y.1)) * .ofReal (noiseDens U)
  have measurable : Measurable fun Y : Lats n =>
      ENNReal.ofReal ((covolume (fineLat n) / Y.1) ^ n) * ∑' N, term Y (hom N Y) :=
    .mul (by fun_prop) (.tsum fun N => by fun_prop)
  refine (measurable.aemeasurable.congr (ae_latMeasure.mono fun Y hY => ?_)).const_mul _
  have basis := det_bas_ne hn hY
  obtain ⟨full, volume⟩ := full_lat hn hY
  let incl (N : {N : IMat n // N.det ≠ 0}) : Homs Y.lat (fineLat n) := ⟨hom N Y,
    by simp only [hom, det_mul, ne_eq, mul_eq_zero, det_fine_ne, det_realM_ne N.2, det_inv_ne_zero basis, or_self,
      not_false_eq_true], latM_bas Y ▸ (mem_homLat basis).2 ⟨_, rfl⟩⟩
  have injective : incl.Injective := fun N N' same => by
    have unit {X : RMat n} (h : X.det ≠ 0) : IsUnit X := (isUnit_iff_isUnit_det X).2 h.isUnit
    exact Subtype.ext ((Matrix.map_injective Int.cast_injective) ((unit det_fine_ne).mul_left_cancel
      ((unit (det_inv_ne_zero basis)).mul_right_cancel (congrArg Subtype.val same))))
  have surjective : incl.Surjective := by
    rintro ⟨U, hU, mem⟩
    obtain ⟨N, rfl⟩ := (mem_homLat basis).1 (latM_bas Y ▸ mem)
    exact ⟨⟨N, fun singular => hU (by simp [det_map_ringHom, singular])⟩, rfl⟩
  beta_reduce
  rw [homMass, (homLat_eq full (isFullRankLattice_latM det_fine_ne)).2.2.2.2, volume,
    ← (Equiv.ofBijective incl ⟨injective, surjective⟩).tsum_eq]
  rfl

/-- `F(Y, U) = f(Y) ω(det U Y) r₀^(-n²) ρ_r₀(U - Id)` for the indicator function `f` of `E`. -/
private noncomputable def testFn (E : Set (Lats n)) (p : Lats n × RMat n) : ℝ≥0∞ :=
  E.indicator 1 p.1 * (.ofReal (tent (|p.2.det| * p.1.1)) * .ofReal (noiseDens p.2))

/-- In the summand for `Γ' = S⁻¹ ℒ`, of index `m`, the factor `ω(det U Y)` equals `ω(m / S^n)`. -/
private theorem lintegral_testFn {E : Set (Lats n)} (hE : MeasurableSet E) {H : IMat n} (hH : IsHermiteForm H) :
    ∫⁻ U in {U | U.det ≠ 0}, testFn E (toLats (U⁻¹ * ((dilation n : ℝ)⁻¹ • 1) * realM H), U) ∂lebesgue n =
      .ofReal (tent (H.det / dilation n ^ n)) * (noiseMeasure n).map (perturb H) E := by
  have noise : noiseMeasure n = (lebesgue n).withDensity fun T => .ofReal (noiseDens T) := rfl
  rw [Measure.map_apply (measurable_perturb _) hE, noise, withDensity_apply _ (measurable_perturb _ hE),
    ← lintegral_indicator (measurable_perturb _ hE), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.restrict_eq_self_of_ae_mem (s := {U : RMat n | U.det ≠ 0}) ae_det_ne]
  refine lintegral_congr_ae (ae_det_ne.mono fun U hU => ?_)
  have point : toLats (U⁻¹ * ((dilation n : ℝ)⁻¹ • 1) * realM H) = perturb H U := by
    rw [perturb, Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul]
  have index : |U.det| * (perturb H U).1 = H.det / dilation n ^ n := by
    rw [← point, toLats_fst, det_mul, det_mul, det_fine, det_map_ringHom, eq_intCast, det_nonsing_inv,
      Ring.inverse_eq_inv', abs_mul,
      abs_mul, abs_inv, abs_of_pos hH.det_cast_pos, abs_of_nonneg (a := (dilation n ^ n : ℝ)⁻¹) (by positivity)]
    field_simp
  simp only [testFn, point, index]
  by_cases h : perturb H U ∈ E <;> simp [h]

private theorem cW_mul_WnZ (hn : nZero ≤ n) {H : IMat n} (hH : IsHermiteForm H) : ENNReal.ofReal (cW n) * WnZ n H =
    (ENNReal.ofReal (Zn n))⁻¹ * ((H.det.natAbs : ℝ≥0∞)⁻¹ ^ n * .ofReal (tent (H.det / dilation n ^ n))) := by
  have volume := Zn_pos n
  have const := cW_pos (one_le_of_large hn)
  rw [← PMF.ofReal_real (WnZ n) H, WnZ_real_of_isHermite (one_le_of_large hn) hH,
    ← ENNReal.ofReal_mul const.le, hH.inv_natAbs_pow, ← ENNReal.ofReal_inv_of_pos volume,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- Lemma 13.4 for `Γ₀` and `F`: the left side is `c_𝒲 E f(Y)`. -/
private theorem lintegral_homMass (hn : nZero ≤ n) (hμ : IsHaarRandom μ) {E : Set (Lats n)} (hE : MeasurableSet E) :
    ∫⁻ Y in E, homMass Y ∂latMeasure μ = .ofReal (cW n) * perturbed n E := by
  have measurable : Measurable (testFn E) := by
    unfold testFn
    fun_prop
  have one := one_le_of_large hn
  obtain ⟨pt, hpt⟩ := exists_pt one
  have hermite : (Function.support fun H => ENNReal.ofReal (cW n) * (WnZ n H * (noiseMeasure n).map (perturb H) E)) ⊆
      {H | IsHermiteForm H} := fun H h => ((mem_support_WnZ one).1 (left_ne_zero_of_mul (right_ne_zero_of_mul h))).1
  calc ∫⁻ Y in E, homMass Y ∂latMeasure μ
      = ∫⁻ Y, .ofReal (covolume (homLat Y.lat (fineLat n))) * ∑' U : Homs Y.lat (fineLat n), testFn E (Y, U)
          ∂latMeasure μ := by
        rw [← lintegral_indicator hE]
        refine lintegral_congr fun Y => ?_
        by_cases hY : Y ∈ E <;> simp [hY, homMass, testFn]
    _ = ∑' H : Hnfs n, ENNReal.ofReal (cW n) * (WnZ n H * (noiseMeasure n).map (perturb H) E) := by
        rw [← unfold_subs (le_trans (by decide) hn) hμ (isFullRankLattice_latM det_fine_ne) hpt measurable,
          tsum_subs_pt one det_fine_ne hpt, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun H => ?_
        rw [lintegral_testFn hE H.2, ← mul_assoc (ENNReal.ofReal (cW n)), cW_mul_WnZ hn H.2, mul_assoc, mul_assoc]
    _ = .ofReal (cW n) * perturbed n E := by
        rw [PMF.mix_apply _ _ hE, ← ENNReal.tsum_mul_left]
        exact tsum_subtype_eq_of_support_subset hermite

/-- The proof of Proposition 13.5: `Y` has the density `D(Y)` with respect to `𝔪`. -/
theorem mix_perturb_eq (hn : nZero ≤ n) (hμ : IsHaarRandom μ) : perturbed n = (latMeasure μ).withDensity density := by
  have const : ENNReal.ofReal (cW n) ≠ 0 := (ENNReal.ofReal_pos.2 (cW_pos (one_le_of_large hn))).ne'
  ext E hE
  simp only [withDensity_apply _ hE, density]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 const), lintegral_homMass hn hμ hE,
    ENNReal.inv_mul_cancel_left const ENNReal.ofReal_ne_top]

/-! ## Proposition 13.5: a lower bound for the density -/

section
variable {Y : Submodule ℤ (Vec (Fin n))} (hY : IsFullRankLattice Y)
include hY

/-- The dual lattice `S ℤ^n ⊗ Y` of `Hom(Y, Γ₀)` is an orthogonal sum of copies of `S Y`; so its nonzero points have
norm at least `S λ₁(Y)`. -/
private theorem le_norm_dual {Z : MS n} (hZ : Z ∈ dual (homLat Y (fineLat n))) (ne : Z ≠ 0) :
    dilation n * successiveMinimum Y 1 ≤ ‖Z‖ := by
  have pos : (0 : ℝ) < dilation n := by positivity
  obtain ⟨T, -, hT⟩ := exists_transpose (n := n)
  rw [homLat_eq_latTensor hY, fineLat, latM_smul, latM_one, latTensor, tensorBy_smul_left,
    dual_smul (inv_ne_zero pos.ne'), inv_inv, mem_smul_iff pos.ne',
      dual_latTensor hY.dual isFullRankLattice_integerLattice,
    hY.isLattice.dual_dual, dual_integerLattice] at hZ
  have long : successiveMinimum Y 1 ≤ ‖T ((dilation n : ℝ)⁻¹ • Z)‖ :=
    le_norm_of_mem_colLat (fun _ => lam_one_le) ((hT ..).le ⟨_, hZ, rfl⟩)
      (T.map_ne_zero_iff.2 (smul_ne_zero (inv_ne_zero pos.ne') ne))
  rwa [T.norm_map, norm_smul, norm_inv, norm_of_nonneg pos.le, le_inv_mul_iff₀ pos] at long

variable (hn : nZero ≤ n) (long : 2⁻¹ ^ (3 * n) ≤ successiveMinimum Y 1)
include hn long

/-- The nonzero vectors have norm at least `2^(5n) / r₀`; so their mass under `ρ_(1/r₀)` is small, by Fact 2.3 (b). -/
private theorem mass_dual_le :
    gaussianMass (noiseWidth n)⁻¹ ((dual (homLat Y (fineLat n)) : Set (MS n)) \ {0}) ≤ exp (-3 ^ n) := by
  obtain ⟨-, lattice, -⟩ := homLat_eq hY (isFullRankLattice_latM (det_fine_ne (n := n)))
  refine (gaussianMass_le_of_long (one_le_of_large hn) lattice.isLat_dual (by positivity) le_rfl fun Z hZ ne =>
    ?_).trans
    (by gcongr; norm_num)
  calc 2 ^ n * n * (noiseWidth n)⁻¹ ≤ 2 ^ (5 * n) / noiseWidth n := by logs [noiseWidth]
    _ = dilation n * 2⁻¹ ^ (3 * n) := by logs [dilation, noiseWidth]
    _ ≤ dilation n * successiveMinimum Y 1 := by gcongr
    _ ≤ ‖Z‖ := le_norm_dual hY hZ ne

/-- The mass of the matrices of `Hom(Y, Γ₀)` near the identity, by Fact 2.3 (a) and Lemma 13.1 (b). -/
private theorem le_mass : ENNReal.ofReal (1 - 3 * exp (-3 ^ n)) ≤ .ofReal (covolume (homLat Y (fineLat n))) *
    ∑' U : Homs Y (fineLat n), {U : RMat n | ‖U - 1‖ < 2⁻¹ ^ (5 * n)}.indicator (fun U => .ofReal (noiseDens U)) U := by
  obtain ⟨-, lattice, rank, span, -⟩ := homLat_eq hY (isFullRankLattice_latM (det_fine_ne (n := n)))
  have volume := lattice.covol_pos
  have small : exp (-3 ^ n : ℝ) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have radius : (2 : ℝ)⁻¹ ^ (5 * n) < 1 := (inv_pow_le_of_large hn (by omega)).trans_lt (by norm_num)
  have far := (mass_opNorm_le (s := noiseWidth n) (by positivity) (by positivity) lattice (-ofMat 1)).trans
    (mul_le_mul_of_nonneg_right (opTail_le hn) (by positivity))
  have near := le_mass_compl lattice (by positivity) (span ▸ mem_top) far (exp_pos _).le (mass_dual_le hY hn long)
  generalize (2 : ℝ)⁻¹ ^ (5 * n) = t at radius near ⊢
  let term (Z : MS n) : ℝ := {Z : MS n | t ≤ ‖Z.mat‖}ᶜ.indicator (gaussianWeight (noiseWidth n)) (Z + -ofMat 1)
  have nonneg (Z : MS n) : 0 ≤ term Z := Set.indicator_nonneg (fun _ _ => by positivity) _
  have summable : Summable fun Z : homLat Y (fineLat n) => term Z :=
    summable_indicator_gaussianWeight lattice (by positivity) ..
  have summand (U : RMat n) : {U : RMat n | ‖U - 1‖ < t}.indicator (fun U => ENNReal.ofReal (noiseDens U)) U =
      .ofReal ((noiseWidth n)⁻¹ ^ n ^ 2 * term (ofMat U)) := by
    by_cases h : ‖U - 1‖ < t <;> simp [term, ← sub_eq_add_neg, ← ofMat_sub, h, noiseDens, Set.indicator, ← not_lt]
  let incl (U : Homs Y (fineLat n)) : homLat Y (fineLat n) := ⟨ofMat U.1, U.2.2⟩
  have injective : incl.Injective := fun U U' e => Subtype.ext (ofMat_injective (congrArg Subtype.val e))
  have nonsingular : (Function.support fun Z : homLat Y (fineLat n) => term Z) ⊆ Set.range incl := fun Z hZ =>
    have close : ‖Tens.mat Z.1 - 1‖ < t := not_le.1 (Set.mem_of_indicator_ne_zero hZ)
    ⟨⟨Tens.mat Z.1, det_ne_zero_of_near_one close.le radius, Z.2⟩, rfl⟩
  simp only [summand]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (by positivity) (nonneg _))
    ((summable.comp_injective injective).mul_left _), ← ENNReal.ofReal_mul volume.le, tsum_mul_left,
    injective.tsum_eq nonsingular, ← mul_assoc]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_left near (by positivity)))
  rw [rank, ← mul_assoc, inv_pow, ← div_eq_mul_inv, div_mul_div_cancel₀ (by positivity), div_self volume.ne']
  nlinarith [exp_pos (-3 ^ n : ℝ)]

end

section
variable (hn : nZero ≤ n)
include hn

/-- `|lg |det U|| ≤ 2 n 2^(-5n)` -/
private theorem abs_logb_det_le {U : RMat n} (h : ‖U - 1‖ ≤ 2⁻¹ ^ (5 * n)) :
    abs (logb 2 |U.det|) ≤ 2 * n * 2⁻¹ ^ (5 * n) := by
  have small := inv_pow_le_of_large hn (i := 5 * n) (by omega)
  exact abs_logb_le (by positivity) (by linarith) (by simpa using le_abs_det_of_near_one h (by linarith))
    (by simpa using abs_det_le_of_near_one h)

/-- A lower bound for `c_𝒲 D(Y)`, as `ω` has Lipschitz constant `1` with respect to `lg τ`. -/
private theorem le_homMass {Y : Lats n} (hY : 0 < Y.1) (long : 2⁻¹ ^ (3 * n) ≤ successiveMinimum Y.lat 1) :
    ENNReal.ofReal (tent Y.1 - 2 * n * 2⁻¹ ^ (5 * n)) * .ofReal (1 - 3 * exp (-3 ^ n)) ≤ homMass Y := by
  grw [le_mass (full_lat (one_le_of_large hn) hY).1 hn long]
  rw [mul_left_comm, ← ENNReal.tsum_mul_left, homMass]
  refine mul_le_mul_right (ENNReal.tsum_le_tsum fun U => ?_) _
  by_cases h : ‖U.1 - 1‖ < 2⁻¹ ^ (5 * n)
  · have lipschitz := (abs_tent_mul_sub_le hY (abs_pos.2 U.2.1)).trans (abs_logb_det_le hn h.le)
    rw [Set.indicator_of_mem (by exact h)]
    gcongr
    linarith [(abs_le.1 lipschitz).1]
  · rw [Set.indicator_of_notMem (by exact h), mul_zero]
    exact zero_le

theorem exp_neg_three_pow_le : exp (-3 ^ n : ℝ) ≤ 2⁻¹ ^ (5 * n) :=
  exp_neg_le_half_pow (by logs [large_real hn])

private theorem inv_sqrt_dilation_le : (√(dilation n ^ n : ℝ))⁻¹ ≤ 2⁻¹ ^ (5 * n) := by logs [dilation, large_real hn]

/-- The numbers in the lower bound for the density, with Lemma 13.2 (b). -/
private theorem div_log_le {w : ℝ} (nonneg : 0 ≤ w) (le : w ≤ 1) : w / log 2 ≤
    (cW n)⁻¹ * ((w - 2 * n * 2⁻¹ ^ (5 * n)) * (1 - 3 * exp (-3 ^ n))) + 4 * n * 2⁻¹ ^ (5 * n) := by
  obtain ⟨close, lower, -⟩ := cW_mem hn
  replace close := (abs_le.1 (close.trans (inv_sqrt_dilation_le hn))).2
  have error := exp_neg_three_pow_le hn
  have error_pos := exp_pos (-3 ^ n : ℝ)
  have t_pos : (0 : ℝ) < 2⁻¹ ^ (5 * n) := by positivity
  generalize (2 : ℝ)⁻¹ ^ (5 * n) = t at *
  generalize exp (-3 ^ n : ℝ) = e at *
  have main : cW n * (w / log 2) ≤ w + 2 * t := by logs
  have large : 1000 * t ≤ n * t := by gcongr; exact large_real hn
  have gain : 0.69 * (n * t) ≤ cW n * (n * t) := by gcongr
  rw [← sub_le_iff_le_add, le_inv_mul_iff₀ (cW_pos (one_le_of_large hn))]
  nlinarith [mul_nonneg error_pos.le (mul_nonneg n.cast_nonneg t_pos.le)]

/-- `D(Y) ≥ ω(det Y) / ln 2 - 4 n 2^(-5n)` -/
private theorem le_density {Y : Lats n} (hY : 0 < Y.1) (long : 2⁻¹ ^ (3 * n) ≤ successiveMinimum Y.lat 1) :
    ENNReal.ofReal (tent Y.1 / log 2) ≤ density Y + .ofReal (4 * n * 2⁻¹ ^ (5 * n)) := by
  have small : 0 ≤ 1 - 3 * exp (-3 ^ n : ℝ) := by
    linarith [exp_neg_three_pow_le hn, inv_pow_le_of_large hn (i := 5 * n) (by omega)]
  have const := cW_pos (one_le_of_large hn)
  grw [div_log_le hn (tent_mem _).1 (tent_mem _).2, ENNReal.ofReal_add_le, ENNReal.ofReal_mul (inv_pos.2 const).le,
    ENNReal.ofReal_mul' small, le_homMass hn hY long, ENNReal.ofReal_inv_of_pos const, density]

/-! ## Proposition 13.5: the statistical distance -/

open Classical in
/-- The function `max {0, ω(det Y) / ln 2 - D(Y)}` vanishes outside the set `1/2 < det Y < 2`, and it is at most
`4 n 2^(-5n)` unless `λ₁(Y) < 2^(-3n)`. -/
private theorem sub_density_le {Y : Lats n} (hY : 0 < Y.1) : ENNReal.ofReal (tent Y.1 / log 2) - density Y ≤
    (if Y.1 ∈ Set.Ioo (1 / 2 : ℝ) 2 then .ofReal (4 * n * 2⁻¹ ^ (5 * n)) else 0) +
      if successiveMinimum Y.lat 1 < 2⁻¹ ^ (3 * n) then .ofReal (tent Y.1 / log 2) else 0 := by
  rcases lt_or_ge (successiveMinimum Y.lat 1) (2⁻¹ ^ (3 * n)) with short | long
  · rw [ite_eq_left short]
    exact tsub_le_self.trans le_add_self
  by_cases inside : Y.1 ∈ Set.Ioo (1 / 2 : ℝ) 2
  · rw [ite_eq_left inside]
    exact le_add_right (tsub_le_iff_left.2 (le_density hn hY long))
  · simp [tent_eq_zero_of_notMem hY inside]

variable (hμ : IsHaarRandom μ)
include hμ

/-- The probability of an event under `μ_ω` exceeds that under the distribution of `Y` by at most the integral of
`max {0, ω(det Y) / ln 2 - D(Y)}` with respect to `𝔪`. -/
private theorem omegaMeasure_le {E : Set (Lats n)} (hE : MeasurableSet E) : omegaMeasure μ E ≤
    perturbed n E + ∫⁻ Y, ENNReal.ofReal (tent Y.1 / log 2) - density Y ∂latMeasure μ := by
  have prob := hμ.isProbability
  rw [mix_perturb_eq hn hμ, omegaMeasure, withDensity_apply _ hE, withDensity_apply _ hE]
  calc _ ≤ ∫⁻ Y in E, density Y + (ENNReal.ofReal (tent Y.1 / log 2) - density Y) ∂latMeasure μ :=
        lintegral_mono fun _ => le_add_tsub
    _ ≤ _ := by
        rw [lintegral_add_left' (aemeasurable_density (one_le_of_large hn)).restrict]
        exact add_le_add_right (setLIntegral_le_lintegral ..) _

/-- The integral of this function; the set `1/2 < det Y < 2` has measure `2 ln 2`. -/
private theorem lintegral_sub_density_le : ∫⁻ Y, ENNReal.ofReal (tent Y.1 / log 2) - density Y ∂latMeasure μ ≤
    .ofReal (4 * n * 2⁻¹ ^ (5 * n)) * .ofReal (2 * log 2) +
      omegaMeasure μ {Y | 0 < Y.1 ∧ successiveMinimum Y.lat 1 < 2⁻¹ ^ (3 * n)} := by
  have prob := hμ.isProbability
  have short := (measurableSet_short (one_le_of_large hn) (2⁻¹ ^ (3 * n))).1
  have range : MeasurableSet {Y : Lats n | Y.1 ∈ Set.Ioo (1 / 2 : ℝ) 2} := measurable_fst measurableSet_Ioo
  rw [← latMeasure_Ioo hμ, omegaMeasure, withDensity_apply _ short, ← lintegral_indicator short,
    ← lintegral_indicator_const range, ← lintegral_add_left (measurable_const.indicator range)]
  refine lintegral_mono_ae (ae_latMeasure.mono fun Y hY => ?_)
  simpa only [Set.indicator_apply, Set.mem_ofPred_eq, hY, true_and] using sub_density_le hn hY

/-- The probability of `λ₁(Y) < 2^(-3n)` under `μ_ω`, by (13.2). -/
private theorem real_short_le : (omegaMeasure μ).real {Y | 0 < Y.1 ∧ successiveMinimum Y.lat 1 < 2⁻¹ ^ (3 * n)} ≤
    2 * 2⁻¹ ^ (3 * n ^ 2) * (2 * π * exp 1 / n) ^ (n / 2 : ℝ) := by
  obtain ⟨scaled, prob, det⟩ := haarScaled_omegaMeasure hμ
  refine (HaarScaled.short_le (le_trans (by decide) hn) scaled one_half_pos (by positivity)
    (det.mono fun Y h => h.1.le)).trans ?_
  logs [large_real hn]

/-- The second claim of Proposition 13.5, for the points `perturb H T`: the distance is at most
`6 n 2^(-5n) + 2 · 2^(-3n²) (2πe/n)^(n/2) ≤ 2^(-4n)`. -/
theorem tv_perturb_le : (perturbed n).totalVariation (omegaMeasure μ) ≤ 2⁻¹ ^ (4 * n) := by
  obtain ⟨-, prob, -⟩ := haarScaled_omegaMeasure hμ
  have bound := Measure.tv_le_of_real_le (omegaMeasure μ) (perturbed n) fun A hA =>
    (ENNReal.toReal_mono (by finiteness) ((omegaMeasure_le hn hμ hA).trans
      (add_le_add_right (lintegral_sub_density_le hn hμ) _))).trans_eq
      (ENNReal.toReal_add (measure_ne_top _ A) (by finiteness))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity), Measure.tv_comm] at bound
  have strip : 4 * n * 2⁻¹ ^ (5 * n) * (2 * log 2) ≤ 6 * n * (2 : ℝ)⁻¹ ^ (5 * n) := by
    grw [log_two_lt_d9]
    linarith [show (0 : ℝ) ≤ n * 2⁻¹ ^ (5 * n) by positivity]
  have total : 6 * n * 2⁻¹ ^ (5 * n) + 2 * 2⁻¹ ^ (3 * n ^ 2) * (2 * π * exp 1 / n) ^ (n / 2 : ℝ) ≤
      (2 : ℝ)⁻¹ ^ (4 * n) := by
    have first : 6 * n * (2 : ℝ)⁻¹ ^ (5 * n) ≤ 2⁻¹ * 2⁻¹ ^ (4 * n) := by logs [large_real hn]
    have second : 2 * 2⁻¹ ^ (3 * n ^ 2) * (2 * π * exp 1 / n) ^ (n / 2 : ℝ) ≤ 2⁻¹ * 2⁻¹ ^ (4 * n) := by
      logs [large_real hn]
    linarith
  calc _ ≤ _ := bound
    _ ≤ 6 * n * 2⁻¹ ^ (5 * n) + 2 * 2⁻¹ ^ (3 * n ^ 2) * (2 * π * exp 1 / n) ^ (n / 2 : ℝ) :=
        add_le_add strip (real_short_le hn hμ)
    _ ≤ _ := total

end

theorem det_perturb_ne {H : IMat n} {T : RMat n} (hH : (realM H).det ≠ 0) (hT : T.det ≠ 0) :
    (T⁻¹ * ((dilation n : ℝ)⁻¹ • realM H)).det ≠ 0 := by
  rw [det_mul, det_smul]
  exact mul_ne_zero (det_inv_ne_zero hT) (mul_ne_zero (by positivity) hH)

/-- The distribution of `Y = T⁻¹ S⁻¹ ℒ`, for any map `pt` that takes a lattice to its point. -/
private theorem mix_pt_eq (hn : nZero ≤ n) {pt : Submodule ℤ (Vec (Fin n)) → Lats n}
    (hpt : ∀ Λ, IsFullRankLattice Λ → 0 < (pt Λ).1 ∧ (pt Λ).lat = Λ) :
    ((WnZ n).mix fun H =>
      (noiseMeasure n).map fun T => pt (linearImage (lin T⁻¹) ((dilation n : ℝ)⁻¹ • Common.latticeOf (ratM H)))) =
      perturbed n := by
  refine PMF.mix_congr fun H hH => Measure.map_congr ?_
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le ae_det_ne] with T hT
  have det := det_perturb_ne (det_realM_ne ((mem_support_WnZ (one_le_of_large hn)).1 hH).1.det_ne_zero) hT
  rw [lat_ratM, ← latM_smul, ← latM_mul]
  obtain ⟨pos, same⟩ := hpt _ (isFullRankLattice_latM det)
  exact (toLats_eq (one_le_of_large hn) pos det same.symm).symm

/-- PAPER. P02 Proposition 13.5; `ℒ` is given by its Hermite normal form `H`, and the point of the lattice `Λ` is
`pt Λ`. -/
theorem haarComparison :
    ∀ n ≥ nZero, ∀ μ, Haar.IsHaarRandom μ →
    IsProbabilityMeasure (noiseMeasure n) ∧ IsProbabilityMeasure (omegaMeasure μ) ∧
    (noiseMeasure n).real {T | 2⁻¹ ^ (5 * n) < ‖T - 1‖} ≤ exp (-3 ^ n) ∧
    ∀ pt : Submodule ℤ (Vec (Fin n)) → Lats n, (∀ Λ, IsFullRankLattice Λ → 0 < (pt Λ).1 ∧ (pt Λ).lat = Λ) →
      let Y (H : IMat n) (T : RMat n) := pt (linearImage (lin T⁻¹) ((dilation n : ℝ)⁻¹ • Common.latticeOf (ratM H)))
      ∀ B, MeasurableSet B →
        |((WnZ n).mix fun H => (noiseMeasure n).map (Y H)).real B - (omegaMeasure μ).real B| ≤ 2⁻¹ ^ (4 * n) :=
  fun _ hn _ hμ =>
    have := (haarScaled_omegaMeasure hμ).2.1
    ⟨inferInstance, this, noise_far hn, fun _ hpt _ hB =>
      mix_pt_eq hn hpt ▸ (Measure.abs_real_sub_le_tv _ _ hB).trans (tv_perturb_le hn hμ)⟩

/-- The paragraph after Definition 12.2: the measure `τ` is the law of `T`, `ν` that of the random number `t` (called
`τ` in the paper), and `μ` that of `Y'`; the point `(t, Y')` of `Lats n` is the lattice `t^(1/n) Y'`. -/
theorem exists_noise (hn : nZero ≤ n) (hμ : IsHaarRandom μ) : ∃ (τ : Measure (RMat n)) (ν : Measure ℝ),
    IsProbabilityMeasure τ ∧ IsProbabilityMeasure ν ∧ τ.real {T | 2⁻¹ ^ (5 * n) < ‖T - 1‖} ≤ exp (-3 ^ n) ∧
      (∀ᵐ t ∂ν, t ∈ Set.Ioo (1 / 2 : ℝ) 2) ∧
        ((WnZ n).mix fun H => τ.map (perturb H)).totalVariation (ν.prod μ) ≤ 2⁻¹ ^ (4 * n) := by
  have prob := hμ.isProbability
  exact ⟨_, _, inferInstance, inferInstance, noise_far hn, ae_detMeasure,
    omegaMeasure_eq_prod (μ := μ) ▸ tv_perturb_le hn hμ⟩

end QL.P02.Rand

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Mass.Coset

/-! # The discrete Gaussian on a coset of a lattice -/

public section

namespace QL

open Euclid Module Real Submodule MeasureTheory
open scoped InnerProductSpace Pointwise

section Normed
variable {F : Type*} [NormedAddCommGroup F] {L : Submodule ℤ F} {s : ℝ} {c x : F}

theorem coe_add_injective (L : Submodule ℤ F) (c : F) : Function.Injective fun y : L => (y : F) + c :=
  fun _ _ e => Subtype.ext (add_right_cancel e)

theorem cosetLaw_eq (L : Submodule ℤ F) (s : ℝ) (c : F) :
    cosetLaw L s c = (latticeGaussian L s (-c)).map fun y : L => (y : F) + c := rfl

theorem cosetLaw_zero (L : Submodule ℤ F) (s : ℝ) : cosetLaw L s 0 = (latticeGaussian L s 0).map (↑) := by
  simp [cosetLaw_eq]

theorem real_cosetLaw_eq_zero (hx : x ∉ Set.range fun y : L => (y : F) + c) : (cosetLaw L s c).real x = 0 := by
  rw [← PMF.pr_singleton, cosetLaw_eq, PMF.pr_map, Set.preimage_singleton_eq_empty.2 hx, PMF.pr_empty]

theorem pr_cosetLaw_mono {A B : Set F} (le : ∀ y ∈ L, y + c ∈ A → y + c ∈ B) :
    (cosetLaw L s c).prob A ≤ (cosetLaw L s c).prob B := by
  rw [cosetLaw_eq, PMF.pr_map, PMF.pr_map]
  exact PMF.pr_mono _ fun y => le y y.2

private theorem support_subset {E : Type} [AddCommGroup E] [Module ℝ E] (f : F → E) :
    Function.support (fun x => (cosetLaw L s c).real x • f x) ⊆ Set.range fun y : L => (y : F) + c :=
  fun x hx => by_contra fun hx' => hx (by simp [real_cosetLaw_eq_zero hx'])

end Normed

variable {F F' : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F']
  [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] {L : Submodule ℤ F} {s a μ : ℝ} {c x : F}

variable (h : IsDiscreteLattice L) (hs : 0 < s)
include h hs

@[inherit_doc gaussianSum_listed]
theorem map_gaussianLaw_listed_add {ι : Type*} [Nonempty ι] (e : ι ≃ L) {p : ι → F} (he : ∀ z, ↑(e z) = p z) (c : F) :
    (gaussianLaw fun z => ‖p z + c‖ ^ 2 / s ^ 2).map (p · + c) = cosetLaw L s c := by
  simpa only [PMF.map_comp, sub_neg_eq_add] using! congrArg (PMF.map (· + c)) (map_gaussianLaw_listed h hs e he (-c))

omit h in
theorem IsBasis.map_coordLaw_add {ι : Type} [Fintype ι] {b : ι → F} (hb : IsBasis b L) (c : F) :
    (coordLaw b s (-c)).map (fun z => ∑ i, z i • b i + c) = cosetLaw L s c := by
  simpa only [coordLaw, sub_neg_eq_add] using! map_gaussianLaw_listed_add hb.isLat hs hb.point hb.coe_point c

theorem real_cosetLaw_add (c : F) (y : L) :
    (cosetLaw L s c).real (y + c) = gaussianWeight s (y + c) / rhoCoset s L c := by
  rw [cosetLaw_eq, PMF.real_map_of_injective _ (coe_add_injective L c), latticeGaussian_real h hs, sub_neg_eq_add,
    neg_neg]

theorem real_cosetLaw (hx : x - c ∈ L) : (cosetLaw L s c).real x = gaussianWeight s x / rhoCoset s L c := by
  simpa using real_cosetLaw_add h hs c ⟨_, hx⟩

/-- Sums against `D_(L + c, s)` as sums over the lattice. -/
theorem tsum_cosetLaw {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : F) (f : F → E) :
    ∑' x, (cosetLaw L s c).real x • f x = (rhoCoset s L c)⁻¹ • ∑' y : L, gaussianWeight s (y + c) • f (y + c) := by
  rw [← (coe_add_injective L c).tsum_eq (support_subset f), ← tsum_const_smul'']
  simp only [real_cosetLaw_add h hs, smul_smul, div_eq_inv_mul]

theorem summable_cosetLaw_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : F) (f : F → E) :
    (Summable fun x => (cosetLaw L s c).real x • f x) ↔ Summable fun y : L => gaussianWeight s (y + c) • f (y + c) := by
  rw [← (coe_add_injective L c).summable_iff fun x hx => by_contra fun e => hx (support_subset f e)]
  simp only [Function.comp_def, real_cosetLaw_add h hs, div_eq_inv_mul, mul_smul]
  refine ⟨fun H => (H.const_smul (rhoCoset s L c)).congr fun y => ?_, fun H => H.const_smul _⟩
  exact smul_inv_smul₀ (rhoCoset_pos h hs c).ne' _

theorem ex_cosetLaw (c : F) (f : F → ℝ) :
    (cosetLaw L s c).expectation f = (∑' y : L, gaussianWeight s (y + c) * f (y + c)) / rhoCoset s L c :=
  (tsum_cosetLaw h hs c f).trans (div_eq_inv_mul ..).symm

theorem pr_cosetLaw (c : F) (A : Set F) :
    (cosetLaw L s c).prob A = (∑' y : L, A.indicator (gaussianWeight s) (y + c)) / rhoCoset s L c := by
  simp only [← PMF.ex_indicator_one, ex_cosetLaw h hs, ← Set.indicator_mul_right _ (gaussianWeight s), Pi.one_apply,
    mul_one]

theorem pr_cosetLaw_eq_div (c : F) (A : Set F) :
    (cosetLaw L s c).prob A = gaussianMass s ({y | y - c ∈ L} ∩ A) / rhoCoset s L c := by
  rw [pr_cosetLaw h hs, tsum_indicator_gaussianWeight]

theorem mem_support_cosetLaw : x ∈ (cosetLaw L s c).support ↔ x - c ∈ L := by
  rw [PMF.mem_support_iff_real]
  refine ⟨fun hx => by_contra fun hx' => hx (real_cosetLaw_eq_zero ?_), fun hx => ?_⟩
  · rintro ⟨y, rfl⟩
    exact hx' (by simp)
  · exact real_cosetLaw h hs hx ▸ (div_pos (gaussianWeight_pos ..) (rhoCoset_pos h hs c)).ne'

/-- A distribution on `L + c` with probabilities proportional to `ρ_s` is `D_(L + c, s)`. -/
theorem eq_cosetLaw {μ : PMF F} {a : ℝ} (supp : ∀ x ∈ μ.support, x - c ∈ L)
    (prop : ∀ x, x - c ∈ L → μ.real x = a * gaussianWeight s x) : μ = cosetLaw L s c := by
  have zero {ν : PMF F} (supp : ∀ x ∈ ν.support, x - c ∈ L) {x} (hx : x - c ∉ L) : ν.real x = 0 := by
    simp [PMF.real, (ν.apply_eq_zero_iff x).2 fun h' => hx (supp x h')]
  have total : a * rhoCoset s L c = 1 := by
    rw [rhoCoset, ← tsum_mul_left, ← μ.hasSum_real.tsum_eq, ← (coe_add_injective L c).tsum_eq fun x hx =>
      ⟨⟨x - c, by_contra fun hx' => hx (zero supp hx')⟩, sub_add_cancel ..⟩]
    exact tsum_congr fun y => (prop _ (by simp)).symm
  refine PMF.ext_real fun x => ?_
  by_cases hx : x - c ∈ L
  · rw [prop x hx, real_cosetLaw h hs hx, eq_div_iff (rhoCoset_pos h hs c).ne', mul_right_comm, total, one_mul]
  · rw [zero supp hx, zero (fun _ => (mem_support_cosetLaw h hs).1) hx]

theorem cosetLaw_congr {c' : F} (hc : c - c' ∈ L) : cosetLaw L s c = cosetLaw L s c' :=
  have e (y) : y - c ∈ L ↔ y - c' ∈ L := by rw [← L.add_mem_iff_left hc, sub_add_sub_cancel]
  eq_cosetLaw h hs (fun y hy => (e y).1 ((mem_support_cosetLaw h hs).1 hy)) fun y hy =>
    (real_cosetLaw h hs ((e y).2 hy)).trans (div_eq_inv_mul ..)

theorem cosetLaw_add_mem (hx : x ∈ L) (c : F) : cosetLaw L s (c + x) = cosetLaw L s c :=
  cosetLaw_congr h hs (by simpa)

/-- The image under a map that multiplies all norms by `a`. -/
theorem map_cosetLaw {A : F →ₗ[ℝ] F'} {a : ℝ} (ha : 0 < a) (hA : ∀ x, ‖A x‖ = a * ‖x‖) (c : F) :
    (cosetLaw L s c).map A = cosetLaw (linearImage A L) (a * s) (A c) := by
  have inj : Function.Injective A := (injective_iff_map_eq_zero A).2 fun x h0 => by simpa [h0, ha.ne'] using hA x
  refine eq_cosetLaw (a := (rhoCoset s L c)⁻¹) (h.isLat_linearImage (by simp [LinearMap.ker_eq_bot.2 inj]))
    (mul_pos ha hs)
    (fun y hy => ?_) fun y ⟨x, hx, e⟩ => ?_
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact ⟨x - c, (mem_support_cosetLaw h hs).1 hx, map_sub ..⟩
  · obtain rfl : y = A (x + c) := by rw [map_add]; exact (sub_eq_iff_eq_add.1 e.symm)
    rw [PMF.real_map_of_injective _ inj, real_cosetLaw_add h hs c ⟨x, hx⟩,
      gaussianWeight_eq_gaussianWeight (x := x + c) ha.ne' (by rw [hA, abs_of_pos ha]), div_eq_inv_mul]

theorem map_smul_cosetLaw {a : ℝ} (ha : 0 < a) (c : F) :
    (cosetLaw L s c).map (a • ·) = cosetLaw (a • L) (a * s) (a • c) :=
  map_cosetLaw h hs (A := LinearMap.lsmul ℝ F a) ha (fun x => by simp [norm_smul, abs_of_pos ha]) c

/-- Under `D_(L + c, s)` the component orthogonal to `L` is constant. -/
theorem ex_cosetLaw_proj (c : F) (f : F → ℝ) :
    (cosetLaw L s c).expectation f = (cosetLaw L s ((linearSpan L).starProjection c)).expectation fun z =>
      f (z + (linearSpan L)ᗮ.starProjection c) := by
  rw [ex_cosetLaw h hs, ex_cosetLaw h hs, rhoCoset_eq_mul_proj]
  simp only [gaussianWeight_add_split s c, mul_assoc, tsum_mul_left, add_assoc,
    starProjection_add_starProjection_orthogonal]
  exact mul_div_mul_left _ _ (gaussianWeight_pos ..).ne'

/-- A component of the center that is orthogonal to the span of the lattice is constant. -/
theorem ex_cosetLaw_add {b : F} (hc : c ∈ linearSpan L) (hb : b ∈ (linearSpan L)ᗮ) (f : F → ℝ) :
    (cosetLaw L s (c + b)).expectation f = (cosetLaw L s c).expectation fun x => f (x + b) := by
  rw [ex_cosetLaw_proj h hs, map_add, map_add, starProjection_eq_self_iff.2 hc, starProjection_eq_self_iff.2 hb,
    starProjection_orthogonal_apply_eq_zero hc, (starProjection_apply_eq_zero_iff _).2 hb, add_zero, zero_add]

theorem pr_cosetLaw_proj (c : F) (A : Set F) :
    (cosetLaw L s c).prob A =
      (cosetLaw L s ((linearSpan L).starProjection c)).prob {z | z + (linearSpan L)ᗮ.starProjection c ∈ A} := by
  rw [← PMF.ex_indicator_one, ← PMF.ex_indicator_one, ex_cosetLaw_proj h hs]
  rfl

theorem Mild.summable_cosetLaw {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : F → E}
    (hf : Mild f) (c : F) : Summable fun x => (cosetLaw L s c).real x • f x :=
  (summable_cosetLaw_iff h hs c f).2 (hf.summable_coset h hs c)

variable [MeasurableSpace F] [BorelSpace F]

theorem lintegral_cosetLaw (c : F) (f : F → ENNReal) :
    ∫⁻ x, f x ∂(cosetLaw L s c).toMeasure =
      ∑' y : L, .ofReal (gaussianWeight s (y + c)) * (ENNReal.ofReal (rhoCoset s L c))⁻¹ * f (y + c) := by
  have e (x) : cosetLaw L s c x = .ofReal ((cosetLaw L s c).real x) :=
    (PMF.ofReal_real _ _).symm
  simp only [← PMF.mix_dirac, PMF.lintegral_mix, lintegral_dirac]
  rw [← (coe_add_injective L c).tsum_eq fun x hx => by_contra fun hx' =>
    hx (by simp only [e, real_cosetLaw_eq_zero hx', ENNReal.ofReal_zero, zero_mul])]
  simp only [e, real_cosetLaw_add h hs, ENNReal.ofReal_div_of_pos (rhoCoset_pos h hs c)]
  rfl

omit hs in
theorem measurable_rhoCoset (s : ℝ) : Measurable (rhoCoset s L) :=
  have := h
  Measurable.tsum fun y => by fun_prop

theorem measurable_latticeGaussian (y : L) : Measurable fun c => latticeGaussian L s c y := by
  have e (c) : latticeGaussian L s c y = .ofReal (gaussianWeight s (y - c) / rhoCoset s L (-c)) := by
    rw [← latticeGaussian_real h hs, PMF.ofReal_real]
  simp only [e]
  exact (Measurable.div (by fun_prop) ((measurable_rhoCoset h s).comp measurable_neg)).ennreal_ofReal

end QL

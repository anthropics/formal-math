/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P02.Haar.Compare
import QL.Lattice.Geometry.Transference
import QL.Lattice.Haar.Siegel
public import QL.P02.Haar.Lattices
import QL.Num.Logs.Basic
import QL.Lattice.Euclid.Sub.Primitive
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! # Paper 2, Section 13.4 and Corollary 16.6: typical lattices, perturbed Haar-random lattices -/

public section

namespace QL.P02

open Euclid Module Real Submodule MeasureTheory ProbabilityTheory Matrix End Haar
open scoped ENNReal Matrix.Norms.L2Operator Pointwise

variable {n : ℕ}

namespace Rand

variable {μ : Measure (LatticeSpace n)} {H : IMat n} {T : RMat n}

/-! ## Typical lattices are eligible -/

theorem InRange.det_pos (h : InRange H) : 0 < H.det := by
  linarith [h.1, show (0 : ℤ) < dilation n ^ n by positivity]

theorem InRange.det_ne (h : InRange H) : (realM H).det ≠ 0 := det_realM_ne h.det_pos.ne'

theorem InRange.cast (h : InRange H) : (dilation n ^ n : ℝ) < 2 * H.det ∧ (H.det : ℝ) < 2 * dilation n ^ n :=
  ⟨mod_cast h.1, mod_cast h.2⟩

/-- The bounds for the index give `2^(-1/n) S < nd ℒ < 2^(1/n) S`. -/
theorem InRange.nd_mem (hn : 1 ≤ n) (h : InRange H) :
    dilation n / 2 ^ (n : ℝ)⁻¹ < normalizedDet (latI H) ∧ normalizedDet (latI H) < 2 ^ (n : ℝ)⁻¹ * dilation n := by
  have power : normalizedDet (latI H) ^ n = H.det := by
    rw [nd_latI_pow h.det_pos.ne', abs_of_pos (Int.cast_pos.2 h.det_pos)]
  logs [h.cast, nd_latI_pos h.det_pos.ne']

/-- Banaszczyk's transference theorem (Fact 2.1 (e)), in the form in which it is used. -/
private theorem lam_le_of_le_lam_dual (hn : 1 ≤ n) {Λ : Submodule ℤ (Vec (Fin n))} (full : IsFullRankLattice Λ) {a : ℝ}
    (ha : 0 < a) (long : √n / (10 * a) ≤ successiveMinimum (dual Λ) 1) : successiveMinimum Λ n ≤ 10 * √n * a := by
  obtain ⟨-, -, transference⟩ := minkowski_transference full.isLattice (hn.trans full.rk_eq_fin.ge)
  rw [full.rk_eq_fin] at transference
  grw [← long] at transference
  logs [lam_pos full.isLattice hn full.rk_eq_fin.ge]

/-- An LLL-reduced basis has Gram-Schmidt norms at most `2^((n-1)/2) λ_n` (Fact 2.1 (a)), so at most `2^n a` if
`λ_n ≤ 10 √n a`. -/
private theorem gsOf_redOf_le_of_le (hn : nZero ≤ n) {B : QMat n} (hB : B.det ≠ 0) {a : ℝ} (ha : 0 ≤ a)
    (le : successiveMinimum (Common.latticeOf B) n ≤ 10 * √n * a) : gsOf (redOf B) ≤ 2 ^ n * a := by
  have factor : √2 ^ (n - 1) * (10 * √n) ≤ (2 : ℝ) ^ n := by logs [large_real hn]
  grw [(reduces_redOf hB).gsOf_le (one_le_of_large hn) hB, le, ← mul_assoc, factor]

/-- The first sentence of Lemma 13.7. -/
theorem Typical.eligible (hn : nZero ≤ n) (h : Typical H) : Eligible H ∧
    successiveMinimum (latI H) n ≤ 11 * √n * normalizedDet (latI H) ∧ successiveMinimum (Euclid.dual (latI H)) n ≤
      11 * √n / normalizedDet (latI H) := by
  have one := one_le_of_large hn
  have full := full_latI h.hnf.det_ne_zero
  have basis := det_ratM_ne h.hnf.det_ne_zero
  have nd_pos := full.isLattice.nd_pos
  have primal : successiveMinimum (latI H) n ≤ 10 * √n * dilation n :=
    lam_le_of_le_lam_dual one full (by positivity) h.le_lam_dual
  have dual : successiveMinimum (Euclid.dual (latI H)) n ≤ 10 * √n * (dilation n : ℝ)⁻¹ := by
    refine lam_le_of_le_lam_dual one full.dual (by positivity) ?_
    rw [full.isLattice.dual_dual]
    exact le_of_eq_of_le (by field_simp) h.le_lam
  obtain ⟨lower, upper⟩ := h.range.nd_mem one
  rw [div_lt_iff₀' (by positivity)] at lower
  grw [two_rpow_inv_le hn] at lower upper
  refine ⟨⟨h.hnf, h.range, ?_, ?_⟩, ?_, ?_⟩
  · exact gsOf_redOf_le_of_le hn basis (by positivity) (by rwa [lat_ratM])
  · exact gsOf_redOf_le_of_le hn (by simpa using basis) (by positivity) (by rwa [← dual_latI h.hnf.det_ne_zero])
  · exact primal.trans (by logs)
  · exact dual.trans (by logs)

/-! ## The probability of typical lattices -/

/-- `t = (1 + 2^(1-5n)) √n / 10` -/
private noncomputable abbrev radius (n : ℕ) : ℝ := (1 + 2 * 2⁻¹ ^ (5 * n)) * (√n / 10)

section
variable (hn : nZero ≤ n)
include hn

/-- `ℒ` is typical if `‖T - Id‖ ≤ 2^(-5n)`, `λ₁(Y) ≥ t` and `λ₁(Y^*) ≥ t`. -/
private theorem short_of_not_typical (hnf : IsHermiteForm H) (range : InRange H) (h : ¬Typical H)
    (hT : ‖T - 1‖ ≤ 2⁻¹ ^ (5 * n)) : perturb H T ∈ shortLats n (radius n) := by
  have one := one_le_of_large hn
  have small := inv_pow_le_of_large hn (i := 5 * n) (by omega)
  have error_pos : (0 : ℝ) < 2⁻¹ ^ (5 * n) := by positivity
  have nonsingular := det_ne_zero_of_near_one hT (by linarith)
  have norm := norm_le_of_near_one hT
  have norm_inv := norm_inv_le_of_near_one hT (by linarith)
  have basis := det_perturb_ne range.det_ne nonsingular
  have pos : 0 < (perturb H T).1 := abs_pos.2 basis
  have hS : (0 : ℝ) < dilation n := by positivity
  have full := isFullRankLattice_latM (det_mul T _ ▸ mul_ne_zero nonsingular basis)
  have image : latI H = (dilation n : ℝ) • latM (T * (T⁻¹ * ((dilation n : ℝ)⁻¹ • realM H))) := by
    rw [mul_nonsing_inv_cancel_left _ _ nonsingular.isUnit, ← latM_smul, smul_inv_smul₀ hS.ne']
  by_cases primal : dilation n * √n / 10 ≤ successiveMinimum (latI H) 1
  · have short := not_le.1 fun dual => h ⟨hnf, range, lat_ratM H ▸ primal, lat_ratM H ▸ dual⟩
    rw [image, dual_smul hS.ne', lam_smul full.dual.isLattice, abs_of_pos (inv_pos.2 hS), div_mul_eq_div_div,
      inv_mul_eq_div, div_lt_div_iff_of_pos_right hS] at short
    refine .inr ⟨pos, ?_⟩
    rw [perturb, lat_toLats one basis]
    exact (lam_dual_latM_le nonsingular basis (by linarith)).trans_lt (mul_lt_mul_of_pos_left short (by positivity))
  · have stretch : (1 - 2⁻¹ ^ (5 * n) : ℝ)⁻¹ ≤ 1 + 2 * 2⁻¹ ^ (5 * n) := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    rw [image, lam_smul full.isLattice, abs_of_pos hS, mul_div_assoc, mul_le_mul_iff_right₀ hS, not_le] at primal
    refine .inl ⟨pos, ?_⟩
    rw [perturb, lat_toLats one basis]
    exact (lam_latM_le nonsingular basis (norm_inv.trans stretch)).trans_lt
      (mul_lt_mul_of_pos_left primal (by positivity))

/-- `(2πe/n)^(n/2) t^n ≤ 2 · 0.414^n` -/
private theorem ball_le : (√(2 * π * exp 1 / n) * radius n) ^ n ≤ 2 * 0.414 ^ n := by
  refine (pow_le_pow_left₀ (by positivity) ?_ n).trans (le_mul_of_one_le_left (by positivity) one_le_two)
  have one := one_le_of_large hn
  have root : √(2 * π * exp 1) ≤ 4.1353 := by interval
  rw [sqrt_div (by positivity)]
  calc √(2 * π * exp 1) / √n * radius n = √(2 * π * exp 1) * (1 + 2 * 2⁻¹ ^ (5 * n)) / 10 := by field_simp
    _ ≤ 4.1353 * (1 + 2 * 10⁻¹ ^ 30) / 10 := by grw [root, inv_pow_le_of_large hn (by omega)]
    _ ≤ 0.414 := by norm_num

private theorem noise_error_le : exp (-3 ^ n : ℝ) ≤ 2⁻¹ ^ (4 * n) :=
  (exp_neg_three_pow_le hn).trans (half_pow_le (by omega))

private theorem sum_le : 4 * 0.414 ^ n + 2⁻¹ ^ (4 * n) + exp (-3 ^ n) ≤ (2 : ℝ) ^ (-1.2 * n : ℝ) := by
  grw [noise_error_le hn]
  logs [large_real hn]

/-- A lattice that is not typical is moved into `shortLats` by most `T`. -/
private theorem pr_not_typical_le :
    (WnZ n).prob {H | Typical H}ᶜ ≤ (perturbed n).real (shortLats n (radius n)) + exp (-3 ^ n) := by
  have short := measurableSet_shortLats (one_le_of_large hn) (radius n)
  have bounded (H : IMat n) : ((noiseMeasure n).map (perturb H)).real (shortLats n (radius n)) ∈ Set.Icc 0 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [PMF.real_mix _ _ short, ← PMF.ex_indicator_one]
  refine PMF.ex_le_ex_add fun H hH => Set.indicator_apply_le' (fun atypical => ?_) fun _ => by positivity
  obtain ⟨hnf, range⟩ := (mem_support_WnZ (one_le_of_large hn)).1 hH
  rw [map_measureReal_apply (measurable_perturb H) short, Pi.one_apply, ← probReal_univ (μ := noiseMeasure n)]
  grw [← noise_far hn, ← measureReal_union_le]
  exact measureReal_mono fun T _ => (le_or_gt _ _).imp_left (short_of_not_typical hn hnf range atypical)

/-- `1 - 𝒲_n(𝒯_n) ≤ 4 · 0.414^n + 2^(-4n) + e^(-3^n)` -/
private theorem pr_compl_typical_le : (WnZ n).prob {H | Typical H}ᶜ ≤ 4 * 0.414 ^ n + 2⁻¹ ^ (4 * n) + exp (-3 ^ n) := by
  obtain ⟨μ, hμ⟩ := exists_isHaarRandom n
  obtain ⟨scaled, prob, det⟩ := haarScaled_omegaMeasure hμ
  have one := one_le_of_large hn
  have rare := HaarScaled.real_shortLats_le (le_trans (by decide) hn) scaled det (show 0 < radius n by positivity)
  grw [ball_le hn] at rare
  have compare := (perturbed n).real_le_add_tv (omegaMeasure μ) (measurableSet_shortLats one (radius n))
  linarith [pr_not_typical_le hn, tv_perturb_le hn hμ]

end

/-- PAPER. P02 Lemma 13.7. -/
theorem typicalLattices (hn : nZero ≤ n) : (∀ H : IMat n, Typical H → Eligible H ∧
      successiveMinimum (latI H) n ≤ 11 * √n * normalizedDet (latI H) ∧ successiveMinimum (Euclid.dual (latI H)) n ≤
        11 * √n / normalizedDet (latI H)) ∧
    1 - 2 ^ (-1.2 * n : ℝ) ≤ (WnZ n).prob {H | Typical H} := by
  refine ⟨fun _ => Typical.eligible hn, ?_⟩
  have atypical := (pr_compl_typical_le hn).trans (sum_le hn)
  rw [PMF.pr_compl] at atypical
  linarith

/-- The second sentence of Lemma 13.7. -/
theorem le_pr_typical (hn : nZero ≤ n) : 1 - 2 ^ (-1.2 * n : ℝ) ≤ (WnZ n).prob {H | Typical H} := (typicalLattices hn).2

/-! ## Corollary 16.6: perturbed Haar-random lattices -/

instance : MeasurableSingletonClass (QMat n) := inferInstanceAs (MeasurableSingletonClass (Fin n → Fin n → ℚ))

instance : StandardBorelSpace (RMat n) := inferInstanceAs (StandardBorelSpace (Fin n → Fin n → ℝ))

@[fun_prop] theorem measurable_matR : Measurable (matR : QMat n → RMat n) := .of_discrete

/-- The values of `(Y, T, Θ)`. -/
private abbrev Triple (n : ℕ) : Type := Lats n × RMat n × QMat n

/-- `Θ` is a basis of `T Y`, and `‖T - Id‖ ≤ 2^(-5n)`. -/
private structure Fits (z : Triple n) : Prop where
  pos : 0 < z.1.1
  near : ‖z.2.1 - 1‖ ≤ 2⁻¹ ^ (5 * n)
  basis : ∃ R : IMat n, IsUnit R.det ∧ matR z.2.2 = z.2.1 * bas z.1 * realM R

private theorem measurableSet_fits : MeasurableSet {z : Triple n | Fits z} := by
  have parts : {z : Triple n | Fits z} = {z | 0 < z.1.1} ∩ {z | ‖z.2.1 - 1‖ ≤ 2⁻¹ ^ (5 * n)} ∩
      ⋃ R : IMat n, ⋃ _ : IsUnit R.det, {z | matR z.2.2 = z.2.1 * bas z.1 * realM R} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    exact ⟨fun h => ⟨⟨h.pos, h.near⟩, h.basis⟩, fun ⟨⟨pos, near⟩, basis⟩ => ⟨pos, near, basis⟩⟩
  rw [parts]
  refine .inter (.inter ?_ ?_) (.iUnion fun R => .iUnion fun _ => ?_)
  · exact measurableSet_lt measurable_const (by fun_prop)
  · exact measurableSet_le (by fun_prop) measurable_const
  · exact measurableSet_eq_fun (by fun_prop) (by fun_prop)

private theorem det_ne_of_near (hn : 1 ≤ n) (hT : ‖T - 1‖ ≤ 2⁻¹ ^ (5 * n)) : T.det ≠ 0 :=
  det_ne_zero_of_near_one hT (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))

private theorem Fits.spec (hn : 1 ≤ n) {z : Triple n} (h : Fits z) : Common.HasIndependentColumns z.2.2 ∧
    Common.latticeOf z.2.2 = z.1.lat.map ((Matrix.toEuclideanLin z.2.1).restrictScalars ℤ) := by
  obtain ⟨R, unit, e⟩ := h.basis
  constructor
  · rw [Common.isBasis_iff_det, ← det_map_ne_zero (f := Rat.castHom ℝ) Rat.cast_injective, ← matR, e]
    simp [det_ne_of_near hn h.near, det_bas_ne hn h.pos, det_realM_ne unit.ne_zero]
  · change latM (matR z.2.2) = linearImage (lin z.2.1) z.1.lat
    rw [e, latM_mul_unit _ unit, latM_mul, latM_bas]

/-- The pair `(T'', Θ'')` for the exceptional case, as a measurable function of the lattice: `Θ''` is the first matrix
in an enumeration of `ℚ^(n × n)` with `‖Θ'' B₀⁻¹ - Id‖ ≤ 2^(-5n)`, and `T'' = Θ'' B₀⁻¹`. -/
private theorem exists_fits (hn : 1 ≤ n) :
    ∃ g : Lats n → RMat n × QMat n, Measurable g ∧ ∀ Y, 0 < Y.1 → Fits (Y, g Y) := by
  obtain ⟨enum, surjective⟩ := exists_surjective_nat (QMat n)
  let Good (Y : Lats n) (k : ℕ) : Prop := Y.1 ≤ 0 ∨ ‖matR (enum k) * (bas Y)⁻¹ - 1‖ ≤ 2⁻¹ ^ (5 * n)
  have dense : DenseRange (matR : QMat n → RMat n) :=
    DenseRange.piMap fun _ => DenseRange.piMap fun _ => Rat.denseRange_cast
  have exists_good (Y : Lats n) : ∃ k, Good Y k := by
    rcases le_or_gt Y.1 0 with h | h
    · exact ⟨0, .inl h⟩
    have isOpen : IsOpen {A : RMat n | ‖A * (bas Y)⁻¹ - 1‖ < 2⁻¹ ^ (5 * n)} := isOpen_lt (by fun_prop) continuous_const
    obtain ⟨Θ, hΘ⟩ := dense.exists_mem_open isOpen ⟨bas Y, by simp [mul_nonsing_inv _ (det_bas_ne hn h).isUnit]⟩
    obtain ⟨k, rfl⟩ := surjective Θ
    exact ⟨k, .inr (le_of_lt hΘ)⟩
  have first : Measurable fun Y => enum (Nat.find (exists_good Y)) :=
    Measurable.of_discrete.comp <| measurable_find exists_good fun k =>
      (measurableSet_le measurable_fst measurable_const).union
        (measurableSet_le (f := fun Y => ‖matR (enum k) * (bas Y)⁻¹ - 1‖) (by fun_prop) measurable_const)
  obtain ⟨Θ, hΘ, close⟩ : ∃ Θ : Lats n → QMat n, Measurable Θ ∧
      ∀ Y, Y.1 ≤ 0 ∨ ‖matR (Θ Y) * (bas Y)⁻¹ - 1‖ ≤ 2⁻¹ ^ (5 * n) := ⟨_, first, fun Y => Nat.find_spec (exists_good Y)⟩
  refine ⟨fun Y => (matR (Θ Y) * (bas Y)⁻¹, Θ Y), by fun_prop,
    fun Y h => ⟨h, (close Y).resolve_left h.not_ge, 1, by simp, ?_⟩⟩
  rw [realM, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one,
    nonsing_inv_mul_cancel_right _ _ (det_bas_ne hn h).isUnit]

private theorem measurableSet_snd_snd (A : Set (QMat n)) : MeasurableSet {z : Triple n | z.2.2 ∈ A} :=
  measurable_snd.snd (MeasurableSet.of_discrete (s := A))

private theorem real_snd_snd (P : Measure (Triple n)) (A : Set (QMat n)) :
    P.snd.snd.real A = P.real {z | z.2.2 ∈ A} := by
  rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd measurable_snd]
  exact map_measureReal_apply measurable_snd.snd .of_discrete

/-- The replacement of `(T', Θ')` in the exceptional case. -/
private theorem exists_perturbed_le (hn : 1 ≤ n) (hμ : IsHaarRandom μ) {P : Measure (Triple n)} [IsProbabilityMeasure P]
    (fst : P.fst = omegaMeasure μ) :
    ∃ ν : PMF (QMat n), End.Perturbed ν ∧ ∀ A, ν.prob A ≤ P.real {z | z.2.2 ∈ A} + P.real {z | Fits z}ᶜ := by
  classical
  obtain ⟨scaled, -, det⟩ := haarScaled_omegaMeasure hμ
  obtain ⟨g, hg, fits⟩ := exists_fits hn
  let mend (z : Triple n) : Triple n := if Fits z then z else (z.1, g z.1)
  have measurable : Measurable mend := .ite measurableSet_fits measurable_id (by fun_prop)
  have mend_fst : Prod.fst ∘ mend = Prod.fst := funext fun z => by simp [mend, apply_ite Prod.fst]
  have mend_fits (z : Triple n) (pos : 0 < z.1.1) : Fits (mend z) := by
    unfold mend
    split_ifs with h
    exacts [h, fits z.1 pos]
  have fst' : (P.map mend).fst = omegaMeasure μ := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable, mend_fst, ← Measure.fst, fst]
  have det' : ∀ᵐ z ∂P.map mend, z.1.1 ∈ Set.Ioo (1 / 2 : ℝ) 2 := ae_of_ae_map measurable_fst.aemeasurable (fst' ▸ det :)
  have fits' : ∀ᵐ z ∂P.map mend, Fits z := by
    rw [ae_map_iff measurable.aemeasurable measurableSet_fits]
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (fst ▸ det :)] with z hz
    exact mend_fits z (one_half_pos.trans hz.1)
  refine ⟨(P.map mend).snd.snd.toPMF,
    ⟨P.map mend, inferInstance, fst' ▸ scaled, ?_, (Measure.toPMF_toMeasure _).symm⟩, fun A => ?_⟩
  · filter_upwards [det', fits'] with z range h using ⟨range, h.near, h.spec hn⟩
  · rw [← PMF.real_toMeasure _ .of_discrete, Measure.toPMF_toMeasure, real_snd_snd,
      map_measureReal_apply measurable (measurableSet_snd_snd A)]
    refine le_trans (measureReal_mono fun z hz => (em (Fits z)).imp_left fun h => ?_) (measureReal_union_le _ _)
    simpa [mend, h] using hz

/-- Perturbed Haar-random lattices exist in every dimension. -/
theorem exists_perturbed_any (hn : 1 ≤ n) : ∃ ν : PMF (QMat n), End.Perturbed ν := by
  obtain ⟨μ, hμ⟩ := exists_isHaarRandom n
  obtain ⟨-, prob, -⟩ := haarScaled_omegaMeasure hμ
  exact (exists_perturbed_le hn hμ (P := (omegaMeasure μ).prod (.dirac 0)) Measure.fst_prod).imp fun _ h => h.1

/-- `(Y, T, S⁻¹ HNF(ℒ))` -/
private noncomputable def triple (H : IMat n) (T : RMat n) : Triple n := (perturb H T, T, (dilation n : ℚ)⁻¹ • ratM H)

@[fun_prop] private theorem measurable_triple (H : IMat n) : Measurable (triple H) := by
  unfold triple
  fun_prop

private theorem fits_triple (hn : 1 ≤ n) (hH : InRange H) (hT : ‖T - 1‖ ≤ 2⁻¹ ^ (5 * n)) : Fits (triple H T) := by
  have nonsingular := det_ne_of_near hn hT
  have basis := det_perturb_ne hH.det_ne nonsingular
  have pos : 0 < (perturb H T).1 := abs_pos.2 basis
  have cast : matR ((dilation n : ℚ)⁻¹ • ratM H) = (dilation n : ℝ)⁻¹ • realM H := by
    rw [matR, map_smul_ringHom, map_intCast_map, map_inv₀, map_natCast]
  refine ⟨pos, hT, (latM_eq_iff ?_ ?_).1 ?_⟩ <;> simp only [triple, cast]
  · simp [nonsingular, det_bas_ne hn pos]
  · exact right_ne_zero_of_mul (det_mul T⁻¹ _ ▸ basis)
  · rw [latM_mul, latM_bas, perturb, lat_toLats hn basis, ← latM_mul,
      mul_nonsing_inv_cancel_left _ _ nonsingular.isUnit]

/-- The distribution of `(Y, T, S⁻¹ HNF(ℒ))`. -/
private noncomputable def joint (n : ℕ) : Measure (Triple n) := (WnZ n).mix fun H => (noiseMeasure n).map (triple H)

private instance : IsProbabilityMeasure (joint n) := by
  unfold joint
  infer_instance

private theorem joint_fst : (joint n).fst = perturbed n := by
  simp only [Measure.fst, joint, PMF.map_mix _ _ measurable_fst, Measure.map_map measurable_fst (measurable_triple _)]
  rfl

private theorem joint_snd_snd : (joint n).snd.snd = ((WnZ n).map fun H => (dilation n : ℚ)⁻¹ • ratM H).toMeasure := by
  rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd measurable_snd, joint,
    PMF.map_mix _ _ (by fun_prop), PMF.toMeasure_map_eq_mix_dirac]
  refine PMF.mix_congr fun H _ => ?_
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  exact (Measure.map_const _ _).trans (measure_univ (μ := noiseMeasure n) ▸ one_smul ..)

private theorem joint_not_fits (hn : nZero ≤ n) : (joint n).real {z | Fits z}ᶜ ≤ 2⁻¹ ^ (4 * n) := by
  have bounded (H : IMat n) : ((noiseMeasure n).map (triple H)).real {z | Fits z}ᶜ ∈ Set.Icc 0 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [joint, PMF.real_mix _ _ measurableSet_fits.compl]
  refine PMF.ex_le fun H hH => ?_
  grw [map_measureReal_apply (measurable_triple H) measurableSet_fits.compl, ← noise_error_le hn, ← noise_far hn]
  exact measureReal_mono fun T hT =>
    not_le.1 fun near => hT (fits_triple (one_le_of_large hn) ((mem_support_WnZ (one_le_of_large hn)).1 hH).2 near)

/-- The proof of Corollary 16.6. The pair `(T', ℒ')` is drawn from the conditional distribution given `Y' ∼ μ_ω`;
`ν'` is the distribution of `S⁻¹ HNF(ℒ')`, and `ν` that of the basis after the replacement in the exceptional case. -/
theorem exists_perturbed (hn : nZero ≤ n) :
    ∃ ν ν' : PMF (QMat n), End.Perturbed ν ∧ ν.totalVariation ν' ≤ 2 * 2⁻¹ ^ (4 * n) ∧
    ν'.totalVariation ((WnZ n).map fun H => (dilation n : ℚ)⁻¹ • ratM H) ≤ 2⁻¹ ^ (4 * n) := by
  obtain ⟨μ, hμ⟩ := exists_isHaarRandom n
  obtain ⟨-, prob, -⟩ := haarScaled_omegaMeasure hμ
  let P := omegaMeasure μ ⊗ₘ (joint n).condKernel
  have close : P.totalVariation (joint n) ≤ 2⁻¹ ^ (4 * n) := by
    calc P.totalVariation (joint n) = P.totalVariation (perturbed n ⊗ₘ (joint n).condKernel) := by
          rw [← joint_fst, Measure.disintegrate]
      _ ≤ (omegaMeasure μ).totalVariation (perturbed n) := by
        simp only [P, Measure.compProd_eq_comp_prod]
        exact Measure.tv_bind_le _ _ (Kernel.measurable _)
      _ ≤ 2⁻¹ ^ (4 * n) := (Measure.tv_comm ..).trans_le (tv_perturb_le hn hμ)
  obtain ⟨ν, perturbed, le⟩ := exists_perturbed_le (one_le_of_large hn) hμ (P := P) (Measure.fst_compProd ..)
  have exceptional : P.real {z | Fits z}ᶜ ≤ 2 * 2⁻¹ ^ (4 * n) := by
    linarith [P.real_le_add_tv (joint n) measurableSet_fits.compl, joint_not_fits hn]
  have law (A) : P.snd.snd.toPMF.prob A = P.real {z | z.2.2 ∈ A} := by
    rw [← PMF.real_toMeasure _ .of_discrete, Measure.toPMF_toMeasure, real_snd_snd]
  refine ⟨ν, P.snd.snd.toPMF, perturbed, PMF.tv_le_of_pr _ _ fun A => ?_, PMF.tv_le_of_pr _ _ fun A => ?_⟩
  · linarith [le A, law A]
  · have bases := P.real_le_add_tv (joint n) (measurableSet_snd_snd A)
    rw [← real_snd_snd (joint n), joint_snd_snd, PMF.real_toMeasure _ .of_discrete] at bases
    linarith [law A]

end Rand

open Rand

private theorem upToScaling_iff_of_finrank {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Submodule ℤ E} {k : ℕ} (e : finrank ℝ E = k) :
    UpToScaling P Y ↔ ∃ (μ : Measure (LatticeSpace k)) (ι : Vec (Fin k) →ₗᵢ[ℝ] E) (v : Ω → ℝ) (x : Ω → LatticeSpace k),
      IsHaarRandom μ ∧ Measurable v ∧ Measurable x ∧ (∀ ω, 0 < v ω ∧ Y ω = place ι (v ω) (x ω)) ∧
        P.map (fun ω => (v ω, x ω)) = (P.map v).prod μ := by
  subst e
  rfl

/-- An isometry of `ℝ^n` preserves the distribution `μ_n`. -/
private theorem exists_isometry (hn : 1 ≤ n) {μ : Measure (LatticeSpace n)} (hμ : IsHaarRandom μ)
    (ι : Vec (Fin n) →ₗᵢ[ℝ] Vec (Fin n)) :
    ∃ τ : LatticeSpace n → LatticeSpace n,
      MeasurePreserving τ μ μ ∧ ∀ x, lattice (τ x) = linearImage ι.toLinearMap (lattice x) := by
  obtain ⟨T, hT⟩ := Matrix.toEuclideanLin.surjective ι.toLinearMap
  have det : T.det ≠ 0 := LinearMap.det_toLpLin 2 T ▸ mt LinearMap.det_eq_zero_iff_ker_ne_bot.1
    (not_not.2 (LinearMap.ker_eq_bot.2 (show Function.Injective (toEuclideanLin T) from hT ▸ ι.injective)))
  have volume := covol_place hn ι one_pos (1 : SL n)
  rw [place, one_rpow, one_smul, ← hT, ((isFullRankLattice_lattice _).linearImage_lin det).2, covol_lattice,
    mul_one] at volume
  exact hT ▸ hμ.exists_linearImage volume

/-- PAPER. P02 Definition 13.3, a tie between notions, not printed: a random lattice in `ℝ^n` is Haar-random up to
scaling if and only if it is the lattice of a random point whose distribution is `HaarScaled`. -/
theorem upToScaling_iff (hn : 1 ≤ n) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Submodule ℤ (Vec (Fin n))} : UpToScaling P Y ↔
      ∃ X : Ω → Lats n, Measurable X ∧ HaarScaled (P.map X) ∧ ∀ ω, 0 < (X ω).1 ∧ (X ω).lat = Y ω := by
  rw [upToScaling_iff_of_finrank finrank_euclideanSpace_fin]
  constructor
  · rintro ⟨μ, ι, v, x, hμ, hv, hx, placed, law⟩
    have prob := hμ.isProbability
    obtain ⟨τ, preserving, image⟩ := exists_isometry hn hμ ι
    have hτ := preserving.measurable
    refine ⟨fun ω => (v ω, τ (x ω)), by fun_prop, ⟨P.map v, μ, inferInstance, ?_, hμ, ?_⟩,
      fun ω => ⟨(placed ω).1, ?_⟩⟩
    · rw [Measure.map_apply hv measurableSet_Iic]
      exact measure_eq_zero_iff_ae_notMem.2 (.of_forall fun ω => (placed ω).1.not_ge)
    · calc P.map (fun ω => (v ω, τ (x ω))) = (P.map fun ω => (v ω, x ω)).map (Prod.map id τ) :=
            (Measure.map_map (measurable_id.prodMap hτ) (hv.prodMk hx)).symm
        _ = (P.map v).prod μ := by
            rw [law, ← Measure.map_prod_map _ _ measurable_id hτ, Measure.map_id, preserving.map_eq]
    · rw [(placed ω).2, Lats.lat, image, place, linearImage, linearImage, ← Submodule.map_comp]
      rfl
  · rintro ⟨X, hX, ⟨ν, μ, hν, -, hμ, product⟩, lattice⟩
    have prob := hμ.isProbability
    have dets : P.map (fun ω => (X ω).1) = ν := by
      rw [← Measure.fst_prod (μ := ν) (ν := μ), ← product, Measure.fst, Measure.map_map measurable_fst hX]
      rfl
    exact ⟨μ, .id, fun ω => (X ω).1, fun ω => (X ω).2, hμ, hX.fst, hX.snd,
      fun ω => ⟨(lattice ω).1, (lattice ω).2.symm⟩, dets ▸ product⟩

/-- PAPER. P02 Definition 16.5; P03 Definition 4.3, a tie between notions, not printed: a law that is `End.Perturbed` is
the law of `Θ` for random variables that satisfy `Haar.Perturbed`. -/
theorem End.Perturbed.exists_variables (hn : 1 ≤ n) {ν : PMF (QMat n)} (h : End.Perturbed ν) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : Ω → _) (T : Ω → _) (Θ : Ω → QMat n),
      Haar.Perturbed P Y T Θ ∧ ∀ B, P (Θ ⁻¹' {B}) = ν B := by
  obtain ⟨P, hP, scaled, good, law⟩ := h
  obtain ⟨N, bad, hN, null⟩ := exists_measurable_superset_of_null (ae_iff.1 good)
  have spec (z : ↥Nᶜ) := not_not.1 fun h => z.2 (bad h)
  choose det near basis lattice using spec
  have pos (z : ↥Nᶜ) : 0 < z.1.1.1 := one_half_pos.trans (det z).1
  let Q : Measure ↥Nᶜ := P.comap Subtype.val
  have back : Q.map Subtype.val = P := by
    rw [(MeasurableEmbedding.subtype_coe hN.compl).map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 null)
  have push {β : Type} [MeasurableSpace β] {f : _ → β} (hf : Measurable f) : Q.map (fun z => f z.1) = P.map f := by
    rw [← back, Measure.map_map hf measurable_subtype_coe]
    rfl
  have bases : Measurable fun z : ↥Nᶜ => z.1.2.2 := by fun_prop
  have prob : IsProbabilityMeasure Q := ⟨by
    rw [← Set.preimage_univ (f := Subtype.val), ← Measure.map_apply measurable_subtype_coe .univ, back, measure_univ]⟩
  have shape : HaarScaled (Q.map fun z => z.1.1) := (push measurable_fst).symm ▸ scaled
  refine ⟨↥Nᶜ, inferInstance, Q, fun z => z.1.1.lat, fun z => z.1.2.1, fun z => z.1.2.2, ?_, fun B => ?_⟩
  · exact {
      prob := prob
      haar := (upToScaling_iff hn).2 ⟨_, by fun_prop, shape, fun z => ⟨pos z, rfl⟩⟩
      det z := (full_lat hn (pos z)).2.symm ▸ det z
      meas := by fun_prop
      near := near
      fiber B := bases (measurableSet_singleton B)
      basis z := ⟨indep_cols.2 (basis z), (lat_eq_latL _).symm.trans (lattice z)⟩ }
  · rw [← Measure.map_apply bases (measurableSet_singleton B), push (f := fun z => z.2.2) measurable_snd.snd,
      ← ν.toMeasure_apply_singleton B (measurableSet_singleton B), ← law, Measure.snd, Measure.snd,
      Measure.map_map measurable_snd measurable_snd]
    rfl

/-- PAPER. P02 Corollary 16.6, the hypothesis as printed, on random variables `Y`, `T`, `Θ` (with `ν` the distribution
of `Θ`), implies the hypothesis on the oracle in `SivpFromHaar`. -/
theorem End.le_success_of_variables {n : ℕ} (hn : 1 ≤ n) {g δ : ℝ}
    {𝒪 : Common.RandomFunction (QMat n) fun _ => QVec n × Bool}
    (h : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → _) (T : Ω → _) (Θ : Ω → QMat n) (ν : PMF (QMat n)),
      Haar.Perturbed P Y T Θ → (∀ B, P (Θ ⁻¹' {B}) = ν B) → δ ≤ 𝒪.success (HermiteSVPOrDual n g) ν) :
    ∀ ν, End.Perturbed ν → δ ≤ 𝒪.success (HermiteSVPOrDual n g) ν := fun ν perturbed =>
  have ⟨Ω, _, P, Y, T, Θ, random, law⟩ := perturbed.exists_variables hn
  h Ω P Y T Θ ν random law

end QL.P02

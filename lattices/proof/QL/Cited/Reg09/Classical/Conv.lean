/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.Reg09.Classical.Basic
import QL.Gauss.Int.Floor
import QL.Lattice.Gauss.Op.Conv
import QL.Lattice.Gauss.Law.Image
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Smooth
public import QL.Gauss.Sum.Basic
public import QL.Algebra.Group.Coset
import QL.Algebra.Group.Residues

/-! # Reg09, Claims 3.8, 3.9, Corollary 3.10, and the samples of Lemma 3.11

A hypothesis `r ≥ η_ε(L)` is written as `flatness L r ≤ ε`, which is the same (`flatness_le_iff`). -/

public section

namespace QL.Reg09

open Common Matrix Real MeasureTheory Module
open Euclid
open scoped RealInnerProductSpace

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {L : Submodule ℤ F} {r s ε : ℝ}

private theorem half_div_le (hε : ε < 1 / 2) (h0 : 0 ≤ ε) : ε / (2 * (1 - ε)) ≤ 2 * ε := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Reg09 Claim 3.9; Claim 3.8 is `rhoCoset_mem_Icc`. -/
theorem tv_conv_le [MeasurableSpace F] [BorelSpace F] (h : IsDiscreteLattice L) (full : linearSpan L = ⊤) (hr : 0 < r)
    (hs : 0 < s) (hε : ε < 1 / 2) (le : flatness L (r * s / √(r ^ 2 + s ^ 2)) ≤ ε) (u : F) :
    ((QL.cosetLaw L r u).mix fun y => (gaussianMeasure F s).map (y + ·)).totalVariation
      (gaussianMeasure F √(r ^ 2 + s ^ 2)) ≤ 2 * ε := by
  rw [QL.cosetLaw, PMF.mix_map]
  exact (tv_mix_add_le h hr hs (nearConst_rhoCoset h full (by positivity) le) (by linarith) u).trans
    (half_div_le hε ((flatness_nonneg ..).trans le))

/-- Reg09 Corollary 3.10 -/
theorem tv_inner_le (h : IsDiscreteLattice L) (full : linearSpan L = ⊤) (hr : 0 < r) {α : ℝ} (hα : 0 < α)
    (hε : ε < 1 / 2) (z u : F) (le : flatness L (1 / √(1 / r ^ 2 + (‖z‖ / α) ^ 2)) ≤ ε) :
    ((QL.cosetLaw L r u).mix fun v => (realGaussian α).map (⟪z, v⟫ + ·)).totalVariation
      (realGaussian √((r * ‖z‖) ^ 2 + α ^ 2)) ≤
      2 * ε := by
  obtain rfl | hz := eq_or_ne z 0
  · simp [sqrt_sq hα.le, (flatness_nonneg ..).trans le]
  borelize F
  have pos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have form : Measurable fun x : F => ⟪z, x⟫ := by fun_prop
  have noise (v : F) :
      ((gaussianMeasure F (α / ‖z‖)).map (v + ·)).map (⟪z, ·⟫) = (realGaussian α).map (⟪z, v⟫ + ·) := by
    rw [← div_mul_cancel₀ α pos.ne', ← gaussianMeasure_map_inner, mul_div_cancel_right₀ _ pos.ne',
      Measure.map_map form (by fun_prop), Measure.map_map (by fun_prop) form]
    simp only [Function.comp_def, inner_add_right]
  have smooth : r * (α / ‖z‖) / √(r ^ 2 + (α / ‖z‖) ^ 2) = 1 / √(1 / r ^ 2 + (‖z‖ / α) ^ 2) := by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, eq_comm, sqrt_eq_iff_mul_self_eq (by positivity)
      (by positivity), mul_mul_mul_comm, mul_self_sqrt (by positivity)]
    field
  have width : √(r ^ 2 + (α / ‖z‖) ^ 2) * ‖z‖ = √((r * ‖z‖) ^ 2 + α ^ 2) := by
    rw [← sqrt_sq pos.le, ← sqrt_mul (by positivity), sqrt_sq pos.le]
    congr 1
    field
  have sum := tv_conv_le h full hr (div_pos hα pos) hε (smooth ▸ le) u
  simpa only [PMF.map_mix _ _ form, noise, gaussianMeasure_map_inner, width] using
    (Measure.tv_map_le _ _ form).trans sum

/-- The same for the integer part of `c + ⟨z, v⟩ + e`. -/
theorem tv_floorLaw_inner_le (h : IsDiscreteLattice L) (full : linearSpan L = ⊤) (hr : 0 < r) {α : ℝ} (hα : 0 < α)
    (hε : ε < 1 / 2) (z u : F) (le : flatness L (1 / √(1 / r ^ 2 + (‖z‖ / α) ^ 2)) ≤ ε) (c : ℝ) :
    ((QL.cosetLaw L r u).bind fun v => floorLaw α (c + ⟪z, v⟫)).totalVariation (floorLaw √((r * ‖z‖) ^ 2 + α ^ 2) c) ≤
      2 * ε := by
  have m : Measurable fun e : ℝ => ⌊c + e⌋ := (measurable_const_add c).floor
  refine le_trans (le_of_eq ?_) ((Measure.tv_map_le _ _ m).trans (tv_inner_le h full hr hα hε z u le))
  rw [← PMF.tv_toMeasure, ← PMF.mix_toMeasure, toMeasure_floorLaw, PMF.map_mix _ _ m]
  simp only [toMeasure_floorLaw, Measure.map_map m (measurable_const_add _), Function.comp_def, add_assoc]

end

variable {n q P : ℕ} {B : RatMatrix n n} {r ε : ℝ}

private theorem point_divMod [NeZero q] (p : Secret n q × Coef n) : toSpace (point B (divMod _ q p)) =
    toSpace (point ((q : ℚ) • B) p.2) + toSpace (point B fun i => (p.1 i).val) := by
  rw [← map_add toSpace, point, point, point, smul_mulVec, ← mulVec_smul, ← mulVec_add]
  congr 2
  funext i
  simp [divMod, add_comm]

private theorem coset_eq (h : HasIndependentColumns B) (hr : 0 < r) (u : EuclideanSpace ℝ (Fin n)) :
    GaussSummable (fun z => ‖toSpace (point B z) + u‖ ^ 2 / r ^ 2) ∧
      gaussianSum (fun z => ‖toSpace (point B z) + u‖ ^ 2 / r ^ 2) = rhoCoset r (latticeOf B) u ∧
      (gaussianLaw fun z => ‖toSpace (point B z) + u‖ ^ 2 / r ^ 2).map
        (fun z => toSpace (point B z) + u) =
        QL.cosetLaw (latticeOf B) r u :=
  let e := (h.isBasis).toBasis.equivFun.symm.toEquiv
  ⟨by simpa only [sub_neg_eq_add] using! gaussSummable_listed (isLat_latP B) hr e h.coe_basis_symm (-u),
    gaussianSum_listed e h.coe_basis_symm r u, map_gaussianLaw_listed_add (isLat_latP B) hr e h.coe_basis_symm u⟩

/-- The coefficients modulo `q` are almost uniform; given them, the point is Gaussian on a coset. -/
private theorem tv_gauss_le [NeZero q] (h : HasIndependentColumns B) (hr : 0 < r) (hε : ε < 1 / 2)
    (le : Euclid.flatness (latticeOf B) (r / q) ≤ ε) :
    (gauss B r).totalVariation (((uniformLaw (Secret n q)).bind fun a =>
      (gaussianLaw fun z => ‖toSpace (point B (divMod _ q (a, z)))‖ ^ 2 / r ^ 2).map (a, ·)).map
        (divMod _ q)) ≤
        2 * ε := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have h' : HasIndependentColumns ((q : ℚ) • B) := h.smul (by exact_mod_cast NeZero.ne q)
  have flat := nearConst_rhoCoset (isLat_latP _) h'.span_latP_eq_top hr (ε := ε) (by
    rwa [latP_smul, ← mul_div_cancel₀ r hq.ne', Rat.cast_natCast, flatness_smul hq])
  have summable : GaussSummable fun z => ‖toSpace (point B z)‖ ^ 2 / r ^ 2 := by
    simpa using (coset_eq h hr 0).1
  set ν := (uniformLaw (Secret n q)).bind fun a =>
    (gaussianLaw fun z => ‖toSpace (point B (divMod _ q (a, z)))‖ ^ 2 / r ^ 2).map (a, ·)
  have value (a z) :
      ν (a, z) = uniformLaw (Secret n q) a *
        .ofReal (gaussianWeight r (toSpace (point B (divMod _ q (a, z)))) /
      rhoCoset r (latticeOf ((q : ℚ) • B)) (toSpace (point B fun i => (a i).val))) := by
    obtain ⟨s', m', -⟩ := coset_eq h' hr (toSpace (point B fun i => (a i).val))
    simp only [← point_divMod (a, _)] at s' m'
    rw [PMF.bind_map_prod_apply, ← m', ← PMF.ofReal_real (gaussianLaw _) z,
      gaussianLaw_real s']
    rfl
  have classes :
      Proportional (nearRatio ε) ν fun p => .ofReal (gaussianWeight r (toSpace (point B (divMod _ q p)))) :=
    ((((Proportional.uniform _).comp Prod.fst).mul ((flat.comp _).proportional_div (by linarith) _)).mono
      (one_mul _).ge).congr (fun p => value p.1 p.2) fun _ => (one_mul _).symm
  have image :
      Proportional (nearRatio ε) (ν.map (divMod _ q))
        fun a => .ofReal (gaussianWeight r (toSpace (point B a))) :=
    .map_of_injective (g := fun a => .ofReal (gaussianWeight r (toSpace (point B a)))) classes
      (divMod _ q).injective fun _ out => absurd ((divMod _ q).surjective _) out
  exact (PMF.tv_comm ..).trans_le ((image.trans_one (proportional_gaussianLaw summable).symm).tv_le_two_mul flat.nonneg)

/-- `⟨x, v⟩/q = ⟨s, a⟩/q + ⟨x'/q, v⟩ mod 1` for `x' = x - (the point c of L*)`, all times `2^P`. -/
private theorem exists_phase_eq [NeZero q] (h : HasIndependentColumns B) (x : RatVector n) (c : Coef n) (a : Secret n q)
    (y : Coef n) :
    ∃ k : ℤ, ((2 ^ P * (x ⬝ᵥ point B (divMod _ q (a, y))) / q : ℚ) : ℝ) =
      2 ^ P * ((a ⬝ᵥ fun i => (c i : ZMod q)).val / q) + ⟪((2 : ℝ) ^ P / q) •
        (toSpace x - toSpace (point (dualB B) c)), toSpace (point B (divMod _ q (a, y)))⟫ +
          (2 ^ P * k : ℤ) := by
  obtain ⟨k, residue⟩ : ∃ k : ℤ, c ⬝ᵥ divMod _ q (a, y) = (a ⬝ᵥ fun i => (c i : ZMod q)).val + q * k := by
    refine ⟨_, (Int.emod_add_mul_ediv _ q).symm.trans (congrArg (· + _) ?_)⟩
    rw [← ZMod.val_intCast]
    simp [dotProduct, divMod, mul_comm]
  refine ⟨k, ?_⟩
  rw [real_inner_smul_left, inner_sub_left, inner_toSpace, inner_toSpace, point_dotProduct_point h, residue]
  push_cast
  field

/-- The claim in Reg09 Lemma 3.11 (and PRS17 Lemma 5.3, before the secret is randomized). -/
theorem tv_toSample_le [NeZero q] (h : HasIndependentColumns B) (hr : 0 < r) {w : ℚ} (hw : 0 < w) (hε : ε < 1 / 2)
    (x : RatVector n) (c : Coef n)
    (le : flatness (latticeOf B) (1 / √(1 / r ^ 2 + (gap (dualB B) x c / q) ^ 2 / w) / q) ≤ ε) :
    ((gauss B r).bind (toSample B q P w x)).totalVariation
      (sample P √((r * gap (dualB B) x c / q) ^ 2 + w) fun i => (c i : ZMod q)) ≤ 4 * ε := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have h' : HasIndependentColumns ((q : ℚ) • B) := h.smul (by exact_mod_cast NeZero.ne q)
  have le_width : 1 / √(1 / r ^ 2 + (gap (dualB B) x c / q) ^ 2 / w) ≤ r :=
    calc _ ≤ 1 / √(1 / r ^ 2) := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
      _ = r := by rw [one_div (r ^ 2), sqrt_inv, sqrt_sq hr.le, one_div, inv_inv]
  have smooth : Euclid.flatness (latticeOf B) (r / q) ≤ ε :=
    (flatness_anti (isLat_latP B) (by positivity) (by gcongr)).trans le
  have uniform := (PMF.tv_bind_left _ _ (toSample B q P w x)).trans (tv_gauss_le h hr hε smooth)
  refine (PMF.tv_triangle ..).trans ((add_le_add uniform (?_ : _ ≤ 2 * ε)).trans_eq (by ring))
  rw [PMF.bind_map, PMF.bind_bind]
  refine PMF.tv_bind_le_of_forall fun a _ => ?_
  set z := ((2 : ℝ) ^ P / q) • (toSpace x - toSpace (point (dualB B) c))
  have hz : ‖z‖ = 2 ^ P * (gap (dualB B) x c / q) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), gap]
    ring
  have conditioned := tv_floorLaw_inner_le (isLat_latP _) h'.span_latP_eq_top hr (α := 2 ^ P * √w) (by positivity) hε
    z (toSpace (point B fun i => (a i).val)) (by
      rwa [hz, mul_div_mul_left _ _ (by positivity), div_pow _ √w, sq_sqrt hw'.le, latP_smul,
        ← mul_div_cancel₀ (1 / √_) hq.ne', Rat.cast_natCast, flatness_smul hq])
    (2 ^ P * ((a ⬝ᵥ fun i => (c i : ZMod q)).val / q))
  rw [← (coset_eq h' hr _).2.2, PMF.bind_map, hz, show (r * (2 ^ P * (gap (dualB B) x c / q))) ^ 2 + (2 ^ P * √w) ^ 2 =
    (2 ^ P) ^ 2 * ((r * gap (dualB B) x c / q) ^ 2 + w) by rw [mul_pow _ √w, sq_sqrt hw'.le]; ring,
    sqrt_mul (by positivity), sqrt_sq (by positivity)] at conditioned
  refine le_trans (le_of_eq ?_) ((PMF.tv_map_le _ _ fun b : ℤ => (a, (b : ZMod (2 ^ P)))).trans conditioned)
  simp only [← point_divMod (a, _), PMF.map_bind, PMF.bind_map, Function.comp_def]
  congr 1
  · congr 1
    funext y
    obtain ⟨k, phase⟩ := exists_phase_eq (P := P) h x c a y
    rw [toSample, phase, floorLaw_add_int]
    simp only [PMF.monad_map_eq_map, bind_pure_comp, PMF.map_comp, Function.comp_def]
    congr 1
    funext b
    congr 1
    · exact cast_divMod a y
    · simp [show (2 : ZMod (2 ^ P)) ^ P = 0 by exact_mod_cast ZMod.natCast_self (2 ^ P)]
  · exact PMF.map_comp ..

/-- The claim for any width `r' ≥ r ≥ √2 q η_ε(L)` and added noise at least `r ‖x'‖/q`. -/
theorem tv_toSample_le_of_eta_le [NeZero q] (h : HasIndependentColumns B) (hε : 0 < ε) (hε' : ε < 1 / 2) {r' : ℝ}
    (h0 : 0 < r) (hr : √2 * q * smoothingParameter ε (latticeOf B) ≤ r) (le : r ≤ r') {w : ℚ} (hw : 0 < w)
    {x : RatVector n} {c : Coef n} (noise : (r * gap (dualB B) x c / q) ^ 2 ≤ w) :
    ((gauss B r').bind (toSample B q P w x)).totalVariation
      (sample P √((r' * gap (dualB B) x c / q) ^ 2 + w) fun i => (c i : ZMod q)) ≤ 4 * ε := by
  have wide := h0.trans_le le
  have near : (gap (dualB B) x c / q) ^ 2 / w ≤ 1 / r ^ 2 :=
    calc _ = (r * gap (dualB B) x c / q) ^ 2 / w / r ^ 2 := by field_simp
      _ ≤ 1 / r ^ 2 := by
          gcongr
          exact div_le_one_of_le₀ noise (by positivity)
  have sum : 1 / r' ^ 2 + (gap (dualB B) x c / q) ^ 2 / w ≤ (√2 / r) ^ 2 :=
    calc _ ≤ 1 / r ^ 2 + 1 / r ^ 2 := by gcongr
      _ = (√2 / r) ^ 2 := by
          rw [div_pow, sq_sqrt zero_le_two]
          ring
  refine tv_toSample_le h wide hw hε' x c ((Euclid.flatness_le_iff (isLat_latP B) (by positivity) hε).2 ?_)
  calc smoothingParameter ε (latticeOf B) ≤ r / (√2 * q) := (le_div_iff₀' (by positivity)).2 hr
    _ = 1 / (√2 / r) / q := by field_simp
    _ ≤ 1 / √(1 / r' ^ 2 + (gap (dualB B) x c / q) ^ 2 / w) / q := by
        gcongr
        exact sqrt_le_iff.2 ⟨by positivity, sum⟩

end QL.Reg09

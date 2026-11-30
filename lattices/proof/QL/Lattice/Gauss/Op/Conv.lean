/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Continuous.Posterior
public import QL.Lattice.Gauss.Op.Basic
import QL.Prob.Measure.Unfold
import QL.Analysis.Operator.DetTrace
public import QL.Prob.Distance.Fibers
import QL.Prob.Measure.JointDensity

/-! # Convolution of discrete and continuous Gaussians -/

public section

namespace QL

open MeasureTheory Module Real Euclid ContinuousLinearMap Operator
open scoped InnerProductSpace ENNReal

variable {F F' : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F']
  [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] {L : Submodule ℤ F} {R : Op F} {H : Op F'} {r s ε : ℝ}

variable (hR : IsPositiveDefinite R) (hH : IsPositiveDefinite H) (A : F →L[ℝ] F')
  [MeasurableSpace F'] [BorelSpace F']

private theorem weight_eq (hR : IsPositiveDefinite R) (h : IsDiscreteLattice L) (c : F) (y : L) :
    latticeLawOp L R (-c) y = .ofReal (rhoOp R (y + c) / rhoOpCoset R L c) := by
  rw [latticeLawOp_apply h hR, neg_neg, sub_neg_eq_add]

section
variable {C : Type} {L' : Submodule ℤ F} {cls : L → C} [Fintype C] [MeasurableSpace C] [DiscreteMeasurableSpace C]

include hR hH in
/-- The joint density of `z` and `A z + e` is summed over the coset of `rep c`. -/
private theorem mix_class_eq_withDensity (h : IsDiscreteLattice L) (hc : Fibers (↑) cls L') {rep : C → L}
    (hrep : ∀ c, cls (rep c) = c) (w : F) :
    ((latticeLawOp L R (-w)).mix fun y => (normal H).map fun e => (cls y, A (y + w) + e)) =
      (Measure.count.prod volume).withDensity fun p => .ofReal (rhoOp (sumWidth R H A) p.2 *
        rhoOpCoset (postWidth R H A) L' (rep p.1 + w - postCenter R H A p.2) / (rhoOpCoset R L w * √H.det)) := by
  borelize F
  have := h
  have det := hH.sqrt_det_pos
  have mass := rhoOpCoset_pos h hR w
  have fibers := (Unfolds.count cls).prod_right (volume : Measure F')
  have joint := congrArg (Measure.map (Prod.map cls id)) ((latticeLawOp L R (-w)).mix_map_withDensity (m := volume)
    (k := fun p : L × F' => .ofReal (rhoOp H (p.2 - A (p.1 + w)) / √H.det)) (by fun_prop))
  rw [fibers.map_withDensity (by fun_prop), PMF.map_mix _ _ fibers.proj] at joint
  simp only [← normal_map_add hH, Measure.map_map fibers.proj measurable_prodMk_left] at joint
  refine (congrArg _ (funext fun y => (Measure.map_map (by fun_prop) (by fun_prop)).symm)).trans (joint.trans ?_)
  congr with ⟨c, t⟩
  have term (y : F) : ENNReal.ofReal (rhoOp R (y + w) / rhoOpCoset R L w) * .ofReal (rhoOp H (t - A (y + w)) / √H.det) =
      .ofReal (rhoOp (sumWidth R H A) t * rhoOp (postWidth R H A) (y + w - postCenter R H A t) /
        (rhoOpCoset R L w * √H.det)) := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_div_comm, rhoOp_mul_rhoOp hR hH]
  rw [lintegral_map (by fun_prop) measurable_prodMk_right]
  simp only [weight_eq hR h, term]
  rw [hc.lintegral_count (fun y => .ofReal (rhoOp (sumWidth R H A) t *
    rhoOp (postWidth R H A) (y + w - postCenter R H A t) / (rhoOpCoset R L w * √H.det))) (hrep c)]
  simp only [add_assoc, add_sub_assoc]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => by positivity)
    (((summable_rhoOp (h.mono hc.le) (pos_postWidth hR hH A) _).mul_left _).div_const _), tsum_div_const, tsum_mul_left]
  rfl

include hR hH in
/-- The class of `z` modulo `L'` and `A z + e` are nearly a uniform class and an independent Gaussian vector: the
densities differ by the mass of a coset, which is nearly constant. -/
theorem proportional_mix_class [Nonempty C] (h : IsDiscreteLattice L) (hc : Fibers (↑) cls L') (onto : cls.Surjective)
    (flat : NearConst ε (rhoOpCoset (postWidth R H A) L')) (w : F) :
    Proportional (nearRatio ε) ((latticeLawOp L R (-w)).mix fun y => (normal H).map fun e => (cls y, A (y + w) + e))
      ((PMF.uniformOfFintype C).toMeasure.prod (normal (sumWidth R H A))) := by
  have hS := pos_sumWidth hR hH A
  have := hS.sqrt_det_pos
  have card : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 Fintype.card_pos
  have uniform : (PMF.uniformOfFintype C).toMeasure = Measure.count.withDensity fun _ => .ofReal (Fintype.card C)⁻¹ :=
    Measure.ext_of_singleton fun c => by
      simp [PMF.toMeasure_apply_singleton, ENNReal.ofReal_inv_of_pos card, -PMF.toMeasure_apply_fintype]
  choose rep hrep using onto
  rw [mix_class_eq_withDensity hR hH A h hc hrep w, uniform, normal_eq_withDensity hS,
    prod_withDensity measurable_const (by fun_prop)]
  let weight (p : C × F') := rhoOp (sumWidth R H A) p.2 / (rhoOpCoset R L w * √H.det)
  have cosets : Proportional (nearRatio ε) (fun p => ENNReal.ofReal (weight p) *
      .ofReal (rhoOpCoset (postWidth R H A) L' (rep p.1 + w - postCenter R H A p.2))) fun p => .ofReal (weight p) * 1 :=
    (flat.comp _).proportional.mul_left _
  have densities : Proportional 1 (fun p => ENNReal.ofReal (weight p))
      fun p => .ofReal ((Fintype.card C : ℝ)⁻¹ * (rhoOp (sumWidth R H A) p.2 / √(sumWidth R H A).det)) :=
    .ofReal_of_eq (C := Fintype.card C * √(sumWidth R H A).det / (rhoOpCoset R L w * √H.det)) (by positivity)
      fun p => by simp only [weight]; field
  refine .withDensity ((cosets.trans_one (densities.congr (fun _ => mul_one _) fun _ => rfl)).congr
    (fun p => ?_) fun p => (ENNReal.ofReal_mul (inv_pos.2 card).le).symm) _
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div]

end

include hR hH in
/-- A linear image of a discrete Gaussian plus a continuous Gaussian is nearly a continuous Gaussian. -/
theorem proportional_mix_normal (h : IsDiscreteLattice L) (flat : NearConst ε (rhoOpCoset (postWidth R H A) L))
    (c : F) :
    Proportional (nearRatio ε) ((latticeLawOp L R (-c)).mix fun y => (normal H).map (A (y + c) + ·))
      (normal (sumWidth R H A)) := by
  have oneClass : Fibers (↑) (fun _ : L => ()) L := .of_le le_rfl fun x y => by simpa using sub_mem x.2 y.2
  have forget (a : F') : ((normal H).map fun e => ((), a + e)).map Prod.snd = (normal H).map (a + ·) :=
    Measure.map_map measurable_snd (by fun_prop)
  simpa only [PMF.map_mix _ _ measurable_snd, forget, Measure.map_snd_prod, measure_univ, one_smul] using
    (proportional_mix_class hR hH A h oneClass (fun _ => ⟨0, rfl⟩) flat c).map measurable_snd

include hR hH in
theorem tv_mix_normal_le (h : IsDiscreteLattice L) (flat : NearConst ε (rhoOpCoset (postWidth R H A) L)) (lt : ε < 1)
    (c : F) :
    ((latticeLawOp L R (-c)).mix fun y => (normal H).map (A (y + c) + ·)).totalVariation (normal (sumWidth R H A)) ≤
      ε / (2 * (1 - ε)) :=
  (proportional_mix_normal hR hH A h flat c).measure_tv_le_div flat.nonneg lt

/-! ## The spherical case -/

/-- The sum of a discrete and a continuous spherical Gaussian (completing the square: P03, proof of Proposition
11.7). -/
theorem tv_mix_add_le [MeasurableSpace F] [BorelSpace F] (h : IsDiscreteLattice L) (hr : 0 < r) (hs : 0 < s)
    (flat : NearConst ε (rhoCoset (r * s / √(r ^ 2 + s ^ 2)) L)) (lt : ε < 1) (c : F) :
    ((latticeGaussian L r (-c)).mix fun y => (gaussianMeasure F s).map (y + c + ·)).totalVariation
      (gaussianMeasure F √(r ^ 2 + s ^ 2)) ≤
      ε / (2 * (1 - ε)) := by
  have := tv_mix_normal_le (Operator.pos_sq_smul_one hr.ne') (Operator.pos_sq_smul_one hs.ne') (.id ℝ F) h
    (by rwa [postWidth_smul_one_id hr hs, funext (rhoOpCoset_smul_one (by positivity))]) lt c
  rwa [latticeLawOp_smul_one h hr, normal_smul_one, sumWidth_smul_one, adjoint_id, id_comp, ← one_def, ← add_smul,
    add_comm, ← sq_sqrt (x := r ^ 2 + s ^ 2) (by positivity), normal_smul_one] at this

/-! ## Randomized rounding -/

variable [MeasurableSpace F] [BorelSpace F] {T : Op F}

include hR in
/-- A discrete Gaussian whose center is a continuous Gaussian (P03, proof of Lemma 16.2). -/
theorem proportional_lintegral_latticeLawOp (hT : 0 ≤ T) (h : IsDiscreteLattice L)
    (flat : NearConst ε (rhoOpCoset R L)) (lt : ε < 1) (c : F) :
    Proportional (nearRatio ε) (fun y => ∫⁻ x, latticeLawOp L R (c + x) y ∂normal T) (latticeLawOp L (R + T) c) := by
  have hS := hR.add hT
  have := hS.sqrt_det_pos
  have denominator : Proportional (nearRatio ε) (fun y => ∫⁻ x, latticeLawOp L R (c + x) y ∂normal T)
      fun y => ∫⁻ x, .ofReal (rhoOp R (y - (c + x))) ∂normal T := by
    simpa only [latticeLawOp_apply h hR] using ((flat.comp fun p : L × F => -(c + p.2)).proportional_div lt
      fun p => rhoOp R (p.1 - (c + p.2))).lintegral fun _ => normal T
  have numerator (y : F) : ∫⁻ x, .ofReal (rhoOp R (y - (c + x))) ∂normal T =
      .ofReal (√R.det / √(R + T).det * rhoOp (R + T) (y - c)) := by
    rw [← integral_rhoOp_sub_normal hR hT, ofReal_integral_eq_lintegral_ofReal (.of_bound (by fun_prop) 1
      (.of_forall fun _ => (norm_of_nonneg (rhoOp_pos ..).le).trans_le (rhoOp_le_one hR _)))
      (.of_forall fun _ => (rhoOp_pos ..).le)]
    simp only [sub_sub]
  refine denominator.trans_one ((Proportional.ofReal_of_eq (C := √R.det / √(R + T).det * rhoOpCoset (R + T) L (-c))
    (by positivity) fun y => ?_).congr (fun y => numerator y) (latticeLawOp_apply h hS c))
  field

theorem proportional_lintegral_latticeGaussian (h : IsDiscreteLattice L) (hs : 0 < s) (r : ℝ)
    (flat : NearConst ε (rhoCoset s L)) (lt : ε < 1) (c : F) :
    Proportional (nearRatio ε) (fun y => ∫⁻ x, latticeGaussian L s (c + x) y ∂gaussianMeasure F r)
      (latticeGaussian L √(r ^ 2 + s ^ 2) c) := by
  have := proportional_lintegral_latticeLawOp (Operator.pos_sq_smul_one hs.ne')
    (smul_nonneg (sq_nonneg r) pos_one.nonneg) h (by rwa [funext (rhoOpCoset_smul_one hs.ne')]) lt c
  rw [← add_smul, add_comm, ← sq_sqrt (x := r ^ 2 + s ^ 2) (by positivity), normal_smul_one] at this
  simpa only [latticeLawOp_smul_one h hs, latticeLawOp_smul_one h (show 0 < √(r ^ 2 + s ^ 2) by positivity)] using this

end QL

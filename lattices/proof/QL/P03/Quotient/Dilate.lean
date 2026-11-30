/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Quotient.Frame
import QL.Gauss.Int.Basic
import QL.LinAlg.Gram.Schur
import QL.Num.Logs.Basic
import QL.Num.Series.Basic
import QL.Prob.Measure.Interval

/-! # Paper 3, Lemma 8.4: rank-one update and removal -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open P02 Euclid MeasureTheory Matrix Real
open scoped InnerProductSpace

variable {s ι : ℝ}

/-! ## A normal variable modulo 1 -/

/-- The density `ϖ` modulo 1 of a normal variable with mean `s₀` and variance `s² / 2π`. -/
private noncomputable def density (s s₀ t : ℝ) : ℝ := s⁻¹ * intMass s (s₀ - t)

@[fun_prop] private theorem measurable_density (s s₀ : ℝ) : Measurable (density s s₀) := by
  unfold density intMass gaussianSum
  fun_prop

/-- Poisson summation: `ϖ(t) = ∑_j e^(-π s² j²) e^(2πi j (t - s₀))`, a real number, so that the cosines remain. -/
private theorem density_eq (hs : 0 < s) (s₀ t : ℝ) :
    density s s₀ t = ∑' j : ℤ, exp (-π * s ^ 2 * j ^ 2) * cos (2 * π * j * (t - s₀)) := by
  rw [density, (poissonSum_int hs).eq_cos, inv_mul_cancel_left₀ hs.ne']
  refine tsum_congr fun j => ?_
  rw [← cos_neg]
  congr 2
  · field
  · ring

/-- `∑_(j ≥ 1) ι^(j²) ≤ ι / (1 - ι³) ≤ 1.01 ι` -/
private theorem tsum_pow_sq_le (pos : 0 < ι) (hι' : ι ≤ 1 / 5) :
    Summable (fun j : ℕ => ι ^ (j + 1) ^ 2) ∧ ∑' j : ℕ, ι ^ (j + 1) ^ 2 ≤ 1.01 * ι := by
  have cube : ι ^ 3 ≤ (1 / 5) ^ 3 := by gcongr
  have geometric (j : ℕ) : ι ^ (j + 1) ^ 2 ≤ ι * (ι ^ 3) ^ j := by
    rw [← pow_mul, ← pow_succ']
    exact pow_le_pow_of_le_one pos.le (by linarith) (by nlinarith [j.zero_le, Nat.le_self_pow two_ne_zero j])
  obtain ⟨summable, le⟩ := Real.tsum_le_geometric (fun _ => by positivity) (by positivity) (by linarith) geometric
  exact ⟨summable, le.trans (by logs [cube])⟩

/-- `|ϖ - 1| ≤ 2 ∑_(j ≥ 1) ι^(j²) ≤ 2.02 ι` -/
private theorem abs_density_le (hs : 0 < s) (hι : exp (-π * s ^ 2) ≤ ι) (hι' : ι ≤ 1 / 5) (s₀ t : ℝ) :
    |density s s₀ t - 1| ≤ 2.02 * ι := by
  obtain ⟨summable, le⟩ := tsum_pow_sq_le ((exp_pos _).trans_le hι) hι'
  let term (j : ℤ) := exp (-π * s ^ 2 * j ^ 2) * cos (2 * π * j * (t - s₀))
  have bound (j : ℤ) : ‖term j‖ ≤ ι ^ j.natAbs ^ 2 := by
    have power : exp (-π * s ^ 2 * j ^ 2) = exp (-π * s ^ 2) ^ j.natAbs ^ 2 := by
      rw [← exp_nat_mul, mul_comm]
      simp
    grw [norm_mul, norm_eq_abs, norm_eq_abs, abs_cos_le_one, mul_one, abs_exp, power, hι]
  have right (j : ℕ) : ‖term (j + 1)‖ ≤ ι ^ (j + 1) ^ 2 := bound (j + 1)
  have left (j : ℕ) : ‖term (-(j + 1))‖ ≤ ι ^ (j + 1) ^ 2 := bound (-(j + 1))
  have split : density s s₀ t - 1 = ∑' j : ℕ, term (j + 1) + ∑' j : ℕ, term (-(j + 1)) := by
    have center : term 0 = 1 := by simp [term]
    rw [density_eq hs, tsum_of_add_one_of_neg_add_one (f := term) (.of_norm_bounded summable right)
      (.of_norm_bounded summable left), center]
    ring
  calc |density s s₀ t - 1| ≤ ‖∑' j : ℕ, term (j + 1)‖ + ‖∑' j : ℕ, term (-(j + 1))‖ := split ▸ abs_add_le ..
    _ ≤ 2 * ∑' j : ℕ, ι ^ (j + 1) ^ 2 := by
      rw [two_mul]
      exact add_le_add (tsum_of_norm_bounded summable.hasSum right) (tsum_of_norm_bounded summable.hasSum left)
    _ ≤ 2.02 * ι := by linarith

/-- The mean of a function of period 1 of a normal variable with mean `s₀`, through the density modulo 1. -/
private theorem integral_periodic (hs : 0 < s) (s₀ : ℝ) {h : ℝ → ℝ} (hm : Measurable h) {b : ℝ} (hb : ∀ x, |h x| ≤ b)
    (per : Function.Periodic h 1) :
    ∫ t, h (s₀ + t) ∂gaussianMeasure ℝ s = ∫ t in (0 : ℝ)..1, h t * density s s₀ t := by
  let F (t : ℝ) := h t * (s⁻¹ * gaussianWeight s (t - s₀))
  have kernel : Integrable fun t => s⁻¹ * gaussianWeight s (t - s₀) :=
    ((integrable_gaussianWeight hs).comp_sub_right s₀).const_mul _
  have int : Integrable F := kernel.bdd_mul hm.aestronglyMeasurable (.of_forall hb)
  have pieces : HasSum (fun n : ℤ => ∫ t in Set.Ioc 0 1, F (t + n)) (∫ t, F t) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using int.hasSum_intervalIntegral_comp_add_int
  have summable : Summable fun n : ℤ => ∫ t in Set.Ioc 0 1, ‖F (t + n)‖ := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using
      int.norm.hasSum_intervalIntegral_comp_add_int.summable
  have fold (t : ℝ) : ∑' n : ℤ, F (t + n) = h t * density s s₀ t := by
    have shift (n : ℤ) : h (t + n) = h t := by simpa using per.int_mul n t
    have reorder (n : ℤ) : t + n - s₀ = n - (s₀ - t) := by ring
    simp only [F, shift, reorder, tsum_mul_left, density, intMass, gaussianSum, gaussianWeight, norm_eq_abs, sq_abs]
  calc ∫ t, h (s₀ + t) ∂gaussianMeasure ℝ s
      = ∫ t, F (s₀ + t) := by
        rw [integral_gaussianMeasure hs]
        simp [F, div_eq_inv_mul, mul_comm]
    _ = ∫ t in Set.Ioc 0 1, ∑' n : ℤ, F (t + n) := by
        rw [integral_add_left_eq_self]
        exact pieces.unique (hasSum_integral_of_summable_integral_norm
          (fun n : ℤ => (int.comp_add_right n).integrableOn) summable)
    _ = _ := by simp only [fold, intervalIntegral.integral_of_le zero_le_one]

/-- The last display of the proof of Lemma 8.4. -/
private theorem abs_integral_sub_le (hs : 0 < s) (hι : exp (-π * s ^ 2) ≤ ι) (hι' : ι ≤ 1 / 5) {g : ℝ → ℝ}
    (hg : IsAcceptanceFunction g) (per : Function.Periodic g 1) (s₀ : ℝ) :
    |∫ t, g (s₀ + t) ∂gaussianMeasure ℝ s - ∫ t in (0 : ℝ)..1, g t| ≤ 1.01 * ι := by
  have hm : Measurable g := hg.measurable
  have int {u : ℝ → ℝ} (hu : Measurable u) {b : ℝ} (h : ∀ x, ‖u x‖ ≤ b) : IntervalIntegrable u volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (Integrable.of_bound hu.aestronglyMeasurable b (.of_forall h))
  have bound (t) : ‖(g t - 1 / 2) * (density s s₀ t - 1)‖ ≤ 1.01 * ι := by
    grw [norm_mul, norm_eq_abs, norm_eq_abs, hg.abs_sub_half_le, abs_density_le hs hι hι']
    exact le_of_eq (by ring)
  have near (t) : ‖density s s₀ t - 1‖ ≤ 2.02 * ι := abs_density_le hs hι hι' s₀ t
  have hd : IntervalIntegrable (fun t => density s s₀ t - 1) volume 0 1 := int (by fun_prop) near
  have mean_zero : ∫ t in (0 : ℝ)..1, (density s s₀ t - 1) = 0 := by
    have total := integral_periodic hs s₀ (h := 1) measurable_const (b := 1) (by simp) fun _ => rfl
    have density_int : IntervalIntegrable (density s s₀) volume 0 1 := by
      simpa using hd.add (g := 1) intervalIntegrable_const
    rw [intervalIntegral.integral_sub density_int intervalIntegrable_const]
    simpa [sub_eq_zero] using total.symm
  have display : ∫ t, g (s₀ + t) ∂gaussianMeasure ℝ s - ∫ t in (0 : ℝ)..1, g t =
      ∫ t in (0 : ℝ)..1, (g t - 1 / 2) * (density s s₀ t - 1) := by
    have split (t) : g t * density s s₀ t =
        (g t - 1 / 2) * (density s s₀ t - 1) + 1 / 2 * (density s s₀ t - 1) + g t := by ring
    have centered := int (by fun_prop) bound
    simp only [integral_periodic hs s₀ hm hg.abs_le per, split]
    rw [intervalIntegral.integral_add (centered.add (hd.const_mul _)) (int hm hg.abs_le),
      intervalIntegral.integral_add centered (hd.const_mul _), intervalIntegral.integral_const_mul, mean_zero]
    ring
  calc _ = ‖∫ t in (0 : ℝ)..1, (g t - 1 / 2) * (density s s₀ t - 1)‖ := congrArg abs display
    _ ≤ 1.01 * ι * |1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => bound t
    _ = _ := by simp

/-! ## Conditioning on all coordinates but one -/

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e : V} {f : V → ℝ}

/-- The average of `f` along `e`. -/
private noncomputable def avg (f : V → ℝ) (e x : V) : ℝ := ∫ t in (0 : ℝ)..1, f (x + t • e)

private theorem periodic_line (per : ∀ x, f (x + e) = f x) (x : V) : Function.Periodic (fun t : ℝ => f (x + t • e)) 1 :=
  fun t => by simp only [add_smul, one_smul, ← add_assoc, per]

private theorem avg_add_smul (per : ∀ x, f (x + e) = f x) (x : V) (r : ℝ) : avg f e (x + r • e) = avg f e x := by
  have shift := (periodic_line per x).intervalIntegral_add_eq r 0
  rw [zero_add] at shift
  simpa only [avg, add_assoc, ← add_smul, add_zero, shift] using
    intervalIntegral.integral_comp_add_left (a := 0) (b := 1) (fun t : ℝ => f (x + t • e)) r

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Given its projection orthogonally to `e`, the coordinate along `e` of `x ∼ ν_1` has the distribution `ν_(1/‖e‖)`. -/
private theorem map_resample (he : s ^ 2 * ‖e‖ ^ 2 = 1) :
    ((gaussianMeasure V 1).prod (gaussianMeasure ℝ s)).map (fun p => p.1 - (s ^ 2 * ⟪e, p.1⟫_ℝ) • e + p.2 • e) =
      gaussianMeasure V 1 :=
  (centered_resample he).ext (centered_gaussianMeasure 1) (by simp)

variable {X : Type} [MeasurableSpace X] {pr : V → X} {em : X → V}

/-- For coordinates `x' = pr x` and `r` with `x = em x' + r e`: given `x'`, the coordinate `r` of `x ∼ ν_1` is normal
with a mean `s₀(x')` and the variance `s² / 2π`, where `s = 1/‖e‖`. -/
private theorem exists_map_given (he : s ^ 2 * ‖e‖ ^ 2 = 1) (hp : Measurable pr) (hm : Measurable em)
    (h : ∀ x, ∃ r : ℝ, x = em (pr x) + r • e) :
    ∃ s₀ : X → ℝ, Measurable s₀ ∧ (((gaussianMeasure V 1).map pr).prod (gaussianMeasure ℝ s)).map
      (fun p => em p.1 + (s₀ p.1 + p.2) • e) = gaussianMeasure V 1 := by
  refine ⟨fun y => -(s ^ 2 * ⟪e, em y⟫_ℝ), by fun_prop, .trans ?_ (map_resample he)⟩
  conv_lhs => rw [← Measure.map_id (μ := gaussianMeasure ℝ s), Measure.map_prod_map _ _ hp measurable_id,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr with p
  obtain ⟨r, hr⟩ := h p.1
  simp only [Function.comp, Prod.map, id]
  conv_rhs => rw [hr, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, mul_add, mul_left_comm, he]
  module

private theorem isAccept_avg (hf : IsAcceptanceFunction f) (e : V) : IsAcceptanceFunction (avg f e) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  unfold avg
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact (hf.comp (g := fun p : V × ℝ => p.1 + p.2 • e) (by fun_prop)).integral_right _

/-- Lemma 8.4 (b): the expectation over `x'` of the last display. -/
private theorem abs_integral_sub_avg_le (hs : 0 < s) (hι : exp (-π * s ^ 2) ≤ ι) (hι' : ι ≤ 1 / 5)
    (hf : IsAcceptanceFunction f) (per : ∀ x, f (x + e) = f x) (hp : Measurable pr) (hm : Measurable em) {s₀ : X → ℝ}
    (h₀ : Measurable s₀) (law : (((gaussianMeasure V 1).map pr).prod (gaussianMeasure ℝ s)).map
      (fun p => em p.1 + (s₀ p.1 + p.2) • e) = gaussianMeasure V 1) :
    |∫ x, f x ∂gaussianMeasure V 1 - ∫ y, avg f e (em y) ∂(gaussianMeasure V 1).map pr| ≤ 1.01 * ι := by
  set μ := (gaussianMeasure V 1).map pr
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  have int : Integrable (fun p : X × ℝ => f (em p.1 + (s₀ p.1 + p.2) • e)) (μ.prod (gaussianMeasure ℝ s)) :=
    (hf.comp (by fun_prop)).integrable
  have given : ∫ x, f x ∂gaussianMeasure V 1 = ∫ y, ∫ t, f (em y + (s₀ y + t) • e) ∂gaussianMeasure ℝ s ∂μ := by
    rw [← law, integral_map (by fun_prop) hf.measurable.aestronglyMeasurable]
    exact integral_prod _ int
  have each (y : X) : ‖∫ t, f (em y + (s₀ y + t) • e) ∂gaussianMeasure ℝ s - avg f e (em y)‖ ≤ 1.01 * ι :=
    abs_integral_sub_le hs hι hι' (hf.comp (g := fun t : ℝ => em y + t • e) (by fun_prop)) (periodic_line per _) _
  rw [given, ← integral_sub int.integral_prod_left ((isAccept_avg hf e).comp hm).integrable, ← norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall each)

/-- Averaging along a direction does not change the mean. -/
private theorem mean_avg {Λ : Submodule ℤ V} (h : IsFullRankLattice Λ) (hf : IsAcceptOn Λ f) (e : V) :
    mean Λ (avg f e) = mean Λ f := by
  have := h.isProbabilityMeasure_unif
  have line : IsAcceptanceFunction fun p : V × ℝ => f (p.1 + p.2 • e) := hf.comp (by fun_prop)
  simp only [mean, avg, intervalIntegral.integral_of_le zero_le_one]
  rw [integral_integral_swap line.integrable]
  simp [h.integral_shift hf.measurable hf.per]

end

/-- The first coordinate of the cube is split off. -/
private theorem integral_cube_succ {N M : ℕ} (h : N = M + 1) {u : (Fin N → ℝ) → ℝ} (hu : IsAcceptanceFunction u) :
    ∫ z, u z ∂cube N =
      ∫ t in (0 : ℝ)..1, ∫ z, u (fun i => if hi : i.val = 0 then t else z ⟨i - 1, by omega⟩) ∂cube M := by
  subst h
  have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) => volume.restrict (Set.Ico (0 : ℝ) 1)) 0).symm
  simp only [cube, volume_pi, Measure.restrict_pi_pi]
  rw [← e.integral_comp', integral_prod _ (hu.comp (by fun_prop)).integrable,
    intervalIntegral.integral_of_le zero_le_one, restrict_Ico_eq_restrict_Ioc]
  congr with t
  congr with z
  congr with i
  cases i using Fin.cases <;> simp [MeasurableEquiv.piFinSuccAbove]

/-! ## The measure `ν_1` after an update and after a removal -/

namespace Sp

variable {k : ℕ} {Γ : Matrix (Fin k) (Fin k) ℝ}

/-- Lemma 8.4 (a): by (Covariance), `ν_1` on `V_ψ'` is the distribution of `ξ + x ζ` for independent `ξ ∼ ν_1` on `V_ψ`
and `x ∼ ν_1` on `ℝ`. -/
private theorem map_widen (hΓ : Γ.PosDef) {ζ : Sp Γ} {Γ' : Matrix (Fin k) (Fin k) ℝ} (hΓ' : Γ'.PosDef)
    (h : Γ' = Γ + vecMulVec (co ζ) (co ζ)) : (gaussianMeasure (Sp Γ') 1).map (fun x => of Γ (co x)) =
      ((gaussianMeasure (Sp Γ) 1).prod (gaussianMeasure ℝ 1)).map fun p => p.1 + p.2 • ζ := by
  have line : (gaussianMeasure ℝ 1).map (· • co ζ) = normalVec (vecMulVec (co ζ) (co ζ)) := by
    rw [vecMulVec_eq Unit, ← transpose_replicateCol, ← pi_realGaussian_map_mulVec, gaussianMeasure_real]
    conv_lhs => rw [← (measurePreserving_funUnique (Common.realGaussian 1) Unit).map_eq,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext g i
    simp [mulVec, dotProduct, mul_comm]
  have old : (normalVec Γ).map (of Γ) = gaussianMeasure (Sp Γ) 1 := by simpa using map_of_normalVec hΓ one_pos
  have new : (normalVec Γ').map (of Γ') = gaussianMeasure (Sp Γ') 1 := by simpa using map_of_normalVec hΓ' one_pos
  have rank_one : (vecMulVec (co ζ) (co ζ)).PosSemidef := by simpa using posSemidef_vecMulVec_self_star (co ζ)
  have sum : normalVec Γ' = ((normalVec Γ).prod (gaussianMeasure ℝ 1)).map fun p => p.1 + p.2 • co ζ := by
    rw [h, ← normalVec_add hΓ.posSemidef rank_one, ← line]
    conv_lhs => rw [← Measure.map_id (μ := normalVec Γ), Measure.map_prod_map _ _ measurable_id (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [← old, ← new, sum]
  conv_rhs => rw [← Measure.map_id (μ := gaussianMeasure ℝ 1), Measure.map_prod_map _ _ (by fun_prop) measurable_id]
  iterate 3 rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Lemma 8.4 (b): the leading coordinates of `x ∼ ν_1` have the distribution `ν_1`. -/
private theorem map_lead (hΓ : Γ.PosDef) {k' : ℕ} (h : k' ≤ k) {Γ' : Matrix (Fin k') (Fin k') ℝ} (hΓ' : Γ'.PosDef)
    (e : Γ' = lead Γ h) :
    (gaussianMeasure (Sp Γ) 1).map (fun x => of Γ' (co x ∘ Fin.castLE h)) = gaussianMeasure (Sp Γ') 1 := by
  have whole : (normalVec Γ).map (of Γ) = gaussianMeasure (Sp Γ) 1 := by simpa using map_of_normalVec hΓ one_pos
  have part : (normalVec Γ').map (of Γ') = gaussianMeasure (Sp Γ') 1 := by simpa using map_of_normalVec hΓ' one_pos
  rw [← whole, ← part, e, lead, ← normalVec_comp hΓ.posSemidef, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The Schur complement in `Γ` of the block without the row and the column `j`. -/
private noncomputable abbrev schurAt (Γ : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) : ℝ := sch (fun _ : Unit => j) Γ () ()

private theorem schurAt_pos (hΓ : Γ.PosDef) (j : Fin k) : 0 < schurAt Γ j :=
  (posDef_sch (Function.injective_of_subsingleton _) hΓ).diag_pos

/-- Lemma 8.4 (b): by Equation 8.1, `s = ‖c̃_k‖`, where `s²` is the Schur complement of the upper left block. -/
private theorem sqrt_schurAt (hΓ : Γ.PosDef) {j : Fin k} (hj : ∀ i, i ≤ j) :
    √(schurAt Γ j) = ‖gramSchmidt ℝ (c Γ) j‖ := by
  have least : IsLeast (quad Γ '' {y | y j = 1 ∧ ∀ i, j < i → y i = 0}) (schurAt Γ j) := by
    convert isLeast_sch (Function.injective_of_subsingleton fun _ : Unit => j) hΓ 1 using 1
    · ext x
      simp [funext_iff, fun i => (hj i).not_gt, eq_comm]
    · simp [quad_apply, mulVec, dotProduct]
  rw [← (isLeast_gs hΓ j).unique least, sqrt_sq (norm_nonneg _)]

/-- Lemma 8.4 (b), for coordinates `x' = pr x` and `x_j`, so that `x = em x' + x_j 𝐞_j`: given `x'`, the coordinate
`x_j` of `x ∼ ν_1` is normal with the variance `s² / 2π`, where `s²` is the Schur complement. -/
private theorem exists_map_given_schurAt (hΓ : Γ.PosDef) (j : Fin k) {X : Type} [MeasurableSpace X] {pr : Sp Γ → X}
    {em : X → Sp Γ} (hp : Measurable pr) (hm : Measurable em) (split : ∀ x, x = em (pr x) + co x j • e Γ j) :
    ∃ s₀ : X → ℝ, Measurable s₀ ∧ (((gaussianMeasure (Sp Γ) 1).map pr).prod (gaussianMeasure ℝ √(schurAt Γ j))).map
      (fun p => em p.1 + (s₀ p.1 + p.2) • e Γ j) = gaussianMeasure (Sp Γ) 1 := by
  have norm_e : ‖e Γ j‖ ^ 2 = Γ⁻¹ j j := by simp [normSq_eq hΓ, e, quad_apply]
  refine exists_map_given ?_ hp hm fun x => ⟨_, split x⟩
  rw [sq_sqrt (schurAt_pos hΓ j).le, norm_e, schurAt, sch_apply_self, inv_mul_cancel₀ hΓ.inv.diag_pos.ne']

variable {Γ' : Matrix (Fin k) (Fin k) ℝ}

/-- A comparison of the forms passes to the Gram-Schmidt norms, by Equation 8.1. -/
private theorem norm_gramSchmidtVector_le (hΓ : Γ.PosDef) (hΓ' : Γ'.PosDef) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ y, quad Γ' y ≤ r * quad Γ y)
    (j : Fin k) : ‖gramSchmidt ℝ (c Γ') j‖ ≤ √r * ‖gramSchmidt ℝ (c Γ) j‖ := by
  obtain ⟨y, hy, e⟩ := (isLeast_gs hΓ j).1
  have le : ‖gramSchmidt ℝ (c Γ') j‖ ^ 2 ≤ r * quad Γ y := ((isLeast_gs hΓ' j).2 ⟨y, hy, rfl⟩).trans (h y)
  exact le_of_sq_le_sq (by rwa [mul_pow, sq_sqrt hr, ← e]) (by positivity)

variable (hΓ : Γ.PosDef) (hΓ' : Γ'.PosDef) {ζ : Sp Γ} (e : Γ' = Γ + vecMulVec (co ζ) (co ζ))
include hΓ hΓ' e

/-- The distribution of `ξ + x ζ` is `𝒩_((Id + ζ ⊗ ζ)/2π)` on `V_ψ`; use Theorem 7.3. -/
private theorem integral_widen {f : Sp Γ → ℝ} (hf : IsAcceptanceFunction f) :
    ∫ x, f (of Γ (co x)) ∂gaussianMeasure (Sp Γ') 1 - ∫ x, f x ∂gaussianMeasure (Sp Γ) 1 = ⟪grd f ζ, ζ⟫_ℝ := by
  rw [inner_grd hf, ← map_add_smul_cgauss, ← map_widen hΓ hΓ' e,
    integral_map (by fun_prop) hf.measurable.aestronglyMeasurable]

/-- The matrix determinant lemma. -/
private theorem covol_widen : covolume (spannedLattice (c Γ')) = √(1 + ‖ζ‖ ^ 2) * covolume (spannedLattice (c Γ)) := by
  have det : Γ'.det = Γ.det * (1 + quad Γ⁻¹ (co ζ)) := by
    simpa [e] using det_add_smul_vecMulVec hΓ.isUnit_det 1 (co ζ)
  rw [covol_c hΓ, covol_c hΓ', ← sqrt_mul (by positivity), det, normSq_eq hΓ, mul_comm]

/-- `yᵀ Γ y ≤ yᵀ (Γ + ζ ζᵀ) y ≤ (1 + ζᵀ Γ⁻¹ ζ) yᵀ Γ y` by the Cauchy-Schwarz inequality; use Equation 8.1. -/
private theorem norm_gs_widen (j : Fin k) :
    ∃ r ∈ Set.Icc 1 √(1 + ‖ζ‖ ^ 2), ‖gramSchmidt ℝ (c Γ') j‖ = r * ‖gramSchmidt ℝ (c Γ) j‖ := by
  have hq (y) : quad Γ' y = quad Γ y + (co ζ ⬝ᵥ y) ^ 2 := by rw [e, map_add, Pi.add_apply, quad_vecMulVec]
  have lower (y) : quad Γ y ≤ 1 * quad Γ' y := by
    rw [hq, one_mul]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have upper (y) : quad Γ' y ≤ (1 + ‖ζ‖ ^ 2) * quad Γ y := by
    rw [hq, normSq_eq hΓ, add_mul, one_mul]
    exact add_le_add_right (dotProduct_sq_le hΓ _ y) _
  have pos : 0 < ‖gramSchmidt ℝ (c Γ) j‖ :=
    norm_pos_iff.2 (InnerProductSpace.gramSchmidt_ne_zero j (linearIndependent_c hΓ))
  refine ⟨_, ⟨(one_le_div pos).2 ?_, (div_le_iff₀ pos).2 ?_⟩, (div_mul_cancel₀ _ pos.ne').symm⟩
  · simpa using norm_gramSchmidtVector_le hΓ' hΓ zero_le_one lower j
  · exact norm_gramSchmidtVector_le hΓ hΓ' (by positivity) upper j

end Sp

/-! ## Lemma 8.4 -/

namespace Rep

variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [Emb K] {B : Matrix (Fin n) (Fin n) K} {τ2 : K}
  {ψ : Rep K n} {a : Vec (Fin n) → ℝ}

/-- PAPER. P03 (Rank-one update, before Lemma 8.4): the row `𝐰ᵀ = ζᵀ/τ` replaces `Γ` by `Γ + ζ ζᵀ`. -/
theorem G_widen (hd : Data B τ2) (w : Fin ψ.k → K) :
    (ψ.widen w).G B τ2 = ψ.G B τ2 + vecMulVec (Sp.co (ψ.zeta B τ2 w)) (Sp.co (ψ.zeta B τ2 w)) := by
  ext i j
  rw [G, gram_widen]
  change re (_ + τ2 * (w i * w j)) = re _ + √(re τ2) * re (w i) * (√(re τ2) * re (w j))
  rw [map_add, map_mul, map_mul]
  linear_combination -(re (w i) * re (w j)) * mul_self_sqrt hd.re_pos.le

/-- PAPER. P03 Lemma 8.4, part (a), for `ζ = τ 𝐰` with `𝐰` over the field of the data, as in Section 11.1. -/
theorem dilate_widen (hd : Data B τ2) (h : ψ.Valid) (ha : IsAcceptOn (latK B) a) (w : Fin ψ.k → K) :
    (∀ x, (ψ.widen w).acc B τ2 a (Sp.of _ x) = ψ.acc B τ2 a (Sp.of _ x)) ∧
      (ψ.widen w).A B τ2 a - ψ.A B τ2 a = ⟪grd (ψ.acc B τ2 a) (ψ.zeta B τ2 w), ψ.zeta B τ2 w⟫_ℝ ∧
      covolume ((ψ.widen w).M B τ2) = √(1 + ‖ψ.zeta B τ2 w‖ ^ 2) * covolume (ψ.M B τ2) ∧
      ∀ j, ∃ r ∈ Set.Icc 1 √(1 + ‖ψ.zeta B τ2 w‖ ^ 2),
        ‖gramSchmidt ℝ (Sp.c ((ψ.widen w).G B τ2)) j‖ = r * ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ := by
  have old := posDef_G hd h
  have new := posDef_G hd (ψ := ψ.widen w) h
  have update := G_widen (ψ := ψ) hd w
  exact ⟨fun _ => rfl, Sp.integral_widen old new update (isAcceptOn_acc (τ2 := τ2) h ha).toIsAcceptanceFunction,
    Sp.covol_widen old new update, Sp.norm_gs_widen old new update⟩

/-- PAPER. P03 Lemma 8.4, part (a), for real data and every `ζ ∈ V_ψ`; the row `ζᵀ/τ` is appended to `W`. -/
theorem dilate_update {B : Matrix (Fin n) (Fin n) ℝ} {τ2 : ℝ} {ψ : Rep ℝ n} (hd : Data B τ2) (h : ψ.Valid)
    (ha : IsAcceptOn (latK B) a) (ζ : ψ.V B τ2) :
    let ψ' := ψ.widen ((√τ2)⁻¹ • Sp.co ζ)
    ψ'.G B τ2 = ψ.G B τ2 + vecMulVec (Sp.co ζ) (Sp.co ζ) ∧
      (∀ x, ψ'.acc B τ2 a (Sp.of _ x) = ψ.acc B τ2 a (Sp.of _ x)) ∧
      ψ'.A B τ2 a - ψ.A B τ2 a = ⟪grd (ψ.acc B τ2 a) ζ, ζ⟫_ℝ ∧
      covolume (ψ'.M B τ2) = √(1 + ‖ζ‖ ^ 2) * covolume (ψ.M B τ2) ∧
      ∀ j, ∃ r ∈ Set.Icc 1 √(1 + ‖ζ‖ ^ 2), ‖gramSchmidt ℝ (Sp.c (ψ'.G B τ2)) j‖ =
        r * ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ := by
  have row : ψ.zeta B τ2 ((√τ2)⁻¹ • Sp.co ζ) = ζ :=
    congrArg (Sp.of _) (smul_inv_smul₀ hd.sqrt_pos.ne' (Sp.co ζ))
  simpa only [row] using And.intro (G_widen hd ((√τ2)⁻¹ • Sp.co ζ)) (dilate_widen hd h ha ((√τ2)⁻¹ • Sp.co ζ))

/-- `∫_0^1 a_ψ(x', t) dt = a_ψ'(x')` -/
private theorem acc_drop (hk : 2 ≤ ψ.k) (hl : ψ.drop.k ≤ ψ.k) (ha : IsAcceptanceFunction a) (x : ψ.V B τ2)
    (hx : Sp.co x ψ.last = 0) :
    avg (ψ.acc B τ2 a) (Sp.e _ ψ.last) x = ψ.drop.acc B τ2 a (Sp.of _ (Sp.co x ∘ Fin.castLE hl)) := by
  have hle : ψ.k ≤ n := ψ.le
  have hd : ψ.drop.k = ψ.k - 1 := max_eq_right (by omega)
  rw [avg, acc, integral_cube_succ (M := n - ψ.k) (by omega) (isAccept_point ha _)]
  congr with t
  unfold acc point
  congr with z
  refine congrArg (fun y => a (WithLp.toLp 2 (B.map re *ᵥ (ψ.U.map (↑) : Matrix _ _ ℝ)⁻¹ᵀ *ᵥ y))) (funext fun i => ?_)
  unfold glue
  rcases lt_trichotomy i.val (ψ.k - 1) with hi | hi | hi
  · have ne : (⟨i, by omega⟩ : Fin ψ.k) ≠ ψ.last := Fin.ne_of_val_ne hi.ne
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    simp [Sp.e, ne, Fin.castLE]
  · have eq : (⟨i, by omega⟩ : Fin ψ.k) = ψ.last := Fin.ext hi
    rw [dite_eq_left (by omega), dite_eq_right (by omega), eq]
    simp only
    rw [dite_eq_left (by omega)]
    simp [Sp.e, hx]
  · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    simp only
    rw [dite_eq_right (by omega)]
    congr 2
    omega

variable (hd : Data B τ2) (h : ψ.Valid) (ha : IsAcceptOn (latK B) a)
  (hι : exp (-π * ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) ψ.last‖ ^ 2) ≤ ι) (hι' : ι ≤ 1 / 5)
include hd h ha hι hι'

/-- The last display of the proof, for a splitting `x = em (pr x) + x_k 𝐞_k`. -/
private theorem abs_A_sub_le {X : Type} [MeasurableSpace X] {pr : ψ.V B τ2 → X} {em : X → ψ.V B τ2} (hp : Measurable pr)
    (hm : Measurable em) (split : ∀ x, x = em (pr x) + Sp.co x ψ.last • Sp.e _ ψ.last) :
    |ψ.A B τ2 a - ∫ y, avg (ψ.acc B τ2 a) (Sp.e _ ψ.last) (em y) ∂(gaussianMeasure _ 1).map pr| ≤ 1.01 * ι := by
  have hG : (ψ.G B τ2).PosDef := posDef_G hd h
  obtain ⟨s₀, h₀, law⟩ := Sp.exists_map_given_schurAt hG ψ.last hp hm split
  have width : √(Sp.schurAt (ψ.G B τ2) ψ.last) = ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) ψ.last‖ :=
    Sp.sqrt_schurAt hG fun i => Nat.le_sub_one_of_lt i.2
  have hf : IsAcceptOn (ψ.Z B τ2) (ψ.acc B τ2 a) := isAcceptOn_acc h ha
  exact abs_integral_sub_avg_le (sqrt_pos.2 (Sp.schurAt_pos hG _)) (width ▸ hι) hι' hf.toIsAcceptanceFunction
    (hf.per _ (Submodule.subset_span ⟨ψ.last, rfl⟩)) hp hm h₀ law

/-- The case `k ≥ 2` of part (b). -/
private theorem abs_A_drop_sub_le (hk : 2 ≤ ψ.k) : |ψ.drop.A B τ2 a - ψ.A B τ2 a| ≤ 1.01 * ι := by
  have le : ψ.drop.k ≤ ψ.k := ψ.drop_le
  have rank : ψ.drop.k = ψ.k - 1 := max_eq_right (by omega)
  let pr (x : ψ.V B τ2) : ψ.drop.V B τ2 := Sp.of _ (Sp.co x ∘ Fin.castLE le)
  let em (y : ψ.drop.V B τ2) : ψ.V B τ2 := Sp.of _ fun i => if hi : i.val < ψ.drop.k then Sp.co y ⟨i, hi⟩ else 0
  have hem : Continuous em := Sp.continuous_of.comp (continuous_pi fun i => by split <;> fun_prop)
  have split (x) : x = em (pr x) + Sp.co x ψ.last • Sp.e _ ψ.last := by
    refine Sp.co.injective (funext fun i => ?_)
    by_cases hi : i.val < ψ.drop.k
    · simp [em, pr, Sp.e, hi, Fin.ne_of_val_ne (j := ψ.last) (hi.trans_eq rank).ne]
    · obtain rfl : i = ψ.last := le_antisymm (Nat.le_sub_one_of_lt i.2) (rank.ge.trans (not_lt.1 hi))
      simp [em, Sp.e, hi]
  have law : (gaussianMeasure _ 1).map pr = gaussianMeasure _ 1 :=
    Sp.map_lead (posDef_G hd h) le (posDef_G hd (ψ := ψ.drop) h) (by rw [G, gram_drop]; rfl)
  have average (y) : avg (ψ.acc B τ2 a) (Sp.e _ ψ.last) (em y) = ψ.drop.acc B τ2 a y := by
    rw [acc_drop hk le ha.toIsAcceptanceFunction _ (by simp [em, last, rank])]
    exact congrArg _ (Sp.co.injective (funext fun i => by simp [em]))
  have key := abs_A_sub_le hd h ha hι hι' (by fun_prop) hem.measurable split
  simp only [law, average] at key
  rwa [abs_sub_comm]

/-- The case `k = 1` of part (b). -/
private theorem abs_A_sub_mean_le (hk : ψ.k = 1) : |ψ.A B τ2 a - mean (latK B) a| ≤ 1.01 * ι := by
  have := (Sp.spans_e (Γ := ψ.G B τ2)).isProbabilityMeasure_unif
  obtain ⟨hf, same_mean, -⟩ := frame hd h ha
  have line (x : ψ.V B τ2) : x = 0 + Sp.co x ψ.last • Sp.e _ ψ.last := by
    refine Sp.co.injective (funext fun i => ?_)
    obtain rfl : i = ψ.last := Fin.ext (by omega)
    simp [Sp.e]
  have const (x) : avg (ψ.acc B τ2 a) (Sp.e _ ψ.last) x = avg (ψ.acc B τ2 a) (Sp.e _ ψ.last) 0 := by
    rw [line x, avg_add_smul (hf.per _ (Submodule.subset_span ⟨ψ.last, rfl⟩))]
  have average : avg (ψ.acc B τ2 a) (Sp.e _ ψ.last) 0 = mean (latK B) a := by
    rw [← same_mean, Z, ← mean_avg Sp.spans_e hf (Sp.e _ ψ.last)]
    simp [mean, const]
  simpa [average] using abs_A_sub_le hd h ha hι hι' (pr := fun _ => ()) measurable_const measurable_const line

omit hd h ha hι hι' in
/-- PAPER. P03 Lemma 8.4, part (b). -/
theorem dilate_drop (hd : Data B τ2) (h : ψ.Valid) (ha : IsAcceptOn (latK B) a)
    (hι : exp (-π * ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) ψ.last‖ ^ 2) ≤ ι) (hι' : ι ≤ 1 / 5) :
    (2 ≤ ψ.k → |ψ.drop.A B τ2 a - ψ.A B τ2 a| ≤ 1.01 * ι) ∧ (ψ.k = 1 → |ψ.A B τ2 a - mean (latK B) a| ≤ 1.01 * ι) :=
  ⟨abs_A_drop_sub_le hd h ha hι hι', abs_A_sub_mean_le hd h ha hι hι'⟩

end Rep

end QL.P03

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Form.Basic
import QL.Gauss.Continuous.Coord
import QL.Num.Special.Exp
import Mathlib.Analysis.Calculus.SmoothSeries
import QL.Gauss.Family.Sum
public import QL.Gauss.Weight.Mild
import QL.LinAlg.Matrix.Inverse
public import QL.LinAlg.Gram.Definite
import QL.Num.Interval.Tactic
import QL.LinAlg.Gram.Reversed
import QL.LinAlg.Euclid.Norm

/-! # The gradient of the periodic Gaussian function, in coordinates (proof of Lemma 34.7)

The lattice `L` with the width `s` is `ℤ^ι` with the form `A`, and `L^♯` with the width `1/s` is `ℤ^ι` with the form
`A⁻¹`. Step 1 differentiates Poisson's formula, Step 2 bounds the terms of the resulting series. -/

namespace QL.Pair

open Matrix Real

variable {ι : Type} [Fintype ι] {A B : Matrix ι ι ℝ}

/-! ## The function `τ e^(-π τ²)` -/

/-- Proof of 34.7, Step 2: `τ e^(-a τ²) ≤ (2ae)^(-1/2)`, for `q = τ²`. -/
private theorem sqrt_mul_exp_le_inv {q a : ℝ} (hq : 0 ≤ q) (ha : 0 < a) : √q * exp (-a * q) ≤ (√(2 * a * exp 1))⁻¹ := by
  have := rpow_mul_exp_neg_le hq ha one_half_pos
  rwa [← sqrt_eq_rpow, ← sqrt_eq_rpow, ← neg_mul, div_div, ← mul_assoc, one_div, sqrt_inv] at this

/-- Proof of 34.7, Step 2: `τ e^(-π τ²) ≤ 0.35 e^(-π τ² / 2)`. -/
private theorem sqrt_mul_exp_le {q : ℝ} (hq : 0 ≤ q) : √q * exp (-π * q) ≤ 0.35 * exp (-π * (q / 2)) :=
  calc √q * exp (-π * q) = √q * exp (-(π / 2) * q) * exp (-π * (q / 2)) := by rw [mul_assoc, ← exp_add]; ring_nf
    _ ≤ 0.35 * exp (-π * (q / 2)) := by gcongr; exact (sqrt_mul_exp_le_inv hq pi_div_two_pos).trans (by interval)

/-- Proof of 34.7, Step 2: `τ e^(-π τ²) ≤ (2πe)^(-1/2) ≤ 1/4`. -/
public theorem sqrt_mul_exp_le_quarter {q : ℝ} (hq : 0 ≤ q) : √q * exp (-π * q) ≤ 1 / 4 :=
  (sqrt_mul_exp_le_inv hq pi_pos).trans (by interval)

/-! ## The terms `ρ(x) b(x, u)` -/

private theorem abs_pair_le (hB : B.PosDef) (x u : ι → ℝ) : |B.bilin x u| ≤ √(quad B x) * √(quad B u) := by
  rw [← sqrt_mul (hB.quad_nonneg x)]
  exact abs_le_sqrt (bilin_sq_le hB.posSemidef x u)

private theorem abs_exp_mul_pair_le (hB : B.PosDef) (x u : ι → ℝ) :
    |exp (-π * quad B x) * B.bilin x u| ≤ 0.35 * √(quad B u) * exp (-π * (quad B x / 2)) :=
  calc |exp (-π * quad B x) * B.bilin x u| = exp (-π * quad B x) * |B.bilin x u| := by rw [abs_mul, abs_exp]
    _ ≤ exp (-π * quad B x) * (√(quad B x) * √(quad B u)) := by gcongr; exact abs_pair_le hB x u
    _ = √(quad B u) * (√(quad B x) * exp (-π * quad B x)) := by ring
    _ ≤ √(quad B u) * (0.35 * exp (-π * (quad B x / 2))) := by
      gcongr _ * ?_
      exact sqrt_mul_exp_le (hB.quad_nonneg x)
    _ = 0.35 * √(quad B u) * exp (-π * (quad B x / 2)) := by ring

private theorem quad_add_smul (hB : B.PosDef) (x u : ι → ℝ) (t : ℝ) :
    quad B (x + t • u) = quad B x + 2 * (t * B.bilin x u) + t ^ 2 * quad B u := by
  rw [quad_add hB.isSymm, map_smul, quad_smul_vec, smul_eq_mul]

/-- Proof of 34.7, Step 2: `‖ξ - χ‖² ≥ (49/64) ‖ξ‖²` for `‖ξ‖ ≥ 8 ‖χ‖`. -/
private theorem le_quad_sub (hB : B.PosDef) {x c : ι → ℝ} (h : 64 * quad B c ≤ quad B x) :
    49 / 64 * quad B x ≤ quad B (x - c) := by
  have hx := hB.quad_nonneg x
  have hc := hB.quad_nonneg c
  have root_le : 8 * √(quad B c) ≤ √(quad B x) := le_sqrt_of_sq_le (by rw [mul_pow, sq_sqrt hc]; linarith)
  calc 49 / 64 * quad B x = (7 / 8 * √(quad B x)) ^ 2 := by rw [mul_pow, sq_sqrt hx]; norm_num
    _ ≤ (√(quad B x) - √(quad B c)) ^ 2 := by gcongr; linarith
    _ = quad B x - 2 * (√(quad B x) * √(quad B c)) + quad B c := by rw [sub_sq, sq_sqrt hx, sq_sqrt hc, mul_assoc]
    _ ≤ quad B x - 2 * B.bilin x c + quad B c := by gcongr; exact le_of_abs_le (abs_pair_le hB x c)
    _ = quad B (x + (-1 : ℝ) • c) := by rw [quad_add_smul hB]; ring
    _ = quad B (x - c) := by rw [neg_one_smul, sub_eq_add_neg]

/-! ## Step 1: the derivative of Poisson's formula -/

/-- `ρ_s(y) b(y, u)` for the point `y` of `L` with the coordinates `z`. -/
private noncomputable def moment (A : Matrix ι ι ℝ) (u : ι → ℝ) (z : ι → ℤ) : ℝ :=
  exp (-π * quad A fun i => z i) * ((fun i => (z i : ℝ)) ⬝ᵥ u)

/-- `2π b(y, c)` for the point `y` of `L` with the coordinates `z`. -/
private noncomputable def angle (c : ι → ℝ) (z : ι → ℤ) : ℝ := 2 * π * ((fun i => (z i : ℝ)) ⬝ᵥ c)

/-- The terms `ρ_s(y) b(y, u) cos(2π b(y, χ))` cancel under `y ↦ -y`. -/
private theorem tsum_moment_mul_cos (A : Matrix ι ι ℝ) (c u : ι → ℝ) : ∑' z, moment A u z * cos (angle c z) = 0 := by
  have odd (z : ι → ℤ) : moment A u (-z) * cos (angle c (-z)) = -(moment A u z * cos (angle c z)) := by
    have cast_neg : (fun i => ((-z) i : ℝ)) = (-1 : ℝ) • fun i => (z i : ℝ) := by ext; simp
    rw [moment, angle, cast_neg, quad_smul_vec, smul_dotProduct, smul_dotProduct]
    simp [moment, angle]
  refine self_eq_neg.1 ?_
  calc ∑' z, moment A u z * cos (angle c z) = ∑' z, moment A u (-z) * cos (angle c (-z)) :=
        ((Equiv.neg _).tsum_eq _).symm
    _ = -∑' z, moment A u z * cos (angle c z) := by simp only [odd, tsum_neg]

variable [DecidableEq ι]

private theorem summable_exp_quad_div (hB : B.PosDef) (c : ι → ℝ) {k : ℝ} (hk : 0 < k) :
    Summable fun w : ι → ℤ => exp (-π * (quad B (fun i => w i - c i) / k)) := by
  simpa only [GaussSummable, map_smul, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul] using
    gaussSummable_form (hB.smul (inv_pos.2 hk)) c

private theorem summable_moment (hA : A.PosDef) (u : ι → ℝ) : Summable fun z => ‖moment A u z‖ := by
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
    ((summable_exp_quad_div hA 0 two_pos).mul_left (0.35 * √(quad A (A⁻¹ *ᵥ u))))
  have pair_inv : A.bilin (fun i => z i) (A⁻¹ *ᵥ u) = (fun i => (z i : ℝ)) ⬝ᵥ u := by
    rw [bilin_apply, mulVec_inv_cancel A hA.isUnit_det]
  simpa [moment, pair_inv] using abs_exp_mul_pair_le hA (fun i => z i) (A⁻¹ *ᵥ u)

private theorem tsum_moment_mul_exp (hA : A.PosDef) (c u : ι → ℝ) :
    ∑' z, moment A u z * Complex.exp (angle c z * Complex.I) = (∑' z, moment A u z * sin (angle c z) : ℝ) *
      Complex.I := by
  have summable (g : ℝ → ℝ) (hg : ∀ x, |g x| ≤ 1) : Summable fun z => ((moment A u z * g (angle c z) : ℝ) : ℂ) := by
    refine (summable_moment hA u).of_norm_bounded fun z => ?_
    rw [Complex.norm_real, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hg _)
  calc ∑' z, moment A u z * Complex.exp (angle c z * Complex.I)
      = ∑' z, (((moment A u z * cos (angle c z) : ℝ) : ℂ) + (moment A u z * sin (angle c z) : ℝ) * Complex.I) := by
        simp only [Complex.exp_ofReal_mul_I, Complex.ofReal_mul, mul_add, mul_assoc]
    _ = (∑' z, moment A u z * cos (angle c z) : ℝ) + (∑' z, moment A u z * sin (angle c z) : ℝ) * Complex.I := by
        rw [(summable cos abs_cos_le_one).tsum_add ((summable sin abs_sin_le_one).mul_right _), tsum_mul_right,
          Complex.ofReal_tsum, Complex.ofReal_tsum]
    _ = (∑' z, moment A u z * sin (angle c z) : ℝ) * Complex.I := by
        rw [tsum_moment_mul_cos, Complex.ofReal_zero, zero_add]

/-- (Poisson) for the lattice `L^♯` and the width `1/s`. -/
private theorem formMass_inv_eq (hA : A.PosDef) (c : ι → ℝ) : (formMass A⁻¹ c : ℂ) =
    (√A.det : ℝ) * ∑' z : ι → ℤ, exp (-π * quad A fun i => z i) * Complex.exp (angle c z * Complex.I) := by
  rw [formMass_inv_poisson hA]
  refine congrArg _ (tsum_congr fun z => ?_)
  rw [angle, Complex.ofReal_exp, ← Complex.exp_add, dotProduct_comm]
  congr 1
  push_cast
  ring

/-- The derivative of the left-hand side `∑ ρ_s(y) e^(2πi b(y, c))` of the identity. -/
private theorem hasDerivAt_series (hA : A.PosDef) (c u : ι → ℝ) :
    HasDerivAt
      (fun t : ℝ => ∑' z : ι → ℤ, exp (-π * quad A fun i => z i) * Complex.exp (angle (c - t • u) z * Complex.I))
      (∑' z, -(2 * π * Complex.I) * (moment A u z * Complex.exp (angle c z * Complex.I))) 0 := by
  have termwise (z : ι → ℤ) (t : ℝ) : HasDerivAt
      (fun t : ℝ => exp (-π * quad A fun i => z i) * Complex.exp (angle (c - t • u) z * Complex.I))
      (-(2 * π * Complex.I) * (moment A u z * Complex.exp (angle (c - t • u) z * Complex.I))) t := by
    have inner : HasDerivAt (fun t : ℝ => angle (c - t • u) z) (-(2 * π * ((fun i => (z i : ℝ)) ⬝ᵥ u))) t := by
      simp only [angle, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      simpa only [one_mul, mul_neg] using (((hasDerivAt_id' t).mul_const _).const_sub _).const_mul (2 * π)
    convert (inner.ofReal_comp.mul_const Complex.I).cexp.const_mul _ using 1
    rw [moment]
    push_cast
    ring
  have bound (z : ι → ℤ) (t : ℝ) :
      ‖-(2 * π * Complex.I) * (moment A u z * Complex.exp (angle (c - t • u) z * Complex.I))‖ ≤
        ‖-(2 * π * Complex.I)‖ * ‖moment A u z‖ := by
    rw [norm_mul, norm_mul (_ : ℂ) (Complex.exp _), Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
  have at_zero : Summable fun z : ι → ℤ =>
      exp (-π * quad A fun i => z i) * Complex.exp (angle (c - (0 : ℝ) • u) z * Complex.I) := by
    refine (gaussSummable_form_zero hA).of_norm_bounded fun z => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_of_nonneg (exp_pos _).le]
  simpa only [zero_smul, sub_zero] using hasDerivAt_tsum ((summable_moment hA u).mul_left _) termwise bound at_zero 0

/-- The derivative of the right-hand side `ρ_{1/s}(L^♯ + c)` of the identity. -/
private theorem hasDerivAt_formMass (hB : B.PosDef) (c u : ι → ℝ) :
    HasDerivAt (fun t : ℝ => formMass B (c - t • u))
      (-(2 * π) * ∑' w : ι → ℤ, exp (-π * quad B fun i => w i - c i) * B.bilin (fun i => w i - c i) u) 0 := by
  have points : GaussPoints fun w : ι → ℤ => WithLp.toLp 2 fun i => (w i : ℝ) := fun s hs => by
    simpa only [quad_one, gaussianWeight, EuclideanSpace.norm_sq_eq_dot, Pi.zero_apply, sub_zero] using
      summable_exp_quad_div (PosDef.one (n := ι)) 0 (pow_pos hs 2)
  have family := GaussFamily.qf (n := 1) (Z := fun _ => op B) (x₀ := (0 : ℝ))
    (c := fun t => WithLp.toLp 2 (-c) + t • WithLp.toLp 2 u) contDiffAt_const (by fun_prop) hB.pos_op
  have slope (x : EuclideanSpace ℝ ι) : HasDerivAt (fun t : ℝ => quad B (x.ofLp + -c + t • u))
      (2 * B.bilin (x.ofLp + -c) u) 0 := by
    simp only [quad_add_smul hB]
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const _).const_mul 2).const_add _).fun_add
      ((hasDerivAt_pow 2 0).mul_const _)
  simp only [qf_op, WithLp.ofLp_add, WithLp.ofLp_smul, ← add_assoc] at family
  have termwise := family.hasDerivAt_tsum points slope (.const (1 : ℝ))
  simp only [smul_eq_mul, mul_one, zero_smul, add_zero, mul_left_comm _ (2 : ℝ), tsum_mul_left] at termwise
  convert termwise using 1
  · ext t
    exact tsum_congr fun w => congrArg (fun x => exp (-π * quad B x))
      (funext fun i => by simp; ring)
  · rw [← mul_assoc, mul_neg]
    rfl

/-- The two derivatives are equal. -/
private theorem tsum_pair_eq (hA : A.PosDef) (c u : ι → ℝ) :
    ∑' w : ι → ℤ, exp (-π * quad A⁻¹ fun i => w i - c i) * A⁻¹.bilin (fun i => c i - w i) u =
      √A.det * ∑' z, moment A u z * sin (angle c z) := by
  have flip (w : ι → ℤ) : A⁻¹.bilin (fun i => w i - c i) u = -1 * A⁻¹.bilin (fun i => c i - w i) u := by
    rw [← smul_eq_mul, ← LinearMap.map_smul₂]
    congr 2
    ext
    simp
  have real (y : ℝ) : -(2 * π * Complex.I) * (y * Complex.I) = (2 * π * y : ℝ) := by
    push_cast
    linear_combination -(2 * π * y) * Complex.I_sq
  have right := (hasDerivAt_formMass hA.inv c u).ofReal_comp
  simp only [formMass_inv_eq hA] at right
  have same := right.unique ((hasDerivAt_series hA c u).const_mul _)
  simp only [flip, mul_left_comm _ (-1 : ℝ), tsum_mul_left, tsum_moment_mul_exp hA, real] at same
  rw [← Complex.ofReal_mul, Complex.ofReal_inj] at same
  exact mul_left_cancel₀ two_pi_pos.ne' (by linarith)

/-- Step 1 in the proof of Lemma 34.7, in coordinates. -/
public theorem ex_mul_sin (hA : A.PosDef) (c u : ι → ℝ) :
    (formLaw A 0).expectation (fun z => (fun i => (z i : ℝ)) ⬝ᵥ u * sin (2 * π * ((fun i => (z i : ℝ)) ⬝ᵥ c))) =
      (∑' w : ι → ℤ, exp (-π * quad A⁻¹ fun i => w i - c i) * A⁻¹.bilin (fun i => c i - w i) u) / formMass A⁻¹ 0 := by
  have mass_pos : 0 < formMass A⁻¹ 0 := formMass_pos hA.inv 0
  rw [tsum_pair_eq hA, formLaw, ex_gaussianLaw (gaussSummable_form hA 0), ← formMass, formMass_zero_eq_inv hA]
  simp only [moment, angle, Pi.zero_apply, sub_zero, mul_assoc]
  field_simp

/-! ## Step 2: bounds for the terms -/

/-- Step 2 in the proof of Lemma 34.7: the terms for `ξ ≠ 0`. -/
public theorem abs_tsum_pair_sub_le (hB : B.PosDef) {c : ι → ℝ}
    (hc : ∀ w : ι → ℤ, w ≠ 0 → 64 * quad B c ≤ quad B fun i => w i) (u : ι → ℝ) :
    |∑' w : ι → ℤ, exp (-π * quad B fun i => w i - c i) * B.bilin (fun i => c i - w i) u -
      exp (-π * quad B c) * B.bilin c u| ≤ 0.35 * √(quad B u) * (formMass ((4 : ℝ)⁻¹ • B) 0 - 1) := by
  have wide : ((4 : ℝ)⁻¹ • B).PosDef := hB.smul (by norm_num)
  have flip (w : ι → ℤ) : quad B (fun i => w i - c i) = quad B fun i => c i - w i :=
    (quad_neg ..).symm.trans (congrArg _ (funext fun _ => neg_sub ..))
  have term_le (w : ι → ℤ) : ‖exp (-π * quad B fun i => w i - c i) * B.bilin (fun i => c i - w i) u‖ ≤
      0.35 * √(quad B u) * exp (-π * (quad B (fun i => w i - c i) / 2)) := by
    rw [flip]
    exact abs_exp_mul_pair_le hB _ u
  have far (w : ι → ℤ) (hw : w ≠ 0) : quad ((4 : ℝ)⁻¹ • B) (fun i => w i) ≤ quad B (fun i => w i - c i) / 2 := by
    have half_le : 1 / 2 * quad B (fun i => w i) ≤ quad B fun i => w i - c i :=
      calc 1 / 2 * quad B (fun i => w i) ≤ 49 / 64 * quad B fun i => w i :=
            mul_le_mul_of_nonneg_right (by norm_num) (hB.quad_nonneg _)
        _ ≤ quad B fun i => w i - c i := le_quad_sub hB (hc w hw)
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    linarith
  have summable := Summable.of_norm_bounded ((summable_exp_quad_div hB c two_pos).mul_left _) term_le
  have majorant := ((gaussSummable_form_zero wide).subtype (· ∉ ({0} : Finset (ι → ℤ)))).mul_left (0.35 * √(quad B u))
  rw [← summable.sum_add_tsum_subtype_compl {0}, Finset.sum_singleton, flip]
  simp only [Pi.zero_apply, Int.cast_zero, sub_zero, add_sub_cancel_left]
  rw [formMass_zero_sub_one wide, ← gaussianSum_equiv (Equiv.subtypeEquivRight fun _ => Finset.notMem_singleton),
    gaussianSum, ← tsum_mul_left, ← norm_eq_abs]
  refine tsum_of_norm_bounded majorant.hasSum fun w => (term_le w).trans ?_
  simp only [Function.comp]
  gcongr _ * exp ?_
  exact mul_le_mul_of_nonpos_left (far w (Finset.notMem_singleton.1 w.2)) (neg_nonpos.2 pi_pos.le)

/-- Proof of 34.7, Step 2: `‖ξ‖ ≥ 1 / R₁` for `ξ ∈ L^♯ ∖ 0`. For the least `l` with `b(ξ, e_l) ≠ 0` the number
`b(ξ, ẽ_l) = b(ξ, e_l)` is a nonzero integer: `exists_inv_gsSq_le_quad_inv`. -/
public theorem one_le_mul_quad_inv {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosDef) {R : ℝ}
    (h : ∀ i, gsSq G i ≤ R) {w : Fin r → ℤ} (hw : w ≠ 0) : 1 ≤ R * quad G⁻¹ fun i => w i := by
  obtain ⟨l, le⟩ := exists_inv_gsSq_le_quad_inv hG hw
  calc 1 ≤ gsSq G l * quad G⁻¹ fun i => w i := (inv_le_iff_one_le_mul₀' (gsSq_pos hG l)).1 le
    _ ≤ R * quad G⁻¹ fun i => w i :=
      mul_le_mul_of_nonneg_right (h l) (Matrix.PosSemidef.quad_nonneg hG.inv.posSemidef _)

end QL.Pair

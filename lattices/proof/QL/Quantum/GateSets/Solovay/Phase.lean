/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Data.Real.Complex
public import QL.Quantum.GateSets.Solovay.Numeric
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import QL.Num.Special.Circle
public import QL.Analysis.Fourier.Exp

/-! # Global phases of unitary matrices (vMW12, Section 4.3.1)

A phase that brings one matrix of `SU(d)` close to another is close to a `d`-th root of unity; the polar angle of
a determinant that is known approximately; the phase shifts of a unitary matrix that lie in `SU(d)`. -/

public section

namespace QL.VMW12

open Complex Matrix
open scoped Real Matrix.Norms.L2Operator

/-! ### Determinants near one -/

private theorem norm_prod_sub_one_le {s : Multiset ℂ} {δ M : ℝ} (hM : 1 ≤ M)
    (h : ∀ z ∈ s, ‖z - 1‖ ≤ δ ∧ ‖z‖ ≤ M) : ‖s.prod - 1‖ ≤ s.card * δ * M ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    obtain ⟨near, bounded⟩ := h z (Multiset.mem_cons_self ..)
    have rest := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have δ_nonneg : 0 ≤ δ := (norm_nonneg _).trans near
    calc ‖(z ::ₘ s).prod - 1‖ = ‖z * (s.prod - 1) + (z - 1)‖ := by rw [Multiset.prod_cons]; ring_nf
      _ ≤ ‖z‖ * ‖s.prod - 1‖ + ‖z - 1‖ := (norm_add_le ..).trans (by rw [norm_mul])
      _ ≤ M * (s.card * δ * M ^ s.card) + δ * M ^ (s.card + 1) := by
          gcongr
          exact near.trans (le_mul_of_one_le_right δ_nonneg (one_le_pow₀ hM))
      _ = (z ::ₘ s).card * δ * M ^ (z ::ₘ s).card := by
        rw [Multiset.card_cons]
        push_cast
        ring

variable {n : Type} [Fintype n] [DecidableEq n] {A U W : Matrix n n ℂ} {c : ℂ} {η : ℝ}

section
variable [Nonempty n]

theorem norm_le_two_of_near (hU : U ∈ unitaryGroup n ℂ) (h : ‖A - U‖ ≤ 1) : ‖A‖ ≤ 2 :=
  calc ‖A‖ ≤ ‖U‖ + ‖A - U‖ := norm_le_norm_add_norm_sub' ..
    _ ≤ 1 + 1 := add_le_add (CStarRing.norm_of_mem_unitary hU).le h
    _ = 2 := one_add_one_eq_two

/-- The determinant is the product of the eigenvalues, and each of them is near one. -/
theorem norm_det_sub_one_le {M : ℝ} (hM : 1 ≤ M) (hA : ‖A‖ ≤ M) :
    ‖A.det - 1‖ ≤ Fintype.card n * ‖A - 1‖ * M ^ Fintype.card n := by
  have card_roots : A.charpoly.roots.card = Fintype.card n := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, charpoly_natDegree_eq_dim]
  rw [det_eq_prod_roots_charpoly, ← card_roots]
  refine norm_prod_sub_one_le hM fun z hz => ?_
  have mem : z ∈ spectrum ℂ A := mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hz)
  have mem_sub : z - 1 ∈ spectrum ℂ (A - 1) := by
    simpa using (spectrum.sub_singleton_eq A (1 : ℂ)).le (Set.sub_mem_sub mem rfl)
  exact ⟨spectrum.norm_le_norm_of_mem mem_sub, (spectrum.norm_le_norm_of_mem mem).trans hA⟩

/-- The determinant of a matrix near a unitary matrix. -/
theorem norm_det_sub_det_le (hU : U ∈ unitaryGroup n ℂ) {M : ℝ} (hM : 1 ≤ M) (hA : ‖A‖ ≤ M) :
    ‖A.det - U.det‖ ≤ Fintype.card n * ‖A - U‖ * M ^ Fintype.card n := by
  have quotient : A = U * (star U * A) := by rw [← mul_assoc, hU.2, one_mul]
  have norm_quotient : ‖star U * A‖ = ‖A‖ := CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU)
  have norm_sub : ‖star U * A - 1‖ = ‖A - U‖ := by
    rw [← hU.1, ← mul_sub, CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU)]
  calc ‖A.det - U.det‖ = ‖U.det * ((star U * A).det - 1)‖ := by rw [mul_sub, ← det_mul, ← quotient, mul_one]
    _ = ‖(star U * A).det - 1‖ := by rw [norm_mul, norm_det_of_mem hU, one_mul]
    _ ≤ _ := norm_sub ▸ norm_det_sub_one_le hM (norm_quotient ▸ hA)

/-! ### Angles -/

/-- The polar angle of `w` that is nearest to `α`. -/
@[expose] noncomputable def angleNear (w : ℂ) (α : ℝ) : ℝ := α + arg (w / exp (α * I))

theorem exp_angleNear {w : ℂ} (hw : ‖w‖ = 1) (α : ℝ) : exp (angleNear w α * I) = w := by
  have polar := norm_mul_exp_arg_mul_I (w / exp (α * I))
  rw [norm_div, hw, norm_exp_ofReal_mul_I, div_one, ofReal_one, one_mul] at polar
  rw [angleNear, ofReal_add, add_mul, Complex.exp_add, polar, mul_div_cancel₀ _ (exp_ne_zero _)]

theorem abs_angleNear_sub_le {w : ℂ} (hw : ‖w‖ = 1) (α : ℝ) : |angleNear w α - α| ≤ π / 2 * ‖w - exp (α * I)‖ := by
  rw [angleNear, add_sub_cancel_left, ← angle_eq_abs_arg (norm_ne_zero_iff.1 (hw ▸ one_ne_zero)) (exp_ne_zero _)]
  exact angle_le_mul_norm_sub hw (norm_exp_ofReal_mul_I α)

/-- The `d`-th roots of unity are the numbers `e(j / d)`. -/
theorem exists_eq_ee_of_pow_eq_one {d : ℕ} (hd : d ≠ 0) {ρ : ℂ} (h : ρ ^ d = 1) : ∃ j < d, ρ = ee (j / d) := by
  have : NeZero d := ⟨hd⟩
  obtain ⟨j, lt, rfl⟩ := (isPrimitiveRoot_exp d hd).eq_pow_of_pow_eq_one h
  refine ⟨j, lt, ?_⟩
  rw [ee_eq_exp, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- If `c ^ d` is near one, then `c` is near a `d`-th root of unity. -/
theorem exists_root_near {d : ℕ} (hd : d ≠ 0) (hc : ‖c‖ = 1) (h : ‖c ^ d - 1‖ ≤ d * η) :
    ∃ j < d, ‖c - ee (j / d)‖ ≤ π / 2 * η := by
  have norm_power : ‖c ^ d‖ = 1 := by rw [norm_pow, hc, one_pow]
  have polar := exp_angleNear norm_power 0
  have small := abs_angleNear_sub_le norm_power 0
  set φ := angleNear (c ^ d) 0
  have root : (c * exp ((-φ / d : ℝ) * I)) ^ d = 1 := by
    rw [mul_pow, ← polar, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_zero]
    push_cast
    field_simp
    ring_nf
  obtain ⟨j, lt, root_eq⟩ := exists_eq_ee_of_pow_eq_one hd root
  refine ⟨j, lt, ?_⟩
  calc ‖c - ee (j / d)‖ = ‖c * (exp ((0 : ℝ) * I) - exp ((-φ / d : ℝ) * I))‖ := by simp [← root_eq, mul_sub]
    _ ≤ |0 - -φ / d| := by rw [norm_mul, hc, one_mul]; exact Complex.norm_exp_mul_I_sub_le ..
    _ = |φ - 0| / d := by simp [neg_div, abs_div]
    _ ≤ π / 2 * (d * η) / d := by
        gcongr
        exact small.trans (by gcongr; simpa using h)
    _ = π / 2 * η := by field_simp

/-- The global phase in an approximation within `SU(d)` is replaced by a `d`-th root of unity. -/
theorem exists_root_smul_near (hU : U ∈ specialUnitaryGroup n ℂ) (hW : W ∈ specialUnitaryGroup n ℂ) (hc : ‖c‖ = 1)
    (h : ‖U - c • W‖ ≤ η) : ∃ j < Fintype.card n, ‖U - ee (j / Fintype.card n) • W‖ ≤ 3 * η := by
  have η_nonneg : 0 ≤ η := (norm_nonneg _).trans h
  have norm_W : ‖W‖ = 1 := CStarRing.norm_of_mem_unitary hW.1
  have det_U : U.det = 1 := hU.2
  have det_W : W.det = 1 := hW.2
  have det_near : ‖c ^ Fintype.card n - 1‖ ≤ Fintype.card n * η :=
    calc ‖c ^ Fintype.card n - 1‖ = ‖(c • W).det - U.det‖ := by rw [det_smul, det_W, det_U, mul_one]
      _ ≤ Fintype.card n * ‖c • W - U‖ * 1 ^ Fintype.card n :=
          norm_det_sub_det_le hU.1 le_rfl (by rw [norm_smul, hc, norm_W, one_mul])
      _ ≤ Fintype.card n * η := by rw [one_pow, mul_one, norm_sub_rev]; gcongr
  obtain ⟨j, lt, near⟩ := exists_root_near Fintype.card_ne_zero hc det_near
  refine ⟨j, lt, ?_⟩
  calc _ ≤ ‖U - c • W‖ + ‖c • W - ee (j / Fintype.card n) • W‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ η + π / 2 * η := by rw [← sub_smul, norm_smul, norm_W, mul_one]; gcongr
    _ ≤ η + 4 / 2 * η := by gcongr; exact Real.pi_le_four
    _ = 3 * η := by ring

/-! ### The phase shifts that lie in `SU(d)` -/

/-- The `j`-th phase shift of `U` that lies in `SU(d)`, if `τ` is a polar angle of `det U`. -/
@[expose] noncomputable def shift (τ : ℝ) (j : ℕ) (U : Matrix n n ℂ) : Matrix n n ℂ :=
  exp (((-τ + 2 * π * j) / Fintype.card n : ℝ) * I) • U

theorem shift_mem {τ : ℝ} (hU : U ∈ unitaryGroup n ℂ) (hτ : exp (τ * I) = U.det) (j : ℕ) :
    shift τ j U ∈ specialUnitaryGroup n ℂ := by
  have card_ne : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine mem_specialUnitaryGroup_iff.2 ⟨smul_mem_unitaryGroup (norm_exp_ofReal_mul_I _) hU, ?_⟩
  rw [shift, det_smul, ← hτ, ← Complex.exp_nat_mul, ← Complex.exp_add, ← exp_nat_mul_two_pi_mul_I j]
  push_cast
  field_simp
  ring_nf

end

omit [DecidableEq n] in
theorem shift_eq_ee_smul (τ : ℝ) (j : ℕ) (U : Matrix n n ℂ) :
    shift τ j U = ee (j / Fintype.card n) • shift τ 0 U := by
  rw [shift, shift, smul_smul, ee_eq_exp, ← Complex.exp_add]
  push_cast
  ring_nf

/-! ### The polar angle -/

/-- The polar angle of a point near the unit circle, from the coordinate that is smaller in absolute value. -/
@[expose] noncomputable def polarAngle (z : QI) : ℝ :=
  if |z.im| ≤ |z.re| then if 0 ≤ z.re then Real.arcsin z.im else π - Real.arcsin z.im
  else if 0 ≤ z.im then Real.arccos z.re else -Real.arccos z.re

/-- The larger coordinate `a` of a point near the unit circle is recovered from the smaller one. -/
private theorem sqrt_near {a b γ : ℝ} (hγ : γ ≤ 1 / 4) (larger : |b| ≤ a) (h : |a ^ 2 + b ^ 2 - 1| ≤ γ) :
    |b| ≤ 1 ∧ |a - √(1 - b ^ 2)| ≤ 2 * γ := by
  obtain ⟨lower, upper⟩ := abs_le.1 h
  have a_nonneg : 0 ≤ a := (abs_nonneg b).trans larger
  have sq_le : b ^ 2 ≤ a ^ 2 := sq_le_sq.2 (larger.trans (le_abs_self a))
  have half_le : 1 / 2 ≤ a := by nlinarith
  have b_sq_le : b ^ 2 ≤ 1 := by linarith
  refine ⟨(sq_le_one_iff_abs_le_one b).1 b_sq_le, ?_⟩
  have factor : (a - √(1 - b ^ 2)) * (a + √(1 - b ^ 2)) = a ^ 2 + b ^ 2 - 1 := by
    linear_combination -Real.sq_sqrt (sub_nonneg.2 b_sq_le)
  have half_le_sum : 1 / 2 ≤ |a + √(1 - b ^ 2)| := by
    linarith [Real.sqrt_nonneg (1 - b ^ 2), le_abs_self (a + √(1 - b ^ 2))]
  calc |a - √(1 - b ^ 2)| = 2 * (|a - √(1 - b ^ 2)| * (1 / 2)) := by ring
    _ ≤ 2 * (|a - √(1 - b ^ 2)| * |a + √(1 - b ^ 2)|) := by gcongr
    _ ≤ 2 * γ := by rw [← abs_mul, factor]; gcongr

theorem norm_sub_exp_le (w : ℂ) (α : ℝ) :
    ‖w - exp (α * I)‖ ≤ |w.re - Real.cos α| + |w.im - Real.sin α| := by
  simpa only [sub_re, sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] using
    norm_le_abs_re_add_abs_im (w - exp (α * I))

theorem norm_sub_exp_polarAngle_le {z : QI} {γ : ℝ} (hγ : γ ≤ 1 / 4) (h : |‖z.toC‖ ^ 2 - 1| ≤ γ) :
    ‖z.toC - exp (polarAngle z * I)‖ ≤ 2 * γ := by
  rw [← QI.cast_sq, QI.sq, Rat.cast_add, Rat.cast_pow, Rat.cast_pow] at h
  refine (norm_sub_exp_le ..).trans ?_
  rw [QI.toC_re, QI.toC_im, polarAngle]
  split_ifs with im_smaller re_nonneg im_nonneg
  · obtain ⟨le_one, near⟩ := sqrt_near hγ (mod_cast im_smaller.trans_eq (abs_of_nonneg re_nonneg)) h
    simpa [Real.cos_arcsin, Real.sin_arcsin' (abs_le.1 le_one)] using near
  · obtain ⟨le_one, near⟩ := sqrt_near (a := -z.re) (b := z.im) hγ
      (mod_cast im_smaller.trans_eq (abs_of_neg (not_le.1 re_nonneg))) (by rwa [neg_sq])
    rw [← neg_add', abs_neg] at near
    simpa [Real.cos_arcsin, Real.sin_arcsin' (abs_le.1 le_one)] using near
  · obtain ⟨le_one, near⟩ := sqrt_near (a := z.im) (b := z.re) hγ
      (mod_cast (not_le.1 im_smaller).le.trans_eq (abs_of_nonneg im_nonneg)) (by rwa [add_comm])
    simpa [Real.sin_arccos, Real.cos_arccos (abs_le.1 le_one).1 (abs_le.1 le_one).2] using near
  · obtain ⟨le_one, near⟩ := sqrt_near (a := -z.im) (b := z.re) hγ
      (mod_cast (not_le.1 im_smaller).le.trans_eq (abs_of_neg (not_le.1 im_nonneg))) (by rwa [neg_sq, add_comm])
    rw [← neg_add', abs_neg] at near
    simpa [Real.sin_arccos, Real.cos_arccos (abs_le.1 le_one).1 (abs_le.1 le_one).2] using near

/-- A point `w` of the unit circle near `z` has a polar angle near that of `z`. -/
theorem abs_angleNear_sub_polarAngle_le {z : QI} {w : ℂ} {δ : ℝ} (hw : ‖w‖ = 1) (hδ : δ ≤ 1 / 12)
    (h : ‖z.toC - w‖ ≤ δ) : |angleNear w (polarAngle z) - polarAngle z| ≤ 14 * δ := by
  have norm_near : |‖z.toC‖ - 1| ≤ δ := (hw ▸ abs_norm_sub_norm_le z.toC w).trans h
  have sq_near : |‖z.toC‖ ^ 2 - 1| ≤ 3 * δ :=
    calc |‖z.toC‖ ^ 2 - 1| = |‖z.toC‖ + 1| * |‖z.toC‖ - 1| := by rw [← abs_mul]; ring_nf
      _ ≤ 3 * δ := by
          gcongr
          rw [abs_of_nonneg (by positivity)]
          linarith [(abs_le.1 norm_near).2]
  refine (abs_angleNear_sub_le hw _).trans ?_
  calc π / 2 * ‖w - exp (polarAngle z * I)‖ ≤ 4 / 2 * (‖w - z.toC‖ + ‖z.toC - exp (polarAngle z * I)‖) := by
        gcongr
        · exact Real.pi_le_four
        · exact norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ 4 / 2 * (δ + 2 * (3 * δ)) := by
        gcongr
        · rwa [norm_sub_rev]
        · exact norm_sub_exp_polarAngle_le (by linarith) sq_near
    _ = 14 * δ := by ring

/-! ### The Taylor series of the arcsine -/

/-- The coefficients of the series of `1 / √(1 - y)`. -/
@[expose] def rootCoeff (j : ℕ) : ℚ := j.centralBinom / 4 ^ j

/-- The first `N` terms of the Taylor series of the arcsine. -/
@[expose] noncomputable def arcsinSum (N : ℕ) (x : ℚ) : ℝ :=
  ∑ j ∈ Finset.range N, (rootCoeff j * x ^ (2 * j + 1) / (2 * j + 1) : ℚ)

private theorem rootCoeff_eq_choose (j : ℕ) : (rootCoeff j : ℝ) = Ring.choose (1 / 2 + j - 1 : ℝ) j := by
  have rising : (j.factorial : ℝ) * rootCoeff j = (ascPochhammer ℕ j).smeval (1 / 2 : ℝ) := by
    induction j with
    | zero => simp [rootCoeff]
    | succ j ih =>
      have central : (j + 1 : ℝ) * (j + 1).centralBinom = 2 * (2 * j + 1) * j.centralBinom :=
        mod_cast j.succ_mul_centralBinom_succ
      rw [ascPochhammer_succ_right, Polynomial.smeval_mul, ← ih]
      simp only [rootCoeff, Polynomial.smeval_add, Polynomial.smeval_X, Polynomial.smeval_natCast, Nat.factorial_succ]
      push_cast
      field_simp
      linear_combination 2 * 4 ^ j * central
  rw [← Ring.multichoose_eq, ← mul_right_inj' (Nat.cast_ne_zero.2 j.factorial_ne_zero), rising,
    ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer, nsmul_eq_mul]

private theorem abs_rootCoeff_le (j : ℕ) : |(rootCoeff j : ℝ)| ≤ 1 := by
  have central : (j.centralBinom : ℝ) ≤ 4 ^ j := mod_cast (Nat.choose_le_two_pow ..).trans_eq (pow_mul 2 2 j)
  rw [rootCoeff]
  push_cast
  exact (abs_of_nonneg (by positivity)).trans_le (div_le_one_of_le₀ central (by positivity))

private theorem hasSum_rootCoeff {y : ℝ} (h : |y| < 1) : HasSum (fun j => rootCoeff j * y ^ j) (1 / √(1 - y)) := by
  have series := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum (y := y)
    (by simpa [enorm_eq_nnnorm, ← NNReal.coe_lt_coe] using h)
  simpa [rootCoeff_eq_choose, Real.sqrt_eq_rpow, mul_comm] using series

theorem abs_arcsinSum_sub_le {x : ℚ} (h : |(x : ℝ)| ≤ 3 / 4) (k : ℕ) :
    |arcsinSum (2 * k + 2) x - Real.arcsin x| ≤ 2⁻¹ ^ k := by
  let error (y : ℝ) := ∑ j ∈ Finset.range (2 * k + 2), rootCoeff j * y ^ (2 * j + 1) / (2 * j + 1) - Real.arcsin y
  let slope (y : ℝ) := ∑ j ∈ Finset.range (2 * k + 2), rootCoeff j * (y ^ 2) ^ j - 1 / √(1 - y ^ 2)
  have deriv (y) (hy : y ∈ Set.Icc (-(3 / 4) : ℝ) (3 / 4)) : HasDerivAt error (slope y) y := by
    refine .sub (.fun_sum fun j _ => ?_) (Real.hasDerivAt_arcsin (by linarith [hy.1]) (by linarith [hy.2]))
    convert ((hasDerivAt_pow (2 * j + 1) y).const_mul (rootCoeff j : ℝ)).div_const (2 * j + 1) using 1
    rw [← pow_mul]
    push_cast
    field_simp
  have slope_le (y) (hy : y ∈ Set.Icc (-(3 / 4) : ℝ) (3 / 4)) : ‖slope y‖ ≤ 2⁻¹ ^ k := by
    have sq_le : |y ^ 2| ≤ 9 / 16 := by rw [abs_sq]; nlinarith [hy.1, hy.2]
    have terms (j) : ‖rootCoeff j * (y ^ 2) ^ j‖ ≤ 1 * (9 / 16) ^ j := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      gcongr
      exact abs_rootCoeff_le j
    calc ‖slope y‖ ≤ 1 * (9 / 16) ^ (2 * k + 2) / (1 - 9 / 16) :=
          norm_sub_le_of_geometric_bound_of_hasSum (by norm_num) terms (hasSum_rootCoeff (by linarith)) _
      _ = ((9 / 16) ^ 2) ^ k * (81 / 112) := by rw [← pow_mul]; ring
      _ ≤ 2⁻¹ ^ k * 1 := by gcongr <;> norm_num
      _ = 2⁻¹ ^ k := mul_one _
  calc |arcsinSum (2 * k + 2) x - Real.arcsin x| = ‖error x - error 0‖ := by simp [error, arcsinSum]
    _ ≤ 2⁻¹ ^ k * ‖(x : ℝ) - 0‖ := (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y hy => (deriv y hy).hasDerivWithinAt) slope_le (by norm_num) (abs_le.1 h)
    _ ≤ 2⁻¹ ^ k * 1 := by
        rw [sub_zero, Real.norm_eq_abs]
        gcongr
        linarith
    _ = 2⁻¹ ^ k := mul_one _

noncomputable instance (N : ℕ) (x : ℚ) : HasApp (arcsinSum N x) := by
  delta arcsinSum
  infer_instance

/-- The polar angle with the first `N` terms of the Taylor series in place of the arcsine or arccosine. -/
@[expose] noncomputable def polarSum (N : ℕ) (z : QI) : ℝ :=
  if |z.im| ≤ |z.re| then if 0 ≤ z.re then arcsinSum N z.im else π - arcsinSum N z.im
  else if 0 ≤ z.im then π / 2 - arcsinSum N z.re else -(π / 2 - arcsinSum N z.re)

noncomputable instance (N : ℕ) (z : QI) : HasApp (polarSum N z) := by
  delta polarSum
  infer_instance

/-- The smaller coordinate of a point near the unit circle. -/
theorem abs_smaller_le {z : QI} (h : ‖z.toC‖ ≤ 21 / 20) :
    (|z.im| ≤ |z.re| → |(z.im : ℝ)| ≤ 3 / 4) ∧ (¬|z.im| ≤ |z.re| → |(z.re : ℝ)| ≤ 3 / 4) := by
  have smaller_le {a b : ℚ} (smaller : |b| ≤ |a|) (sum : (a : ℝ) ^ 2 + b ^ 2 = ‖z.toC‖ ^ 2) : |(b : ℝ)| ≤ 3 / 4 := by
    have sq_le : (b : ℝ) ^ 2 ≤ a ^ 2 := sq_le_sq.2 (mod_cast smaller)
    have norm_sq_le : ‖z.toC‖ ^ 2 ≤ (21 / 20) ^ 2 := by gcongr
    exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have sum : (z.re : ℝ) ^ 2 + z.im ^ 2 = ‖z.toC‖ ^ 2 := by
    rw [← QI.cast_sq, QI.sq]
    push_cast
    rfl
  exact ⟨(smaller_le · sum), fun re_smaller => smaller_le (not_le.1 re_smaller).le (by rwa [add_comm])⟩

/-- The series converges fast because it is evaluated at the smaller coordinate. -/
theorem abs_polarSum_sub_le {z : QI} (h : ‖z.toC‖ ≤ 21 / 20) (k : ℕ) :
    |polarSum (2 * k + 2) z - polarAngle z| ≤ 2⁻¹ ^ k := by
  unfold polarSum polarAngle Real.arccos
  split
  next im_smaller =>
    have near := abs_arcsinSum_sub_le ((abs_smaller_le h).1 im_smaller) k
    split
    exacts [near, by rwa [sub_sub_sub_cancel_left, abs_sub_comm]]
  next re_smaller =>
    have near := abs_arcsinSum_sub_le ((abs_smaller_le h).2 re_smaller) k
    split
    exacts [by rwa [sub_sub_sub_cancel_left, abs_sub_comm], by rwa [neg_sub_neg, sub_sub_sub_cancel_left]]

/-! ### Nets up to phase -/

variable {G : Type} {mat : G → unitaryGroup n ℂ}

/-- The nonempty words of length at most `m`. -/
@[expose] def allWords (gates : List G) : ℕ → List (List G)
  | 0 => []
  | m + 1 => ([] :: allWords gates m).flatMap fun w => gates.map (· :: w)

theorem mem_allWords {gates w : List G} {m : ℕ} :
    w ∈ allWords gates m ↔ w ≠ [] ∧ w.length ≤ m ∧ ∀ g ∈ w, g ∈ gates := by
  induction m generalizing w with
  | zero => simp +contextual [allWords]
  | succ m ih =>
    obtain _ | ⟨g, _ | ⟨g', w⟩⟩ := w <;> simp [allWords, -List.flatMap_cons, ih, and_comm, and_left_comm]

theorem length_allWords_lt (gates : List G) (m : ℕ) : (allWords gates m).length < (gates.length + 1) ^ m := by
  induction m with
  | zero => simp [allWords]
  | succ m ih =>
    calc (allWords gates (m + 1)).length = ((allWords gates m).length + 1) * gates.length := by
          simp [allWords, add_mul, add_comm]
      _ ≤ (gates.length + 1) ^ m * gates.length := by gcongr; exact ih
      _ < (gates.length + 1) ^ (m + 1) := by
        rw [pow_succ]
        gcongr
        exact Nat.lt_succ_self _

/-- A universal set has a gate: the reflection in a basis vector is not near a multiple of the identity. -/
theorem UniversalUpToPhase.nonempty [Nontrivial n] (h : UniversalUpToPhase mat) : Nonempty G := by
  obtain ⟨j, k, ne⟩ := exists_pair_ne n
  let sign : n → ℂ := fun i => if i = j then -1 else 1
  have mem : diagonal sign ∈ unitaryGroup n ℂ := mem_unitaryGroup_iff'.2 (Ket.isUnitary_ite (· = j))
  obtain ⟨w, c, -, near⟩ := h ⟨_, mem⟩ (1 / 2) one_half_pos
  obtain _ | ⟨g, _⟩ := w
  · have as_diagonal : diagonal sign - c • (wordProd mat []).1 = diagonal fun i => sign i - c := by
      simp [wordProd, ← diagonal_one, ← diagonal_smul, diagonal_sub]
    rw [as_diagonal, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg one_half_pos.le] at near
    have near_neg : ‖-1 - c‖ ≤ 1 / 2 := by simpa [sign] using near j
    have near_one : ‖1 - c‖ ≤ 1 / 2 := by simpa [sign, ne.symm] using near k
    have two_le : ‖(1 - c) - (-1 - c)‖ ≤ 1 / 2 + 1 / 2 := (norm_sub_le ..).trans (add_le_add near_one near_neg)
    norm_num at two_le
  · exact ⟨g⟩

/-- The empty word is replaced by a gate and its adjoint. -/
private theorem exists_ne_nil [Nonempty G] {adj : G → G} (hadj : ∀ g, mat (adj g) = (mat g)⁻¹) (w : List G) :
    ∃ w' ≠ [], wordProd mat w' = wordProd mat w := by
  obtain ⟨g⟩ := ‹Nonempty G›
  obtain rfl | ne := eq_or_ne w []
  · exact ⟨[g, adj g], by simp, by simp [wordProd, hadj]⟩
  · exact ⟨w, ne, rfl⟩

/-- One bound `m` for the length serves all of `SU(d)`, which is covered by finitely many small balls. -/
theorem UniversalUpToPhase.exists_net [Nontrivial n] (h : UniversalUpToPhase mat) {adj : G → G}
    (hadj : ∀ g, mat (adj g) = (mat g)⁻¹) {gates : List G} (all : ∀ g, g ∈ gates) (hη : 0 < η) :
    ∃ m, NetUpToPhase mat η (allWords gates m) := by
  have := h.nonempty
  have := FiniteDimensional.proper ℂ (Matrix n n ℂ)
  have bounded : TotallyBounded (unitaryGroup n ℂ : Set (Matrix n n ℂ)) :=
    (isCompact_closedBall 0 1).totallyBounded.subset fun U hU =>
      mem_closedBall_zero_iff.2 (CStarRing.norm_of_mem_unitary hU).le
  obtain ⟨T, unitary, finite, cover⟩ := Metric.finite_approx_of_totallyBounded bounded _ (half_pos hη)
  have words (V : T) : ∃ w ≠ [], NearUpToPhase (η / 2) V (wordProd mat w).1 := by
    obtain ⟨w, near⟩ := h ⟨V, unitary V.2⟩ _ (half_pos hη)
    obtain ⟨w', ne, same⟩ := exists_ne_nil hadj w
    exact ⟨w', ne, same ▸ near⟩
  choose w ne near using words
  have := finite.to_subtype
  obtain ⟨m, longest⟩ := Finite.bddAbove_range fun V => (w V).length
  refine ⟨m, fun U => ?_⟩
  obtain ⟨V, mem, close⟩ := Set.mem_iUnion₂.1 (cover U.2.1)
  obtain ⟨c, hc, V_near⟩ := near ⟨V, mem⟩
  refine ⟨w ⟨V, mem⟩, mem_allWords.2 ⟨ne _, longest ⟨_, rfl⟩, fun g _ => all g⟩, c, hc, ?_⟩
  calc _ ≤ ‖U.1 - V‖ + ‖V - c • (wordProd mat (w ⟨V, mem⟩)).1‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ η / 2 + η / 2 := add_le_add (mem_ball_iff_norm.1 close).le V_near
    _ = η := add_halves η

end QL.VMW12

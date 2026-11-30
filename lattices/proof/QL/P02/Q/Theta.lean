/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Q.StepBase
import QL.Lattice.Gauss.Law.Basic
import QL.P02.Background.Basic
public import QL.Quantum.Built.Prepare.Regev.Basic
import QL.Ket.Measure.Povm
import QL.Lattice.Euclid.Flag.Basic

/-! # Paper 2, Section 19.2 and proof of Theorem 19.6 (b)

The groups `𝔾/X^*` and `X/RX`; the identity (19.2), the Fourier transform and the convolution. -/

public section

namespace QL.P02

open Euclid InnerProductSpace Real Submodule Matrix Crypto Crypto.Quantum Ket Regev
open scoped Pointwise

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l : ℕ} {b : Fin k → F} {X : Submodule ℤ F}
  {a r s τ : ℝ}

/-! ## The groups `𝔾/X^*` and `X/RX`

The printed claims on them are `P03.Prelim.gpt_spec` and `P03.Prelim.pairing`. -/

/-- The pairing of `𝔾` with `X` in coefficients. -/
theorem _root_.QL.IsBasis.inner_gpt_latPoint (hb : IsBasis b X) (e y : Coefficients k) :
    ⟪gridPoint b l e, latticePoint b y⟫_ℝ = (∑ j, (e j : ℝ) * y j) / 2 ^ l := by
  simp [gridPoint, latticePoint_eq_sum_cast ℝ, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_dualFamily hb.indep, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem _root_.QL.IsBasis.coe_inner_gpt_latPoint (hb : IsBasis b X) (e y : Coefficients k) :
    ((⟪gridPoint b l e, latticePoint b y⟫_ℝ : ℝ) : UnitAddCircle) =
      ZMod.toAddCircle (residueOf (2 ^ l) e ⬝ᵥ residueOf (2 ^ l) y) := by
  rw [show residueOf (2 ^ l) e ⬝ᵥ residueOf (2 ^ l) y = (e ⬝ᵥ y : ℤ) by simp [residueOf, dotProduct],
    ZMod.toAddCircle_intCast, hb.inner_gpt_latPoint]
  simp [dotProduct]

section

local notation "𝔾" => ((2 ^ l : ℝ)⁻¹ • dual X : Submodule ℤ F)

/-- PAPER. P02 Section 19.2: as `R` is even, `w/2 ∈ 𝔾` for `w ∈ X^*`, and `y/2 ∈ X` for `y ∈ RX`. -/
theorem half_mem (hl : 1 ≤ l) :
    (∀ w ∈ dual X, (1 / 2 : ℝ) • w ∈ 𝔾) ∧ ∀ y ∈ (2 ^ l : ℝ) • X, (1 / 2 : ℝ) • y ∈ X := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have half {Λ : Submodule ℤ F} {x : F} (hx : x ∈ Λ) : (1 / 2 : ℝ) • (2 ^ (l + 1) : ℝ) • x ∈ Λ := by
    simpa [← Int.cast_smul_eq_zsmul ℝ, smul_smul, pow_succ'] using Λ.smul_mem (2 ^ l) hx
  refine ⟨fun w hw => (mem_smul_iff (by positivity)).2 ?_, ?_⟩
  · rw [inv_inv, smul_comm]
    exact half hw
  · rintro _ ⟨x, hx, rfl⟩
    exact half hx

end

/-! ## Gaussian sums in coefficients -/

theorem gaussianWeight_sqrt_two_sq {F : Type} [NormedAddCommGroup F] (a : ℝ) (x : F) :
    gaussianWeight (√2 * a) x ^ 2 = gaussianWeight a x := by
  rw [gaussianWeight, gaussianWeight, ← exp_nat_mul, mul_pow, sq_sqrt zero_le_two]
  congr 1
  ring

variable [FiniteDimensional ℝ F]

theorem _root_.QL.IsBasis.hasSum_gaussianWeight (hb : IsBasis b X) (hs : 0 < s) (c : F) :
    HasSum (fun y => gaussianWeight s (latticePoint b y + c)) (rhoCoset s X c) := by
  simpa only [Function.comp_def, LinearEquiv.coe_toEquiv, hb.coe_point, rhoCoset] using
    (hb.point.toEquiv.hasSum_iff.2 (summable_rho hb.isLat hs c).hasSum :)

theorem _root_.QL.IsBasis.hasSum_rho₀ (hb : IsBasis b X) (hs : 0 < s) :
    HasSum (fun y => gaussianWeight s (latticePoint b y)) (gaussianMass s (X : Set F)) := by
  simpa only [add_zero, rhoCoset_zero] using hb.hasSum_gaussianWeight hs 0

theorem _root_.QL.IsBasis.xLaw_real (hb : IsBasis b X) (hs : 0 < s) (y) :
    (pointGaussian b s).real y = gaussianWeight s (latticePoint b y) / gaussianMass s (X : Set F) := by
  rw [pointGaussian, gaussianLaw_real (hb.hasSum_rho₀ hs).summable, hb.gaussianSum_eq]; rfl

/-- The computation for (19.2): the squared norm of the periodic function `c ↦ ρ_(√2 a)(c + RX)`, for even `R`. -/
theorem _root_.QL.IsBasis.sum_per_sq (hb : IsBasis b X) (ha : 0 < a) (hl : 1 ≤ l) :
    ∑ c, per (2 ^ l) (fun y => gaussianWeight (√2 * a) (latticePoint b y)) c ^ 2 =
      gaussianMass a (X : Set F) * gaussianMass (2 * a / 2 ^ l) (X : Set F) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have amplitudes := hb.hasSum_rho₀ (s := √2 * a) (by positivity)
  have points := hb.hasSum_rho₀ ha
  have periods := hb.hasSum_rho₀ (s := 2 * a / 2 ^ (l + 1)) (by positivity)
  let middle : Coefficients k × Coefficients k ≃ Coefficients k × Coefficients k :=
    ⟨fun p => (p.1 + 2 ^ l • p.2, p.2), fun p => (p.1 - 2 ^ l • p.2, p.2), fun _ => by simp, fun _ => by simp⟩
  have parallelogram (e w : Coefficients k) :
      gaussianWeight (√2 * a) (latticePoint b (e + 2 ^ (l + 1) • w)) * gaussianWeight (√2 * a) (latticePoint b e) =
        gaussianWeight a (latticePoint b (e + 2 ^ l • w)) * gaussianWeight (2 * a / 2 ^ (l + 1))
          (latticePoint b w) := by
    have identity := gaussianWeight_mul_gaussianWeight ha (latticePoint b (e + 2 ^ l • w)) (latticePoint b (2 ^ l • w))
    have scaled := gaussianWeight_smul (a := (2 ^ l : ℕ)) (by positivity) (2 * a / 2 ^ (l + 1)) (latticePoint b w)
    rw [← latPoint_nsmul, show (2 ^ l : ℕ) * (2 * a / 2 ^ (l + 1)) = a by push_cast; field] at scaled
    have difference : latticePoint b (e + 2 ^ l • w) - latticePoint b (2 ^ l • w) = latticePoint b e := by
      rw [map_add, add_sub_cancel_right]
    rw [scaled, difference, ← map_add, add_assoc, ← add_smul, ← Nat.mul_two] at identity
    exact identity.symm
  have pairs := middle.summable_iff.2 (points.summable.norm.mul_norm periods.summable.norm).of_norm
  simp only [sq]
  rw [sum_mul_per _ amplitudes.summable, ← points.tsum_eq, ← periods.tsum_eq,
    tsum_mul_tsum_of_summable_norm points.summable.norm periods.summable.norm, ← middle.tsum_eq]
  simp only [Function.comp_def, middle, Equiv.coe_fn_mk, ← parallelogram] at pairs ⊢
  simp only [pairs.tsum_prod, per_eq_tsum, tsum_mul_right]

omit [FiniteDimensional ℝ F] in
/-- P02 Section 19, after Algorithm 19.5 and «The Fourier transform»: the Fourier coefficient of the periodization of
`ψ`
at the coset `y + RX` is `R^(-n'/2)` times the value at `y` of the Fourier transform of `ψ`. -/
theorem _root_.QL.IsBasis.fourierMatrix_per_apply (hb : IsBasis b X) {ψ : Coefficients k → ℝ} (hψ : Summable ψ)
    (y : Coefficients k) :
    (fourierMatrix (2 ^ l) (Fin k) *ᵥ fun c => ((per (2 ^ l) ψ c : ℝ) : ℂ)) (residueOf (2 ^ l) y) =
      ((√(2 ^ l) : ℝ) : ℂ)⁻¹ ^ k * ∑' e,
        ψ e * Complex.exp (-2 * π * Complex.I * ⟪latticePoint b y, gridPoint b l e⟫_ℝ) := by
  rw [← per_ofReal, Regev.fourierMatrix_per_apply _ (Complex.summable_ofReal.2 hψ)]
  simp only [real_inner_comm (gridPoint ..), hb.inner_gpt_latPoint]
  push_cast
  simp only [Fintype.card_fin, neg_mul, mul_div_assoc]

/-- Poisson summation on `𝔾`: the Fourier coefficients of `c ↦ ρ_(√2 τ)(c)`, `τ = 1/(2r)`, are a positive constant times
`T'(y) = ρ_(√2 r)(y + RX)`. -/
theorem _root_.QL.IsBasis.fourierMatrix_per (hb : IsBasis b X) (hr : 0 < r) : ∃ κ : ℝ, 0 < κ ∧
    fourierMatrix (2 ^ l) (Fin k) *ᵥ
      (fun c => ((per (2 ^ l) (fun e => gaussianWeight (√2 * (1 / (2 * r))) (gridPoint b l e)) c : ℝ) : ℂ)) =
      κ • fun y => ((per (2 ^ l) (fun x => gaussianWeight (√2 * r) (latticePoint b x)) y : ℝ) : ℂ) := by
  have hR : (0 : ℝ) < 2 ^ l := by positivity
  have hN := hb.smul hR.ne'
  have grid := dual_smul hR.ne' X ▸ hb.grid l
  have width_pos : 0 < √2 * r := by positivity
  have dual_width : √2 * (1 / (2 * r)) = (√2 * r)⁻¹ := by field_simp; exact sq_sqrt zero_le_two
  have factor_pos : 0 < (√2 * r) ^ latticeRank ((2 ^ l : ℝ) • X) / covolume ((2 ^ l : ℝ) • X) :=
    div_pos (by positivity) hN.isLat.covol_pos
  have summable : Summable fun e => gaussianWeight (√2 * r)⁻¹ (gridPoint b l e) := by
    simpa only [latPoint_grid] using ((hb.grid l).hasSum_rho₀ (inv_pos.2 width_pos)).summable
  refine ⟨(√((2 ^ l : ℕ) : ℝ))⁻¹ ^ k / _, div_pos (by positivity) factor_pos, funext fun c => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, residueOf (2 ^ l) y = c := ⟨_, red_rep _ 0 c⟩
  have coset : per (2 ^ l) (fun x => gaussianWeight (√2 * r) (latticePoint b x)) (residueOf (2 ^ l) y) =
      rhoCoset (√2 * r) ((2 ^ l : ℝ) • X) (latticePoint b y) := by
    rw [per_eq_tsum, ← (hN.hasSum_gaussianWeight width_pos _).tsum_eq]
    simp only [map_add, latPoint_nsmul, latPoint_smul, add_comm, Nat.cast_pow, Nat.cast_ofNat]
  have poisson := rhoCoset_poisson hN.isLat width_pos
    ((linearSpan_smul hR.ne' X).ge (subset_span (hb.latticePoint_mem y)))
  rw [← grid.point.toEquiv.tsum_eq, ← (Equiv.neg _).tsum_eq] at poisson
  rw [Pi.smul_apply, Complex.real_smul, coset, poisson, Complex.ofReal_div, ← mul_assoc,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 factor_pos.ne'), dual_width, hb.fourierMatrix_per_apply summable]
  push_cast
  refine congrArg _ (tsum_congr fun w => ?_)
  rw [Equiv.neg_apply, LinearEquiv.coe_toEquiv, grid.coe_point, map_neg, latPoint_grid, inner_neg_left, real_inner_comm,
    gaussianWeight_neg]
  push_cast
  ring_nf

section
variable {s₂ : ℝ} (hb : IsBasis b X) (hτ : 0 < τ) (h₂ : 0 < s₂) (hs : 0 < s) (widths : s ^ 2 = τ ^ 2 + s₂ ^ 2)
include hb hτ h₂ hs widths

/-- «Completing the square»: the sum of independent samples from `D_(X, τ)` and `D_(X, s₂)` takes the value `y` with a
probability proportional to `ρ_s(y) ρ_(s₃)(X - c_y)`, where `s₃ = τ s₂ / s`. -/
private theorem real_conv (y : Coefficients k) :
    ((pointGaussian b s₂).bind fun x => (pointGaussian b τ).map (· + x)).real y =
    gaussianWeight s (latticePoint b y) * rhoCoset (τ * s₂ / s) X (-((s₂ ^ 2 / s ^ 2) • latticePoint b y)) /
      (gaussianMass s₂ (X : Set F) * gaussianMass τ (X : Set F)) := by
  rw [PMF.real_bind, PMF.expectation, ← (hb.hasSum_gaussianWeight (by positivity) _).tsum_eq, ← tsum_mul_left,
    ← tsum_div_const]
  refine tsum_congr fun x => ?_
  have summand : (· + x) ⁻¹' {y} = {y - x} := Set.ext fun _ => eq_sub_iff_add_eq.symm
  have square : gaussianWeight s₂ (latticePoint b x) * gaussianWeight τ (latticePoint b y - latticePoint b x) =
      gaussianWeight s (latticePoint b y) *
      gaussianWeight (s₂ * τ / s) (latticePoint b x - (s₂ ^ 2 / s ^ 2) • latticePoint b y) :=
    gaussianWeight_mul_gaussianWeight_sub h₂.ne' hτ.ne' (widths.trans (add_comm ..)) ..
  rw [← PMF.pr_singleton _ y, PMF.pr_map, summand, PMF.pr_singleton, hb.xLaw_real h₂, hb.xLaw_real hτ,
    div_mul_div_comm, sub_eq_add_neg, map_add, map_neg, ← sub_eq_add_neg, square, mul_comm s₂,
    sub_eq_add_neg]

/-- Proof of P02 Theorem 19.6, «The convolution»: the last factor lies in `[1 - ε, 1 + ε]` times a number that does not
depend on `y`, so a mean of numbers in `[0, 1]` keeps at least the fraction `(1 - ε) / (1 + ε)`. -/
theorem _root_.QL.IsBasis.mul_ex_le_conv {ε : ℝ}
    (hε : gaussianMass (τ * s₂ / s)⁻¹ ((Euclid.dual X : Set F) \ {0}) ≤ ε) (hε' : ε < 1)
    {p : Coefficients k → ℝ} (hp : ∀ y, p y ∈ Set.Icc (0 : ℝ) 1) :
    (1 - ε) / (1 + ε) * (pointGaussian b s).expectation p ≤
      (pointGaussian b s₂).expectation fun x => (pointGaussian b τ).expectation fun z => p (z + x) := by
  have bounded : PMF.Bdd p := .of_mem_Icc hp
  have law := real_conv hb hτ h₂ hs widths
  set ν := (pointGaussian b s₂).bind fun x => (pointGaussian b τ).map (· + x)
  have mean : ((pointGaussian b s₂).expectation fun x => (pointGaussian b τ).expectation fun z => p (z + x)) =
      ν.expectation p := by
    simp only [ν, bounded.hasEx.ex_bind, PMF.ex_map_eq]
  have mass_pos := gaussianMass_pos hb.isLat hs
  set κ := (τ * s₂ / s) ^ latticeRank X / covolume X / (gaussianMass s₂ (X : Set F) * gaussianMass τ (X : Set F))
  have flat (y) := rhoCoset_mem hb.isLat (s := τ * s₂ / s) (by positivity)
    (neg_mem (smul_mem _ (s₂ ^ 2 / s ^ 2) (subset_span (hb.latticePoint_mem y)))) hε
  have lower (y) : gaussianWeight s (latticePoint b y) * ((1 - ε) * κ) ≤ ν.real y := by
    rw [law, ← mul_div_assoc, mul_div_assoc (gaussianWeight ..), mul_comm (1 - ε)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (flat y).1 (by positivity)) (gaussianWeight_pos ..).le
  have upper (y) : ν.real y ≤ gaussianWeight s (latticePoint b y) * ((1 + ε) * κ) := by
    rw [law, ← mul_div_assoc, mul_div_assoc (gaussianWeight ..), mul_comm (1 + ε)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (flat y).2 (by positivity)) (gaussianWeight_pos ..).le
  have total : 1 ≤ gaussianMass s (X : Set F) * ((1 + ε) * κ) :=
    hasSum_le upper ν.hasSum_real ((hb.hasSum_rho₀ hs).mul_right _)
  have one_add_pos : 0 < 1 + ε := by linarith [(gaussianMass_nonneg ..).trans hε]
  have ratio (y) : (1 - ε) / (1 + ε) * (pointGaussian b s).real y ≤ ν.real y := by
    refine le_trans ?_ (lower y)
    rw [hb.xLaw_real hs, div_mul_div_comm, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left total (mul_pos (sub_pos.2 hε') (gaussianWeight_pos s (latticePoint b y))).le]
  rw [mean, PMF.expectation, PMF.expectation, ← tsum_mul_left]
  refine (Summable.mul_left _ bounded.hasEx).tsum_le_tsum (fun y => ?_) bounded.hasEx
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ratio y) (hp y).1

end

private theorem per_sq_le {M : ℕ} {g : Coefficients k → ℝ} (hg : Summable g) (h0 : ∀ y, 0 ≤ g y) (c) :
    per M (fun y => g y ^ 2) c ≤ per M g c ^ 2 := by
  have hs := hg.subtype (residueOf M ⁻¹' {c})
  have le (y : residueOf M ⁻¹' {c}) : g y ^ 2 ≤ g y * per M g c := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (hs.le_tsum y fun _ _ => h0 _) (h0 _)
  rw [sq (per M g c)]
  refine (((hs.mul_right _).of_nonneg_of_le (fun _ => sq_nonneg _) le).tsum_le_tsum le (hs.mul_right _)).trans_eq ?_
  exact tsum_mul_right

/-- A measurement of `T'/‖T'‖` is close to the coset of a sample from `D_(X, r)`, which a measurement of `T''/‖T''‖`
gives: the two unit vectors have squared inner product at least `1/ρ_(2r)(RX)`. -/
theorem _root_.QL.IsBasis.tv_born_per_le (hb : IsBasis b X) (hr : 0 < r) (hl : 1 ≤ l) :
    (born (normed fun y =>
      ((per (2 ^ l) (fun x => gaussianWeight (√2 * r) (latticePoint b x)) y : ℝ) : ℂ))).totalVariation
      ((pointGaussian b r).map (residueOf (2 ^ l))) ≤ √(1 - 1 / gaussianMass (2 * r / 2 ^ l) (X : Set F)) := by
  set T' := per (2 ^ l) fun x => gaussianWeight (√2 * r) (latticePoint b x)
  set mass := per (2 ^ l) fun x => gaussianWeight r (latticePoint b x)
  let T'' (y) := √(mass y)
  have amplitudes := hb.hasSum_rho₀ (s := √2 * r) (by positivity)
  have points := hb.hasSum_rho₀ hr
  have total_pos := gaussianMass_pos hb.isLat hr
  have periods_pos := gaussianMass_pos (s := 2 * r / 2 ^ l) hb.isLat (by positivity)
  have mass_nonneg (y) : 0 ≤ mass y := per_nonneg _ (fun _ => (gaussianWeight_pos ..).le) y
  have entrywise (y) : T'' y ≤ T' y := sqrt_le_iff.2 ⟨per_nonneg _ (fun _ => (gaussianWeight_pos ..).le) y, by
    simpa only [gaussianWeight_sqrt_two_sq] using per_sq_le amplitudes.summable (fun _ => (gaussianWeight_pos ..).le) y⟩
  have norm_sq'' : ∑ y, T'' y ^ 2 = gaussianMass r (X : Set F) := by
    simp only [T'', sq_sqrt (mass_nonneg _)]
    exact (sum_per _ points.summable).trans points.tsum_eq
  have norm_sq' : ∑ y, T' y ^ 2 = gaussianMass r (X : Set F) * gaussianMass (2 * r / 2 ^ l) (X : Set F) :=
    hb.sum_per_sq hr hl
  have unit' : nsq (normed fun y => (T' y : ℂ)) = 1 :=
    nsq_normed (knorm_per_pos _ amplitudes.summable fun _ => gaussianWeight_pos ..)
  have unit'' : nsq (normed fun y => (T'' y : ℂ)) = 1 := by
    simp only [normed_ofReal, nsq, Complex.norm_real, norm_eq_abs, sq_abs, div_pow, norm_sq'', sq_sqrt total_pos.le,
      ← Finset.sum_div]
    exact div_self total_pos.ne'
  have cosets : (pointGaussian b r).map (residueOf (2 ^ l)) = born (normed fun y => (T'' y : ℂ)) :=
    PMF.ext_real fun y => by
    rw [born_real unit'', ← PMF.pr_singleton, PMF.pr_map, PMF.pr_eq_tsum_subtype, normed_ofReal, norm_sq'']
    simp only [hb.xLaw_real hr, tsum_div_const, Complex.norm_real, norm_eq_abs, sq_abs, div_pow, sq_sqrt total_pos.le,
      T'', sq_sqrt (mass_nonneg _)]
    rfl
  have overlap : 1 / gaussianMass (2 * r / 2 ^ l) (X : Set F) ≤
      ‖braket (normed fun y => (T' y : ℂ)) (normed fun y => (T'' y : ℂ))‖ ^ 2 := by
    simp only [normed_ofReal, braket, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real, norm_eq_abs, sq_abs, div_mul_div_comm,
      ← Finset.sum_div]
    have inner_ge : ∑ y, T'' y ^ 2 ≤ ∑ y, T' y * T'' y :=
      Finset.sum_le_sum fun y _ => (sq _).trans_le (mul_le_mul_of_nonneg_right (entrywise y) (sqrt_nonneg _))
    grw [← inner_ge]
    rw [norm_sq'', norm_sq', div_pow, mul_pow, sq_sqrt total_pos.le, sq_sqrt (by positivity)]
    exact le_of_eq (by field)
  obtain ⟨_, first⟩ := born_eq_kraus unit'
  obtain ⟨_, second⟩ := born_eq_kraus unit''
  rw [cosets, first, second]
  exact (tv_povm_le _ _ unit' unit'').1.trans (sqrt_le_sqrt (sub_le_sub_left overlap _))

end QL.P02

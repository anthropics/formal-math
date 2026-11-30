/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Side.Limits
public import QL.P03.Quotient.Accept
import QL.Lattice.Haar.Short
import QL.Num.Logs.Basic
import QL.Prob.Tail.Chebyshev
import QL.Lattice.Euclid.Flag.Basic
import QL.Lattice.Torus.Haar

/-! # Paper 3, Section 13.1: the norm of the dual vector -/

public section

namespace QL.P03

open P02 Euclid Real MeasureTheory Haar
open scoped InnerProductSpace

section
variable {V : Type} [NormedAddCommGroup V] {L : Submodule ℤ V} {d : V} {τ : ℝ}

variable [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- PAPER. P03 Section 13.1: `(1 + cos 2π ⟪d, z⟫) / 2` is an acceptance function on `V / L`. -/
theorem isAcceptOn_cosAcc (hd : d ∈ dual L) : IsAcceptOn L (cosAcc d) where
  measurable := by
    unfold cosAcc
    fun_prop
  nonneg z := by
    unfold cosAcc
    linarith [neg_one_le_cos (2 * π * ⟪d, z⟫_ℝ)]
  le_one z := by
    unfold cosAcc
    linarith [cos_le_one (2 * π * ⟪d, z⟫_ℝ)]
  per y hy x := by simp only [cosAcc, ← re_chr, periodic_chr hd y hy]

private theorem integral_cos (μ : Measure V) [IsFiniteMeasure μ] :
    ∫ z, cos (2 * π * ⟪d, z⟫_ℝ) ∂μ = (∫ z, chr d z ∂μ).re := by
  simp only [← re_chr]
  exact integral_re (.of_bound (by fun_prop) 1 (.of_forall fun _ => (norm_chr ..).le))

variable [FiniteDimensional ℝ V]

theorem integral_cos_inner (τ : ℝ) (d : V) :
    ∫ z, cos (2 * π * ⟪d, z⟫_ℝ) ∂gaussianMeasure V τ = exp (-π * τ ^ 2 * ‖d‖ ^ 2) := by
  rw [integral_cos, integral_chr_gaussianMeasure, Complex.ofReal_re]

/-- The Fourier coefficients of `cosAcc d` are `1/2` at `0` and `1/4` at `± d`. -/
private theorem coef_cosAcc [DecidableEq (dual L)] (hL : IsFullRankLattice L) (d y : dual L) :
    coef L (cosAcc (d : V)) y =
    (if y = 0 then 1 / 2 else 0) + (if y = -d then 1 / 4 else 0) + if y = d then 1 / 4 else 0 := by
  have := hL.isProbabilityMeasure_unif
  have int (w : V) : Integrable (chr w) (unif L) := .of_bound (by fun_prop) 1 (.of_forall fun _ => (norm_chr ..).le)
  have orthogonal (w : dual L) : ∫ z, chr (w : V) z ∂unif L = if w = 0 then 1 else 0 := by
    split_ifs with zero
    · simp [zero]
    · exact hL.integral_chr w.2 (by simpa using zero)
  have expand (z : V) : (cosAcc (d : V) z : ℂ) * chr (y : V) z =
      1 / 2 * chr (y : V) z + 1 / 4 * chr ((d + y : dual L) : V) z + 1 / 4 * chr ((-d + y : dual L) : V) z := by
    rw [cosAcc, ← re_chr, Submodule.coe_add, Submodule.coe_add, Submodule.coe_neg, chr_add_left, chr_add_left,
      ← conj_chr]
    push_cast
    rw [Complex.re_eq_add_conj]
    ring
  simp only [coef, expand]
  rw [integral_add (((int _).const_mul _).fun_add ((int _).const_mul _)) ((int _).const_mul _),
    integral_add ((int _).const_mul _) ((int _).const_mul _)]
  simp only [integral_const_mul, orthogonal, add_eq_zero_iff_neg_eq, neg_neg, mul_ite, mul_one, mul_zero,
    eq_comm (b := y)]

/-- PAPER. P03 Section 13.1: its advantage, by (6.1). -/
theorem adv_cosAcc (hL : IsFullRankLattice L) (hd : d ∈ dual L) (h0 : d ≠ 0) (hτ : 0 < τ) :
    adv L (cosAcc d) τ = 1 / 2 * exp (-π * τ ^ 2 * ‖d‖ ^ 2) := by
  classical
  let w : dual L := ⟨d, hd⟩
  have accept := isAcceptOn_cosAcc hd
  have fourier := hasSum_coef hL accept.measurable accept.abs_le accept.per (pow_pos hτ 2)
  have terms : HasSum (fun y : dual L => coef L (cosAcc d) y * exp (-π * τ ^ 2 * ‖(y : V)‖ ^ 2))
      (1 / 2 + 1 / 4 * exp (-π * τ ^ 2 * ‖d‖ ^ 2) + 1 / 4 * exp (-π * τ ^ 2 * ‖d‖ ^ 2) : ℂ) := by
    refine (((hasSum_ite_eq 0 _).add (hasSum_ite_eq (-w) _)).add (hasSum_ite_eq w _)).congr_fun fun y => ?_
    rw [coef_cosAcc hL w y, add_mul, add_mul]
    congr 2 <;> split_ifs with e <;> simp [w, e]
  have noisy : ∫ z, cosAcc d z ∂gaussianMeasure V τ = 1 / 2 + 1 / 2 * exp (-π * τ ^ 2 * ‖d‖ ^ 2) := by
    have value := fourier.unique terms
    rw [sqrt_sq hτ.le] at value
    exact Complex.ofReal_injective (value.trans (by push_cast; ring))
  have uniform : mean L (cosAcc d) = 1 / 2 := by
    have zero : coef L (cosAcc d) 0 = 1 / 2 := by simpa [w, h0, h0.symm, Subtype.ext_iff] using coef_cosAcc hL w 0
    exact Complex.ofReal_injective ((coef_zero.symm.trans zero).trans (by norm_num))
  rw [adv, noisy, uniform, add_sub_cancel_left, abs_of_pos (by positivity)]

/-- PAPER. P03 Section 13.1: the advantage is inverse polynomial only if `‖d‖ = O(√(log n)) / τ`. -/
theorem norm_le_of_adv (hL : IsFullRankLattice L) (hd : d ∈ dual L) (h0 : d ≠ 0) (hτ : 0 < τ) {n c : ℕ} (hn : 1 ≤ n)
    (h : ((n : ℝ) ^ c)⁻¹ ≤ adv L (cosAcc d) τ) : ‖d‖ ≤ √(c * log n / π) / τ := by
  rw [adv_cosAcc hL hd h0 hτ] at h
  have exp_le : exp (-(c * log n)) ≤ exp (-π * τ ^ 2 * ‖d‖ ^ 2) := by
    rw [exp_neg, ← log_pow, exp_log (by positivity)]
    linarith [exp_pos (-π * τ ^ 2 * ‖d‖ ^ 2)]
  have sq_le : (τ * ‖d‖) ^ 2 ≤ c * log n / π := by
    rw [le_div_iff₀ pi_pos]
    linarith [exp_le_exp.1 exp_le]
  exact (le_div_iff₀' hτ).2 (le_sqrt_of_sq_le sq_le)

/-- The mean over the torus of the indicator function of `L + S` is at most the volume of `S` over `det L`. -/
private theorem unif_le (hL : IsFullRankLattice L) {S : Set V} (hS : MeasurableSet S) :
    unif L {z | ∃ y ∈ L, z - y ∈ S} ≤ volume S / .ofReal (covolume L) := by
  obtain ⟨_, _⟩ := hL.isZLattice
  obtain ⟨meas, le⟩ := haar_image_le (L := L) hS
  rw [← hL.map_pr_unif, Measure.map_apply measurable_pr meas] at le
  rw [ENNReal.div_eq_inv_mul]
  refine (measure_mono ?_).trans le
  rintro z ⟨y, hy, h⟩
  exact ⟨_, h, by simp [hy]⟩

end

/-- PAPER. P03 Section 13.1: the lattice `ℤ`. -/
theorem adv_int {τ : ℝ} (hτ : 0 < τ) : adv (Submodule.span ℤ {(1 : ℝ)}) (cosAcc 1) τ = 1 / 2 * exp (-π * τ ^ 2) ∧
    successiveMinimum (dual (Submodule.span ℤ {(1 : ℝ)})) 1 = 1 ∧
    1 = √(log (1 / (2 * adv (Submodule.span ℤ {(1 : ℝ)}) (cosAcc 1) τ)) / π) / τ := by
  have hL : IsFullRankLattice (Submodule.span ℤ {(1 : ℝ)}) := by
    simpa [spannedLattice] using spans_lat (Module.Basis.singleton Unit ℝ)
  have hd : dual (Submodule.span ℤ {(1 : ℝ)}) = Submodule.span ℤ {(1 : ℝ)} := by
    simpa using dual_span_of_orthonormal (v := fun _ : Unit => (1 : ℝ)) (by simp)
  have one : (1 : ℝ) ∈ Submodule.span ℤ {(1 : ℝ)} := Submodule.mem_span_singleton_self _
  have value : adv (Submodule.span ℤ {(1 : ℝ)}) (cosAcc 1) τ = 1 / 2 * exp (-π * τ ^ 2) := by
    rw [adv_cosAcc hL (hd.symm ▸ one) one_ne_zero hτ, norm_one, one_pow, mul_one]
  refine ⟨value, ?_, ?_⟩
  · rw [hd]
    refine (isLeast_lam_one hL.isLattice (by simp)).unique ⟨⟨1, ⟨one, one_ne_zero⟩, norm_one⟩, ?_⟩
    rintro _ ⟨x, ⟨hx, h0⟩, rfl⟩
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have le : (1 : ℝ) ≤ |(z : ℝ)| := mod_cast Int.one_le_abs fun zero => by simp [zero] at h0
    simpa using le
  · rw [value, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul, one_div, ← exp_neg, log_exp, neg_mul, neg_neg,
      mul_div_cancel_left₀ _ pi_ne_zero, sqrt_sq hτ.le, div_self hτ.ne']

/-! ## Proposition 13.1 -/

variable {n : ℕ}

/-- The radius of the ball of volume one. -/
private noncomputable def unitRadius (n : ℕ) : ℝ := Real.Gamma (n / 2 + 1) ^ (n : ℝ)⁻¹ / √π

@[sign] private theorem unitRadius_pos : 0 < unitRadius n := by
  unfold unitRadius
  positivity

private theorem unitRadius_pow (hn : n ≠ 0) : unitRadius n ^ n = (ballVol n)⁻¹ := by
  rw [unitRadius, div_pow, rpow_inv_natCast_pow (by positivity) hn, ballVol_eq, inv_div]

private theorem ballVol_mul_pow (hn : n ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    ballVol n * (c ^ (n : ℝ)⁻¹ * unitRadius n) ^ n = c := by
  rw [mul_pow, unitRadius_pow hn, rpow_inv_natCast_pow hc hn]
  field_simp

/-- Stirling's formula. -/
private theorem le_unitRadius_sq (hn : n ≠ 0) : n / (2 * π * exp 1) * (π * n) ^ (n : ℝ)⁻¹ ≤ unitRadius n ^ 2 := by
  logs [ballVol_mul_sqrt_le (Nat.pos_of_ne_zero hn), unitRadius_pow hn, ballVol_pos n]

/-- The points come in pairs `± x`. -/
private theorem two_le_count {Λ : Submodule ℤ (Vec (Fin n))} {R : ℝ} {x : Vec (Fin n)} (hx : x ∈ Λ) (h0 : x ≠ 0)
    (short : ‖x‖ < R) :
    (2 : ENNReal) ≤ ∑' y : {y // y ∈ Λ ∧ y ≠ 0}, (Metric.ball (0 : Vec (Fin n)) R).indicator 1 y.1 := by
  have ne : (⟨x, hx, h0⟩ : {y // y ∈ Λ ∧ y ≠ 0}) ≠ ⟨-x, neg_mem hx, neg_ne_zero.2 h0⟩ := fun e => by
    have twice : (2 : ℝ) • x = 0 := by rw [two_smul, add_eq_zero_iff_eq_neg, ← Subtype.mk.inj e]
    exact h0 (by simpa using twice)
  refine le_trans ?_ (ENNReal.sum_le_tsum {⟨x, hx, h0⟩, ⟨-x, neg_mem hx, neg_ne_zero.2 h0⟩})
  rw [Finset.sum_pair ne]
  simp [short, one_add_one_eq_two]

/-- By Siegel's mean value theorem, some lattice of determinant `1` has no nonzero point in the open ball of volume
`2 (1 - t)^n`; hence `λ₁(Λ) ≥ 2^(1/n) (1 - t) r_n`. -/
private theorem exists_no_short (hn : 2 ≤ n) {t : ℝ} (pos : 0 < t) (lt : t < 1) :
    ∃ Λ : Submodule ℤ (Vec (Fin n)), IsFullRankLattice Λ ∧ covolume Λ = 1 ∧
      ∀ x ∈ Λ, x ≠ 0 → 2 ^ (n : ℝ)⁻¹ * (1 - t) * unitRadius n ≤ ‖x‖ := by
  set R := 2 ^ (n : ℝ)⁻¹ * (1 - t) * unitRadius n with radius
  have rest : 0 < 1 - t := sub_pos.2 lt
  have volume : ballVol n * R ^ n = 2 * (1 - t) ^ n := by
    rw [radius, mul_right_comm, mul_pow, ← mul_assoc, ballVol_mul_pow (by omega) zero_le_two]
  have small : 2 * (1 - t) ^ n < 2 := by linarith [pow_lt_one₀ rest.le (sub_lt_self 1 pos) (show n ≠ 0 by omega)]
  obtain ⟨μ, hμ⟩ := exists_family
  have rank : Module.finrank ℝ (⊤ : Submodule ℝ (Vec (Fin n))) = n := by simp
  have siegel := mean_count_short hμ (rank.ge.trans' hn) one_pos (show 0 < R by positivity)
  rw [rank, volume, div_one] at siegel
  by_contra! short
  have pairs := mean_mono (μ := μ) (W := ⊤) (F := fun _ => 2) one_pos (by omega) fun Λ lat span vol =>
    have ⟨_, hx, h0, lt⟩ := short Λ ⟨lat, span⟩ vol
    two_le_count hx h0 lt
  rw [siegel, mean_const hμ (by omega), ENNReal.ofNat_le_ofReal] at pairs
  exact small.not_ge pairs

/-- The indicator function of the points within `ϱ` of a unimodular lattice, at the width `ϱ √(π / 2n)`. -/
private theorem exists_adv_near (hn : n ≠ 0) {L : Submodule ℤ (Vec (Fin n))} (hL : IsFullRankLattice L)
    (hc : covolume L = 1) {ϱ v : ℝ} (hϱ : 0 < ϱ) (hv : 0 ≤ v) (vol : ballVol n * ϱ ^ n = v) :
    ∃ a, IsAcceptOn L a ∧ 3 / 4 - v ≤ adv L a (ϱ * √(π / (2 * n))) := by
  set S := {z : Vec (Fin n) | ∃ y ∈ L, z - y ∈ Metric.ball 0 ϱ}
  have hS : MeasurableSet S := by
    simp only [S, Set.ofPred_exists, Set.ofPred_and]
    exact (isOpen_iUnion fun y => isOpen_const.inter (Metric.isOpen_ball.preimage (by fun_prop))).measurableSet
  have per (y) (hy : y ∈ L) (z) : z + y ∈ S ↔ z ∈ S :=
    ⟨fun ⟨w, hw, h⟩ => ⟨w - y, sub_mem hw hy, by rwa [sub_sub_eq_add_sub]⟩,
      fun ⟨w, hw, h⟩ => ⟨w + y, add_mem hw hy, by rwa [add_sub_add_right_eq_sub]⟩⟩
  refine ⟨_, isAcceptOn_indicator hS per, le_trans ?_ (le_abs_self _)⟩
  have small : (unif L).real S ≤ v := by
    refine ENNReal.toReal_le_of_le_ofReal hv ((unif_le hL measurableSet_ball).trans_eq ?_)
    rw [hc, ENNReal.ofReal_one, div_one, ← ofReal_measureReal measure_ball_lt_top.ne, volume_real_ball _ hϱ,
      finrank_euclideanSpace_fin, mul_comm, vol]
  have moment : ∫ z : Vec (Fin n), ‖z‖ ^ 2 ∂gaussianMeasure _ (ϱ * √(π / (2 * n))) = ϱ ^ 2 * (1 / 4) := by
    rw [integral_norm_sq_gaussianMeasure, finrank_euclideanSpace_fin, mul_pow ϱ, sq_sqrt (by positivity)]
    field
  have far (z) (hz : z ∉ S) : ϱ ≤ ‖z‖ := not_lt.1 fun h => hz ⟨0, zero_mem _, by simpa using h⟩
  have square : Integrable (fun z : Vec (Fin n) => ‖z‖ ^ 2) (gaussianMeasure _ (ϱ * √(π / (2 * n)))) :=
    integrable_norm_pow 2
  have large : (gaussianMeasure _ (ϱ * √(π / (2 * n)))).real Sᶜ ≤ 1 / 4 := (measureReal_mono far).trans
    ((measureReal_le_norm_le square hϱ).trans_eq (by rw [moment]; field_simp))
  rw [probReal_compl_eq_one_sub hS] at large
  rw [P03.mean, integral_indicator_one hS, integral_indicator_one hS]
  linarith

/-- The last display of the proof, for `τ = ϱ √(π / 2n)`, `ϱ = 0.03^(1/n) r_n` and a vector of norm `x`. -/
private theorem le_mul_div_sqrt (hn : 6 ≤ n) {t x : ℝ} (lt : t < 1)
    (long : 2 ^ (n : ℝ)⁻¹ * (1 - t) * unitRadius n ≤ x) :
    0.073 * (1 - t) ≤ 0.03 ^ (n : ℝ)⁻¹ * unitRadius n * √(π / (2 * n)) * x / √n := by
  have rest : 0 < 1 - t := sub_pos.2 lt
  have one : 1 ≤ (0.06 * π * n) ^ (n : ℝ)⁻¹ := one_le_rpow (by logs) (by positivity)
  generalize 1 - t = s at *
  calc 0.073 * s ≤ s * ((0.06 * π * n) ^ (n : ℝ)⁻¹ / (2 * exp 1 * √(2 * π))) := by logs
    _ ≤ s * (0.06 ^ (n : ℝ)⁻¹ * √π * unitRadius n ^ 2 / (√2 * n)) := by logs [le_unitRadius_sq (n := n) (by omega)]
    _ = 0.03 ^ (n : ℝ)⁻¹ * unitRadius n * √(π / (2 * n)) * (2 ^ (n : ℝ)⁻¹ * s * unitRadius n) / √n := by
        rw [show (0.06 : ℝ) = 2 * 0.03 by norm_num]
        logs
    _ ≤ _ := by gcongr

/-- Nothing is assumed. P03 Proposition 13.1. -/
theorem normLower : Limits.NormLower := by
  intro n hn
  obtain ⟨Λ, hΛ, hc, long⟩ := exists_no_short (n := n) (t := 0.04) (by omega) (by norm_num) (by norm_num)
  have hc' : covolume (dual Λ) = 1 := by simpa [hc] using hΛ.isLattice.covol_dual
  obtain ⟨a, ha, hadv⟩ := exists_adv_near (by omega) hΛ.dual hc' (by positivity) (by norm_num)
    (ballVol_mul_pow (by omega) (c := 0.03) (by norm_num))
  refine ⟨dual Λ, _, a, hΛ.dual, by positivity, ha, le_trans (by norm_num) hadv, fun d hd h0 => ?_⟩
  rw [hΛ.isLattice.dual_dual] at hd
  have display := le_mul_div_sqrt hn (by norm_num) (long d hd h0)
  rw [div_le_iff₀' (by positivity), ← le_div_iff₀ (by positivity)]
  exact le_trans (by norm_num) display

end QL.P03

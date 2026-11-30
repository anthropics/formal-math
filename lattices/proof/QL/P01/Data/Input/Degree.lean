/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Data.Input.Pseudo
public import QL.P01.Data.Input.Checks
public import QL.Num.App.Functions
import QL.Data.Algebra.RealSubfield
import QL.P01.Lemmas.LatticeOver
import QL.NumberField.Place.Above

/-! # Degrees as logarithms of rational numbers, and inequalities between degrees (Lemma C.4 (c)) -/

public section

namespace QL

open NumberField Module Real

section

variable {E ι κ : Type} [Field E] [NumberField E] [IsTotallyReal E] [Fintype ι] [Fintype κ]

/-- Proof of C.4 (c), first sentence, for any pseudo-basis. -/
theorem Metric.Over.exp_deg_eq [DecidableEq κ] {h : Metric E ι} {T : Matrix ι ι E} (hT : h.Over T)
    {W : Submodule (𝓞 E) (ι → E)} {𝔟 : κ → FractionalIdealOf E} {f : κ → ι → E} (b : IsPseudoBasis W 𝔟 f) :
    exp (-(2 * finrank ℚ E * h.degree W)) = normDet T 𝔟 f := by
  have e (v : Place E) : h.gramDeterminant v f = v (gramOn T.bilin f).det := by
    rw [h.gramDeterminant_real, RingHom.map_det]
    congr 1
    ext i l
    rw [gramOn]
    exact hT.bilinearAt_eq ..
  have det_pos v := h.gramDeterminant_pos v b.indep
  have exponent (x y : ℝ) : -(2 * finrank ℚ E * (-x / finrank ℚ E - y / finrank ℚ E / 2)) = 2 * x + y := by
    field_simp
    ring
  rw [b.deg_eq h, mean, exponent, exp_add, two_mul, exp_add, exp_sum, exp_sum, normDet, map_prod]
  simp only [exp_log (absNorm_pos (b.ne _)), exp_log (det_pos _)]
  simp only [e]
  push_cast
  rw [norm_eq_prod, pow_two]

variable {N r : ℕ} {w u x : ℝ} {a : κ → ℤ} {a₀ : ℤ} {y : κ → ℝ}

private theorem exp_zpow (x : ℝ) (z : ℤ) : exp x ^ z = exp (z * x) := by rw [← rpow_intCast, ← exp_mul, mul_comm]

private theorem sum_eq (N : ℕ) (a : κ → ℤ) (y : κ → ℝ) :
    ∏ i, exp (-(2 * N * y i)) ^ a i = exp (-(2 * N) * ∑ i, a i * y i) := by
  rw [Finset.mul_sum, exp_sum]
  exact Finset.prod_congr rfl fun i _ => by
    rw [exp_zpow]
    congr 1
    simp
    ring

/-- Proof of C.4 (c), second sentence: the inequalities `deg W > μ(U) + x` and `≥`, for `w = deg W`, `u = deg U`,
`r = rk U`, after multiplication by `rk U`; `sum_test` multiplies by `-2N`. -/
theorem slope_test {r : ℝ} (hr : 0 < r) :
    (w > u / r + x ↔ r * w - u > r * x) ∧ (w ≥ u / r + x ↔ r * w - u ≥ r * x) := by
  have scaled : r * (u / r + x) = u + r * x := by field
  rw [gt_iff_lt, ge_iff_le, ← mul_lt_mul_iff_right₀ hr, ← mul_le_mul_iff_right₀ hr, scaled]
  exact ⟨lt_sub_iff_add_lt'.symm, le_sub_iff_add_le'.symm⟩

/-- Proof of C.4 (c), second sentence: the inequalities `∑ a_i deg W_i > a_0 x` and `≥`, for `y_i = deg W_i`, after
multiplication by `-2N` and exponentiation. -/
theorem sum_test (hN : 0 < N) :
    (∑ i, a i * y i > a₀ * x ↔ ∏ i, exp (-(2 * N * y i)) ^ a i < exp (2 * x) ^ (-(N * a₀))) ∧
    (∑ i, a i * y i ≥ a₀ * x ↔ ∏ i, exp (-(2 * N * y i)) ^ a i ≤ exp (2 * x) ^ (-(N * a₀))) := by
  have h : -(2 * N : ℝ) < 0 := neg_neg_of_pos (by positivity)
  rw [sum_eq, exp_zpow, show (-(N * a₀) : ℤ) * (2 * x) = -(2 * N) * (a₀ * x) by simp; ring, exp_lt_exp, exp_le_exp,
    mul_lt_mul_left_of_neg h, mul_le_mul_left_of_neg h]
  exact ⟨.rfl, .rfl⟩

/-- Proof of C.4 (c), second sentence: the exponents `z` and `-N z` are at most `N max{2, rk U}²` in absolute
value. -/
theorem natAbs_exponents_le (hN : 0 < N) {z : ℤ} (hz : |z| ≤ max 2 r ^ 2) :
    z.natAbs ≤ N * max 2 r ^ 2 ∧ (-(N * z)).natAbs ≤ N * max 2 r ^ 2 := by
  have single : z.natAbs ≤ max 2 r ^ 2 := by
    zify
    exact_mod_cast hz
  rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
  exact ⟨single.trans (Nat.le_mul_of_pos_left _ hN), Nat.mul_le_mul_left N single⟩

end

variable {k : ℕ} [QCoord (EN k)] {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] {T : Matrix ι ι (EN k)}
  {X : Submodule (ON k) (ι → EN k)} {h : Metric (EN k) ι}

/-- The indices with `𝔟_i ≠ 0` may be listed in any way. -/
theorem normDet_pb {listed : Fintype (PbIdx ⊥ X)} {equal : DecidableEq (PbIdx ⊥ X)} :
    normDet T (fun i : PbIdx ⊥ X => pbIdeal ⊥ X i) (fun i => pbVec ⊥ X i) = expDeg T X := by
  rw [expDeg, Subsingleton.elim listed (Fintype.ofFinite _), Subsingleton.elim equal Subtype.instDecidableEq]

variable (hT : h.Over T) (hX : X.FG)
include hT hX

/-- Lemma C.4 (c), first assertion. -/
theorem Metric.Over.exp_deg : exp (-(2 * 2 ^ k * h.degree X)) = expDeg T X := by
  have := hT.exp_deg_eq (isPseudoBasis_pb hX)
  rwa [finrank_EN, Nat.cast_pow] at this

omit hX in
/-- Lemma C.4 (c), second assertion: `∑ a_i deg X_i > a_0 x` and `≥` are inequalities between rational numbers; `x` is
given by `q = e^(2x)`. -/
theorem Metric.Over.compare_degrees {κ : Type} [Fintype κ] {X : κ → Submodule (ON k) (ι → EN k)} (hX : ∀ i, (X i).FG)
    (a : κ → ℤ) (a₀ : ℤ) {x : ℝ} {q : ℚ} (hx : exp (2 * x) = q) :
    (∑ i, a i * h.degree (X i) > a₀ * x ↔ ∏ i, expDeg T (X i) ^ a i < q ^ (-((2 ^ k : ℕ) * a₀))) ∧
    (∑ i, a i * h.degree (X i) ≥ a₀ * x ↔ ∏ i, expDeg T (X i) ^ a i ≤ q ^ (-((2 ^ k : ℕ) * a₀))) := by
  have test := sum_test (y := fun i => h.degree (X i)) (a := a) (a₀ := a₀) (x := x) k.two_pow_pos
  simp only [Nat.cast_pow (α := ℝ), Nat.cast_ofNat, hT.exp_deg (hX _), hx] at test
  exact_mod_cast test

theorem Metric.Over.expDeg_pos : 0 < expDeg T X := by exact_mod_cast hT.exp_deg hX ▸ exp_pos _

/-- The number `expDeg T X` through the Gram determinant of the HNF basis of `X`. -/
theorem Metric.Over.expDeg_eq : expDeg T X = (trGram T (zb X)).det / 2 ^ (moduleRank X * (2 ^ k - 1)) := by
  have gram : h.covol X ^ 2 = ((trGram T (zb X)).det : ℚ) := by
    have basis := isBasis_zgen (fg_restrictScalars hX)
    rw [h.covol_sq basis.toBasis, Rat.cast_det]
    congr 1
    ext i j
    exact (congrArg₂ h.inner (basis.coe_toBasis i) (basis.coe_toBasis j)).trans (hT.inner_eq ..)
  refine Rat.cast_injective (α := ℝ) ?_
  rw [← hT.exp_deg hX, Rat.cast_div, ← gram, h.covol_eq_exp hX, mul_pow, ← rpow_mul_natCast two_pos.le,
    ← exp_nat_mul, Rat.cast_pow, ← rpow_natCast _ (_ * _), eq_div_iff (by positivity), mul_comm]
  push_cast [Nat.one_le_two_pow]
  congr 2 <;> ring

theorem Metric.Over.deg_eq_log : h.degree X = log ((expDeg T X)⁻¹ : ℚ) / (2 * 2 ^ k : ℕ) := by
  rw [Rat.cast_inv, ← hT.exp_deg hX, log_inv, log_exp, neg_neg]
  push_cast
  rw [mul_div_cancel_left₀ _ (by positivity)]

end QL

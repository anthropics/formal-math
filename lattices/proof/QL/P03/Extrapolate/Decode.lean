/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P03.Extrapolate.Extra
import QL.P03.Quotient.Params
import QL.P03.Quotient.Frame
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Lattice.Gauss.Law.Basic
import QL.P03.ExtrapolateWeights
public import QLStatement.P03.Lemmas.Steps
import QL.Comb.List.Basic
import QL.Num.Logs.Basic
import QL.Analysis.Measure.Inequalities
import QL.Lattice.Torus.Haar
import QL.Lattice.Euclid.Flag.Basic
import QL.LinAlg.Matrix.Inverse
public import QL.Text.Alg.Cost.Events
import QL.Comb.List.Split

/-! # Paper 3, Section 10: decoding

One text for points of a Euclidean space (Section 10) and for rational vectors (Lemma 11.6): `T` holds the points,
`Y` the estimates, `P` is `Ĝ⁺`, and `rd` rounds the numbers `⟪c_j, ·⟫`. The estimates are calls: `(none, x)` asks for
`Y^g(x)`, and `(some i, x)`, in the iteration `i`, for `Y^w(x)`. -/

public section

namespace QL.P03

open P02 Euclid MeasureTheory
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k m J N : ℕ} {θ : ℝ}
  {f : V → ℝ} {ζ g : Fin m → V}

/-- PAPER. P03 Section 10: if `u` is an error vector of the target `t`, then `j u` is an error vector of `j t`. -/
theorem zsmul_sub_mem {V : Type} [AddCommGroup V] {Λ : Submodule ℤ V} {t u : V} (h : t - u ∈ Λ) (j : ℤ) :
    j • t - j • u ∈ Λ :=
  smul_sub j t u ▸ Λ.smul_mem j h

/-! ## Lemma 10.1: least squares -/

private theorem normSq_rows (g' : Fin m → V) (u : V) : ‖(rowMap g' - rowMap g) u‖ ^ 2 = ∑ i, ⟪g' i - g i, u⟫_ℝ ^ 2 := by
  rw [sub_apply]
  simp [EuclideanSpace.real_norm_sq_eq, inner_sub_left, rowMap]

section
open Matrix Real

private theorem gram_invertible (h : Function.Injective (rowMap g)) :
    haveI := FiniteDimensional.complete ℝ V
    ((rowMap g).adjoint ∘L rowMap g).IsInvertible := by
  have := FiniteDimensional.complete ℝ V
  have inj : Function.Injective ((rowMap g).adjoint ∘L rowMap g).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun x (hx : (rowMap g).adjoint (rowMap g x) = 0) => ?_
    refine (injective_iff_map_eq_zero _).1 h x ?_
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← ContinuousLinearMap.adjoint_inner_left, hx, inner_zero_left]
  refine ⟨(LinearEquiv.ofInjectiveEndo _ inj).toContinuousLinearEquiv, ?_⟩
  ext
  rfl

/-- PAPER. P03 Section 10: `Ĝ⁺ Ĝ = Id`. -/
theorem pinv_rowMap (h : Function.Injective (rowMap g)) (x : V) : pinv g (rowMap g x) = x :=
  (gram_invertible h).inverse_apply_eq.2 rfl

/-- The normal equations. -/
private theorem inner_pinv (h : Function.Injective (rowMap g)) (Y : Vec (Fin m)) (y : V) :
    ⟪rowMap g (pinv g Y), rowMap g y⟫_ℝ = ⟪Y, rowMap g y⟫_ℝ := by
  have := FiniteDimensional.complete ℝ V
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (⟪·, y⟫_ℝ) ((gram_invertible h).inverse_apply_eq.1 rfl).symm

theorem rowMap_injective {c : ℝ} (hc : 0 < c) (h : ∀ x, c * ‖x‖ ≤ ‖rowMap g x‖) :
    Function.Injective (rowMap g) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right ?_ hc)
  simpa only [hx, norm_zero] using h x

private theorem norm_pinv_le_of {c : ℝ} (hc : 0 < c) (h : ∀ x, c * ‖x‖ ≤ ‖rowMap g x‖) : ‖pinv g‖ ≤ 1 / c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y => ?_
  have sq_le : ‖rowMap g (pinv g Y)‖ * ‖rowMap g (pinv g Y)‖ ≤ ‖Y‖ * ‖rowMap g (pinv g Y)‖ := by
    rw [← real_inner_self_eq_norm_mul_norm, inner_pinv (rowMap_injective hc h)]
    exact real_inner_le_norm ..
  have proj_le : ‖rowMap g (pinv g Y)‖ ≤ ‖Y‖ := by
    by_contra! lt
    nlinarith [norm_nonneg Y]
  rw [one_div_mul_eq_div, le_div_iff₀' hc]
  exact (h _).trans proj_le

/-- PAPER. P03 (Coordinates, after Definition 8.2): the least-squares solution is `Š⁻¹ ∑ Y_i ǧ_i`. -/
theorem co_pinv {Γ : Matrix (Fin k) (Fin k) ℝ} (hΓ : Γ.PosDef) (g : Fin m → Fin k → ℝ)
    (h : Function.Injective (rowMap fun i => Sp.row Γ (g i))) (Y : Vec (Fin m)) :
    Sp.co (pinv (fun i => Sp.row Γ (g i)) Y) = (checkS (List.ofFn g))⁻¹ *ᵥ ∑ i, Y i • g i := by
  set G := rowMap fun i => Sp.row Γ (g i)
  have mulVec_eq (x : Fin k → ℝ) : checkS (List.ofFn g) *ᵥ x = ∑ i, (g i ⬝ᵥ x) • g i := by
    simp [checkS, List.map_ofFn, List.sum_ofFn, sum_mulVec, vecMulVec_mulVec]
  have inner_row (Y : Vec (Fin m)) (y : Sp Γ) : ⟪Y, G y⟫_ℝ = (∑ i, Y i • g i) ⬝ᵥ Sp.co y := by
    simp [G, PiLp.inner_apply, Sp.inner_row hΓ, sum_dotProduct, mul_comm]
  have gram (x y : Sp Γ) : ⟪G x, G y⟫_ℝ = (checkS (List.ofFn g) *ᵥ Sp.co x) ⬝ᵥ Sp.co y := by
    rw [inner_row, mulVec_eq]
    simp only [G, rowMap_apply, Sp.inner_row hΓ]
  have unit : IsUnit (checkS (List.ofFn g)) := by
    refine mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (mulVecLin _)).2 fun x hx => ?_)
    refine (injective_iff_map_eq_zero _).1 h (Sp.of Γ x) ?_
    rw [← inner_self_eq_zero (𝕜 := ℝ), gram, Sp.co_of, show _ *ᵥ x = 0 from hx, zero_dotProduct]
  have normal : checkS (List.ofFn g) *ᵥ Sp.co (pinv (fun i => Sp.row Γ (g i)) Y) = ∑ i, Y i • g i := by
    refine dotProduct_eq _ _ fun y => ?_
    rw [← Sp.co_of (Γ := Γ) y, ← gram, inner_pinv h, inner_row]
  rw [← normal, inv_mulVec_cancel _ ((isUnit_iff_isUnit_det _).1 unit)]

variable [MeasurableSpace V]

/-- PAPER. P03 Section 10: `‖Ĝ⁺‖ ≤ 4 / 3θ`. -/
theorem IsSystem.norm_pinv_le (h : IsSystem f θ ζ g) (hθ : 0 < θ) : ‖pinv g‖ ≤ 4 / (3 * θ) :=
  (norm_pinv_le_of (by positivity) h.inj).trans_eq (by field)

/-- PAPER. P03 Lemma 10.1, part (a), for every `f`. `rowMap g` is `Ĝ`. -/
theorem IsSystem.ls (h : IsSystem f θ ζ g) (hθ : 0 < θ) (u : V) (Y Y' : Vec (Fin m)) :
    ‖pinv g Y' - u‖ ≤ 4 / (3 * θ) * (‖Y' - Y‖ + ‖Y - rowMap (fun i => grd f (ζ i)) u‖ +
      ‖(rowMap (fun i => grd f (ζ i)) - rowMap g) u‖) := by
  have inj : Function.Injective (rowMap g) := rowMap_injective (by positivity) h.inj
  have split : pinv g Y' - u = pinv g ((Y' - Y) + (Y - rowMap (fun i => grd f (ζ i)) u) +
      (rowMap (fun i => grd f (ζ i)) - rowMap g) u) := by
    rw [← pinv_rowMap inj u, ← map_sub, pinv_rowMap inj u]
    congr 1
    simp
  grw [split, ContinuousLinearMap.le_opNorm, h.norm_pinv_le hθ, norm_add₃_le]

private theorem continuous_extraVec [BorelSpace V] (hf : IsAcceptanceFunction f) (b : Bool) :
    Continuous (extraVec b J f ζ) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_extra (measurable_tilt hf _) (abs_tilt_le hf _) b)

private theorem setOf_goodErr : {u | GoodErr J θ f ζ g u} =
    {u | ‖extraVec true J f ζ u - rowMap (fun i => grd f (ζ i)) u‖ ≤ 1 / 4 * θ * (1 / (2 * J))} ∩
      {u | ‖(rowMap (fun i => grd f (ζ i)) - rowMap g) u‖ ≤ 1 / 4 * θ * (1 / (2 * J))} :=
  Set.ext fun _ => ⟨fun h => ⟨h.extra, h.rows⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The set `S` of the proof of Corollary 10.4 is closed, because `Y^g` is continuous. -/
theorem isClosed_goodErr [BorelSpace V] (hf : IsAcceptanceFunction f) : IsClosed {u | GoodErr J θ f ζ g u} := by
  have cont : Continuous (extraVec true J f ζ) := continuous_extraVec hf true
  rw [setOf_goodErr]
  exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)

private theorem normSq_extra (b : Bool) (u : V) : ‖extraVec b J f ζ u - rowMap (fun i => grd f (ζ i)) u‖ ^ 2 =
    ∑ i, (extra b J (tilt f (ζ i)) u - ⟪grad1 (tilt f (ζ i)), u⟫_ℝ) ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, extraVec, grd]

/-- PAPER. P03 Equation 10.1 in the printed form; a system of gradients has `m ≥ 1` if `k ≥ 1`. -/
theorem fineJ_iff_le_div (hm : 1 ≤ m) : FineJ J θ m ↔ 1 ≤ J ∧ epsJ J ≤ θ / (70 * √m) := by
  rw [le_div_iff₀ (by positivity)]
  exact ⟨fun h => ⟨h.one_le, h.le⟩, fun h => ⟨h.1, h.2⟩⟩

/-- (10.1): `√m ε_J ≤ θ / 70` -/
private theorem FineJ.sqrt_mul_le (hJ : FineJ J θ m) : √m * epsJ J ≤ θ / 70 := by linarith [hJ.le]

private theorem IsSystem.sum_le (h : IsSystem f θ ζ g) : ∑ i, ‖grd f (ζ i) - g i‖ ^ 2 ≤ (θ / 400) ^ 2 := by
  simpa only [norm_sub_rev (g _)] using (sqrt_le_iff.1 h.near).2

/-- Jensen's inequality for weights of sum at most 1. -/
private theorem exp_sum_le {p : Fin m → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i ≤ 1) (a : Fin m → ℝ) :
    exp (∑ i, p i * a i) ≤ (1 - ∑ i, p i) + ∑ i, p i * exp (a i) := by
  have nonneg : ∀ o ∈ (Finset.univ : Finset (Option (Fin m))), 0 ≤ o.elim (1 - ∑ i, p i) p := by
    rintro (_ | i) - <;> simp [h0, h1]
  simpa using convexOn_exp.map_sum_le (p := fun o => o.elim 0 a) nonneg (by simp) (by simp)

/-- The linear form of `x`, scaled to a standard normal variable `ξ` under `ν_r` (`0` for `x = 0`). -/
private noncomputable def stdInner (r : ℝ) (x u : V) : ℝ := ⟪(√(2 * π) / (r * ‖x‖)) • x, u⟫_ℝ

variable [BorelSpace V]

/-- `E e^(ξ²/4) = √2` for a standard normal variable, and `1 ≤ √2` for `x = 0`. -/
private theorem integral_exp_stdInner {r : ℝ} (hr : 0 < r) (x : V) :
    Integrable (fun u => exp (1 / 4 * stdInner r x u ^ 2)) (gaussianMeasure V r) ∧
      ∫ u, exp (1 / 4 * stdInner r x u ^ 2) ∂gaussianMeasure V r ≤ √2 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [stdInner]
  have law : (gaussianMeasure V r).map (stdInner r x) = gaussianMeasure ℝ √(2 * π) := by
    rw [gaussianMeasure_real]
    refine (gaussianMeasure_map_inner ..).trans (congrArg _ ?_)
    rw [norm_smul, norm_of_nonneg (by positivity)]
    field
  have half : 1 / 4 * √(2 * π) ^ 2 = π / 2 := by
    rw [sq_sqrt (by positivity)]
    ring
  obtain ⟨int, value⟩ := integral_exp_norm_sq_gaussianMeasure (F := ℝ) (s := √(2 * π)) (by positivity) (a := 1 / 4)
    (by linarith [pi_pos])
  have meas : Measurable (stdInner r x) := by
    unfold stdInner
    fun_prop
  simp only [← law, norm_eq_abs, sq_abs] at int value
  refine ⟨int.comp_measurable meas, le_of_eq ?_⟩
  rw [← integral_map meas.aemeasurable (f := fun t => exp (1 / 4 * t ^ 2)) (by fun_prop), value, half,
    show 1 - π / 2 / π = 2⁻¹ by field, sqrt_inv, inv_inv, Module.finrank_self, pow_one]

/-- By Jensen's inequality, `E exp (∑ p_i ξ_i² / 4) ≤ √2` for weights of sum at most 1. -/
private theorem integral_exp_sum {r : ℝ} (hr : 0 < r) {p : Fin m → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i ≤ 1)
    (x : Fin m → V) : Integrable (fun u => exp (∑ i, p i * (1 / 4 * stdInner r (x i) u ^ 2))) (gaussianMeasure V r) ∧
      ∫ u, exp (∑ i, p i * (1 / 4 * stdInner r (x i) u ^ 2)) ∂gaussianMeasure V r ≤ √2 := by
  have int_term (i) : Integrable (fun u => p i * exp (1 / 4 * stdInner r (x i) u ^ 2)) (gaussianMeasure V r) :=
    (integral_exp_stdInner hr (x i)).1.const_mul (p i)
  have int_sum : Integrable (fun u => ∑ i, p i * exp (1 / 4 * stdInner r (x i) u ^ 2)) (gaussianMeasure V r) :=
    integrable_finsetSum _ fun i _ => int_term i
  have int_bound := (integrable_const (1 - ∑ i, p i)).fun_add int_sum
  have jensen (u) := exp_sum_le h0 h1 fun i => 1 / 4 * stdInner r (x i) u ^ 2
  have int : Integrable (fun u => exp (∑ i, p i * (1 / 4 * stdInner r (x i) u ^ 2))) (gaussianMeasure V r) := by
    refine int_bound.mono' ?_ (.of_forall fun u => (abs_of_pos (exp_pos _)).trans_le (jensen u))
    unfold stdInner
    fun_prop
  refine ⟨int, (integral_mono int int_bound jensen).trans ?_⟩
  rw [integral_add (integrable_const _) int_sum, integral_finsetSum _ fun i _ => int_term i]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  calc _ ≤ 1 - ∑ i, p i + ∑ i, p i * √2 := by
        gcongr with i
        · exact h0 i
        · exact (integral_exp_stdInner hr (x i)).2
    _ ≤ √2 := by
        rw [← Finset.sum_mul]
        nlinarith [one_lt_sqrt_two]

/-- The probability that the first inequality of (10.2) fails, by Markov's inequality. -/
private theorem extra_fails (hθ : 0 < θ) (hf : IsAcceptanceFunction f) (hJ : FineJ J θ m) :
    (gaussianMeasure V (1 / (2 * J))).real
      {u | 1 / 4 * θ * (1 / (2 * J)) < ‖extraVec true J f ζ u - rowMap (fun i => grd f (ζ i)) u‖} < 8.3e-5 := by
  have each (i) := extrapolate_gauss (measurable_tilt hf (ζ i)) (abs_tilt_le hf _) hJ.one_le
  let err (u : V) : ℝ := ‖extraVec true J f ζ u - rowMap (fun i => grd f (ζ i)) u‖
  have int : Integrable (fun u => err u ^ 2) (gaussianMeasure V (1 / (2 * J))) := by
    simpa only [err, normSq_extra] using integrable_finsetSum _ fun i _ => (each i).1
  have mean : ∫ u, err u ^ 2 ∂gaussianMeasure V (1 / (2 * J)) ≤ m * (1 / (2 * π) * epsJ J / (2 * J)) ^ 2 := by
    simp only [err, normSq_extra]
    rw [integral_finsetSum _ fun i _ => (each i).1]
    simpa using Finset.sum_le_card_nsmul .univ _ _ fun i _ => (each i).2
  have markov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _) int
    ((1 / 4 * θ * (1 / (2 * J))) ^ 2)
  calc _ ≤ (gaussianMeasure V (1 / (2 * J))).real {u | (1 / 4 * θ * (1 / (2 * J))) ^ 2 ≤ err u ^ 2} :=
        measureReal_mono fun u hu => pow_le_pow_left₀ (by positivity) (le_of_lt hu) 2
    _ ≤ m * (1 / (2 * π) * epsJ J / (2 * J)) ^ 2 / (1 / 4 * θ * (1 / (2 * J))) ^ 2 :=
        (le_div_iff₀' (by positivity)).2 (markov.trans mean)
    _ = 16 * m * (1 / (2 * π)) ^ 2 * epsJ J ^ 2 / θ ^ 2 := by field
    _ = 16 * (1 / (2 * π)) ^ 2 * (√m * epsJ J) ^ 2 / θ ^ 2 := by rw [mul_pow √m, sq_sqrt m.cast_nonneg]; ring
    _ ≤ 16 * (1 / (2 * π)) ^ 2 * (θ / 70) ^ 2 / θ ^ 2 := by grw [hJ.sqrt_mul_le]
    _ = 16 / (140 * π) ^ 2 := by field
    _ < _ := by interval

/-- The probability that the second inequality of (10.2) fails, by Jensen's and Markov's inequalities. -/
private theorem IsSystem.rows_fails (h : IsSystem f θ ζ g) (hθ : 0 < θ) {r : ℝ} (hr : 0 < r) :
    (gaussianMeasure V r).real {u | 1 / 4 * θ * r < ‖(rowMap (fun i => grd f (ζ i)) - rowMap g) u‖} ≤
      √2 * exp (-(5000 * π)) := by
  let x (i : Fin m) : V := grd f (ζ i) - g i
  let p (i : Fin m) : ℝ := (400 * ‖x i‖ / θ) ^ 2
  have weights : ∑ i, p i ≤ 1 :=
    calc _ = (400 / θ) ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (400 / θ) ^ 2 * (θ / 400) ^ 2 := mul_le_mul_of_nonneg_left h.sum_le (sq_nonneg _)
      _ = 1 := by field
  obtain ⟨int, moment⟩ := integral_exp_sum hr (p := p) (fun i => sq_nonneg _) weights x
  have markov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => (exp_pos _).le) int (exp (5000 * π))
  have squares (u) : ‖(rowMap (fun i => grd f (ζ i)) - rowMap g) u‖ ^ 2 =
      r ^ 2 / (2 * π) * ∑ i, ‖x i‖ ^ 2 * stdInner r (x i) u ^ 2 := by
    rw [normSq_rows, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪x i, u⟫_ℝ ^ 2 = _
    obtain hx | hx := eq_or_ne (x i) 0
    · simp [hx]
    have ne : ‖x i‖ ≠ 0 := norm_ne_zero_iff.2 hx
    simp only [stdInner, real_inner_smul_left, mul_pow, div_pow, sq_sqrt two_pi_pos.le]
    field
  have exponent (u) : ∑ i, p i * (1 / 4 * stdInner r (x i) u ^ 2) =
      (200 / θ) ^ 2 * ∑ i, ‖x i‖ ^ 2 * stdInner r (x i) u ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀' (exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun u hu => ?_) (exp_pos _).le) (markov.trans moment)
  refine exp_le_exp.2 ?_
  calc 5000 * π = (200 / θ) ^ 2 * (2 * π / r ^ 2 * (1 / 4 * θ * r) ^ 2) := by field
    _ ≤ (200 / θ) ^ 2 * (2 * π / r ^ 2 * ‖(rowMap (fun i => grd f (ζ i)) - rowMap g) u‖ ^ 2) := by
        gcongr
        exact le_of_lt hu
    _ = _ := by
        rw [squares, exponent]
        field

/-- PAPER. P03 Lemma 10.1, part (b); periodicity is not needed. `GoodErr` is (10.2). -/
theorem IsSystem.ls_gauss (h : IsSystem f θ ζ g) (hθ : 0 < θ) (hf : IsAcceptanceFunction f) (hJ : FineJ J θ m) :
    (gaussianMeasure V (1 / (2 * J))).real {u | ¬GoodErr J θ f ζ g u} ≤ 8.4e-5 := by
  have small : √2 * exp (-(5000 * π)) ≤ 1e-6 := by interval
  rw [← Set.compl_ofPred, setOf_goodErr, Set.compl_inter]
  simp only [Set.compl_ofPred, not_le]
  grw [measureReal_union_le, extra_fails hθ hf hJ, h.rows_fails hθ (by positivity), small]
  norm_num

/-- PAPER. P03 Lemma 10.1, part (c); periodicity is not needed. -/
theorem IsSystem.ls_worst (h : IsSystem f θ ζ g) (hθ : 0 < θ) (hf : IsAcceptanceFunction f) (hJ : FineJ J θ m) {u : V}
    (hu : ‖u‖ ≤ 1 / (2 * J)) :
    ‖extraVec false J f ζ u - rowMap (fun i => grd f (ζ i)) u‖ ≤ 1 / 8 * θ * (1 / (2 * J)) ∧
      ‖(rowMap (fun i => grd f (ζ i)) - rowMap g) u‖ ≤ 1 / 8 * θ * (1 / (2 * J)) := by
  have J_pos : (0 : ℝ) < J := Nat.cast_pos.2 hJ.one_le
  have exponent : 4 * π * J ^ 2 * ‖u‖ ^ 2 ≤ π :=
    calc _ ≤ 4 * π * J ^ 2 * (1 / (2 * J)) ^ 2 := by gcongr
      _ = π := by field
  have entry (i) : |extra false J (tilt f (ζ i)) u - ⟪grad1 (tilt f (ζ i)), u⟫_ℝ| ≤
      exp π * (1 / (2 * π)) * epsJ J / (2 * J) := by
    grw [extrapolate_worst (measurable_tilt hf (ζ i)) (abs_tilt_le hf _) hJ.one_le, exponent]
  have numbers : exp π / (140 * π) < 1 / 8 := by interval
  constructor
  · refine le_of_lt ?_
    calc _ ≤ √m * (exp π * (1 / (2 * π)) * epsJ J / (2 * J)) := by
          refine le_of_sq_le_sq ?_ (by positivity)
          rw [normSq_extra, mul_pow, sq_sqrt m.cast_nonneg]
          simpa using Finset.sum_le_card_nsmul .univ _ _ fun i _ =>
            sq_le_sq' (abs_le.1 (entry i)).1 (abs_le.1 (entry i)).2
      _ = exp π / (2 * π) * (√m * epsJ J) * (1 / (2 * J)) := by ring
      _ ≤ exp π / (2 * π) * (θ / 70) * (1 / (2 * J)) := by grw [hJ.sqrt_mul_le]
      _ = exp π / (140 * π) * θ * (1 / (2 * J)) := by ring
      _ < _ := by gcongr
  · calc _ ≤ θ / 400 * (1 / (2 * J)) := by
          refine le_of_sq_le_sq ?_ (by positivity)
          have each (i) : ⟪grd f (ζ i) - g i, u⟫_ℝ ^ 2 ≤ ‖grd f (ζ i) - g i‖ ^ 2 * ‖u‖ ^ 2 := by
            grw [← sq_abs, ← mul_pow, abs_real_inner_le_norm]
          grw [normSq_rows, Finset.sum_le_sum fun i _ => each i, ← Finset.sum_mul, h.sum_le, hu, mul_pow]
      _ ≤ _ := by
          gcongr
          linarith

/-- PAPER. P03 Lemma 10.1 as printed, in the setting of Section 10; `r = 1 / 2J`. -/
theorem Gradients.leastSquares {M : Submodule ℤ V} (h : Gradients M f θ ζ g J) :
    let G := rowMap fun i => grd f (ζ i)
    (∀ u Y Y', ‖pinv g Y' - u‖ ≤ 4 / (3 * θ) * (‖Y' - Y‖ + ‖Y - G u‖ + ‖(G - rowMap g) u‖)) ∧
      (gaussianMeasure V (1 / (2 * J))).real {u | ¬GoodErr J θ f ζ g u} ≤ 8.4e-5 ∧
      ∀ u, ‖u‖ ≤ 1 / (2 * J) → ‖extraVec false J f ζ u - G u‖ ≤ 1 / 8 * θ * (1 / (2 * J)) ∧
        ‖(G - rowMap g) u‖ ≤ 1 / 8 * θ * (1 / (2 * J)) :=
  ⟨h.system.ls h.pos, h.system.ls_gauss h.pos h.accept.toIsAcceptanceFunction h.fine,
    fun _ => h.system.ls_worst h.pos h.accept.toIsAcceptanceFunction h.fine⟩

end

/-! ## Theorem 10.3 and Corollary 10.4 -/

open Module Alg

variable [MeasurableSpace V] [BorelSpace V] {Λ M : Submodule ℤ V} {l u : V}

section
variable {K T Y : Type} [Field K] [AddCommGroup T] [Module K T] [Enc T] {P : Y → T} {t : T}

private theorem range_split {u v : List ℕ} {x : ℕ} (e : List.range N = u ++ x :: v) : u = List.range x ∧ x < N := by
  obtain ⟨rfl, lt⟩ := List.range_eq_append_cons e
  exact ⟨by simpa [List.take_range, lt.le] using (congrArg (List.take u.length) e).symm, lt⟩

/-- The estimates are asked at `t` in step 1 and at `2^i (t - z_i)`, `i < N`, in step 2. -/
theorem refine_asks {ans : AllowedAnswers (decSig T Y)} : (refine K P N t).Asks ans fun q => q.1.elim (q.2 = t) fun i =>
    i < N ∧ ∃ z, (refine K P i t).Out ans z ∧ q.2 = (2 ^ i : K) • (t - z) := by
  let step (i : ℕ) (z : T) : Alg (decSig T Y) T :=
    (Alg.step [10, 2, 2, 1] ((2 ^ i : K) • (t - z))).bind fun target =>
      (ask (S := decSig T Y) (some i, target)).bind fun y => .step [10, 2, 2] (z + ((2 ^ i)⁻¹ : K) • P y)
  refine .bind (.ask (S := decSig T Y) rfl) fun y hy => .step_bind (.forEach (f := step)
    (fun u s => ∀ v a, (forEach v s step).Out ans a → (forEach (u ++ v) (P y) step).Out ans a) (fun _ _ h => h) ?_ ?_)
  · intro u x v s _ reached s' out w a rest
    rw [List.append_assoc]
    exact reached (x :: w) a (.more ⟨s', out, rfl⟩ rest)
  · intro u x v s e reached
    obtain ⟨rfl, lt⟩ := range_split e
    have out : (refine K P x t).Out ans s := ⟨y, hy, out_step_bind.2 (by simpa using reached [] s (.stop rfl))⟩
    exact .step_bind (.bind (.ask (S := decSig T Y) ⟨lt, s, out, rfl⟩) fun _ _ => .step)

/-- There are `N + 1` estimates, and the loop is charged for its `N` rounds and its end. -/
theorem refine_events {ans : AllowedAnswers (decSig T Y)} (p τ : ENNReal) :
    (refine K P N t).wp ((Laws.on ans).fn fun _ => p) τ 0 ≤ (N + 1) * (p + τ) := by
  have call {q f x} (h : ∀ y, f y ≤ x) : (Laws.on ans).fn (fun _ => p) q f ≤ p + x := Laws.fn_le_const fun y _ => h y
  calc _ ≤ p + (τ + (List.range N).length * (τ + p)) :=
        call fun y => wp_forEach_le (Laws.good_top _ _) (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial)
          fun _ _ _ _ _ _ => le_of_le_of_eq (call fun _ => le_rfl) (add_zero p)
    _ = _ := by
        simp
        ring

end

omit [BorelSpace V] in
/-- The first estimate: `‖u - z_0‖ ≤ r`. -/
private theorem IsSystem.first_le (h : IsSystem f θ ζ g) (hθ : 0 < θ) (hu : GoodErr J θ f ζ g u) {y : Vec (Fin m)}
    (hy : ‖y - extraVec true J f ζ u‖ ≤ 1 / 8 * θ * (1 / (2 * J))) : ‖pinv g y - u‖ ≤ 1 / (2 * J) :=
  calc _ ≤ 4 / (3 * θ) * (3 / 4 * θ * (1 / (2 * J))) := by
        grw [h.ls hθ u (extraVec true J f ζ u), hy, hu.extra, hu.rows]
        gcongr
        linarith [show 0 ≤ θ * (1 / (2 * J)) by positivity]
    _ = _ := by field

/-- A later estimate halves the bound: `‖Ĝ⁺ Ŷ - u_i‖ ≤ r / 2` if `‖u_i‖ ≤ r`. -/
private theorem IsSystem.halve (h : IsSystem f θ ζ g) (hθ : 0 < θ) (hf : IsAcceptanceFunction f) (hJ : FineJ J θ m)
    (hu : ‖u‖ ≤ 1 / (2 * J)) {y : Vec (Fin m)} (hy : ‖y - extraVec false J f ζ u‖ ≤ 1 / 8 * θ * (1 / (2 * J))) :
    ‖pinv g y - u‖ ≤ 2⁻¹ * (1 / (2 * J)) := by
  obtain ⟨extra, rows⟩ := h.ls_worst hθ hf hJ hu
  calc _ ≤ 4 / (3 * θ) * (3 / 8 * θ * (1 / (2 * J))) := by
        grw [h.ls hθ u (extraVec false J f ζ u), hy, extra, rows]
        exact le_of_eq (by ring)
    _ = _ := by field

/-- An estimate is accurate if it is within `θ r / 8` of the vector that it estimates. -/
@[expose] def accurateDecoding (J : ℕ) (θ : ℝ) (f : V → ℝ) (ζ : Fin m → V) : AllowedAnswers (decSig V (Vec (Fin m))) :=
  fun q y =>
  ‖y - extraVec q.1.isNone J f ζ q.2‖ ≤ 1 / 8 * θ * (1 / (2 * J))

/-- The induction of the proof of Theorem 10.3; `w` is the error vector `u_i = 2^i (u - z_i)`. -/
private theorem refine_sure [Enc V] (h : IsSystem f θ ζ g) (hθ : 0 < θ) (hf : IsAcceptOn Λ f) (hJ : FineJ J θ m)
    (hl : l ∈ Λ) (hu : GoodErr J θ f ζ g u) :
    (refine ℝ (pinv g) N (l + u)).Sure (accurateDecoding J θ f ζ) fun z => ‖u - z‖ ≤ (2 ^ N)⁻¹ * (1 / (2 * J)) := by
  refine .bind (P := fun y => ‖u - pinv g y‖ ≤ (2 ^ 0)⁻¹ * (1 / (2 * J))) (fun y hy => ?_) fun y hy =>
    .step_bind ((Sure.forEach (fun v z => ‖u - z‖ ≤ (2 ^ v.length)⁻¹ * (1 / (2 * J))) hy ?_).mono (by simp))
  · have accurate : ‖y - extraVec true J f ζ u‖ ≤ 1 / 8 * θ * (1 / (2 * J)) := by
      rw [← periodic_extraVec hf.per _ _ l hl, add_comm u]
      exact hy
    simpa only [pow_zero, inv_one, one_mul, norm_sub_rev u] using h.first_le hθ hu accurate
  · rintro v i _ z e hz _ round
    obtain ⟨y, hy, o⟩ := out_step_bind.1 round
    obtain rfl := Alg.out_step.1 o
    obtain ⟨rfl, -⟩ := range_split e
    have pow_pos : (0 : ℝ) < 2 ^ i := by positivity
    set w := (2 ^ i : ℝ) • (u - z) with hw
    have short : ‖w‖ ≤ 1 / (2 * J) := by
      rwa [hw, norm_smul, Real.norm_of_nonneg pow_pos.le, ← le_inv_mul_iff₀ pow_pos, ← List.length_range (n := i)]
    have error : (2 ^ i : ℝ) • (l + u - z) - w ∈ Λ := by
      have multiple := zsmul_sub_mem (t := l + u - z) (u := u - z) (by simpa using hl) (2 ^ i)
      simpa only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_ofNat] using multiple
    have accurate : ‖y - extraVec false J f ζ w‖ ≤ 1 / 8 * θ * (1 / (2 * J)) := by
      rw [← periodic_extraVec hf.per _ _ _ error, add_sub_cancel]
      exact hy
    have next : (2 ^ (i + 1) : ℝ) • (u - (z + ((2 ^ i)⁻¹ : ℝ) • pinv g y)) = (2 : ℝ) • (w - pinv g y) := by
      rw [hw]
      match_scalars <;> field
    have next_short : ‖(2 : ℝ) • (w - pinv g y)‖ ≤ 1 / (2 * J) := by
      rw [norm_smul, Real.norm_two, norm_sub_rev]
      linarith [h.halve hθ hf.toIsAcceptanceFunction hJ short accurate]
    rwa [List.length_append, List.length_range, List.length_singleton, le_inv_mul_iff₀ (by positivity),
      ← Real.norm_of_nonneg (r := 2 ^ (i + 1)) (by positivity), ← norm_smul, next]

/-- The exact vectors `Y^g` and `Y^w` as estimates. -/
private def exactAns (J : ℕ) (f : V → ℝ) (ζ : Fin m → V) : AllowedAnswers (decSig V (Vec (Fin m))) := fun q y =>
  y = extraVec q.1.isNone J f ζ q.2

omit [BorelSpace V] in
private theorem exactAns_le (hθ : 0 < θ) (q y) (e : exactAns J f ζ q y) : accurateDecoding J θ f ζ q y := by
  rw [accurateDecoding, e, sub_self, norm_zero]
  positivity

omit [BorelSpace V] in
/-- Algorithm 10.2 with the exact vectors has an output. -/
private theorem exists_out_exact [Enc V] (c : Fin k → V) (t : V) :
    ∃ x, (decode ℝ (pinv g) N t (roundInner c)).Out (exactAns J f ζ) x := by
  obtain ⟨z, run⟩ := exists_out_on one_ne_zero (t := refine ℝ (pinv g) N t) (ans := exactAns J f ζ)
    (fun q _ => ⟨_, rfl⟩) (ne_top_of_le_ne_top (by finiteness) (refine_events (K := ℝ) 1 1))
  exact ⟨_, z, run, out_step.2 rfl⟩

/-- PAPER. P03 Theorem 10.3; `r = 1 / 2J`. There are runs with accurate estimates. -/
theorem exactDecoding [Enc V] {M : Submodule ℤ V} {c : Fin k → V} (hc : IsBasis c M) (h : Gradients M f θ ζ g J)
    (hN : ∀ j, (2 ^ N)⁻¹ * (1 / (2 * J)) * ‖c j‖ ≤ 1 / 4) :
    let accurate : AllowedAnswers (decSig V (Vec (Fin m))) := fun q y =>
      ‖y - extraVec q.1.isNone J f ζ q.2‖ ≤ 1 / 8 * θ * (1 / (2 * J))
    (∀ l ∈ dual M, ∀ u, GoodErr J θ f ζ g u →
      let returns := (decode ℝ (pinv g) N (l + u) (roundInner c)).Out accurate
      (∀ z, (refine ℝ (pinv g) N (l + u)).Out accurate z → ∀ j, |⟪c j, l + u - z⟫_ℝ - ⟪c j, l⟫_ℝ| ≤ 1 / 4) ∧
        (∃ x, returns x) ∧ ∀ x, returns x → ∀ j, x j = ⟪c j, l⟫_ℝ) ∧
    (gaussianMeasure V (1 / (2 * J))).real {u | ¬GoodErr J θ f ζ g u} ≤ 8.4e-5 := by
  intro accurate
  refine ⟨fun l hl u hu => ?_, h.leastSquares.2.1⟩
  have near : (refine ℝ (pinv g) N (l + u)).Sure accurate fun z => ∀ j, |⟪c j, l + u - z⟫_ℝ - ⟪c j, l⟫_ℝ| ≤ 1 / 4 :=
    (refine_sure h.system h.pos h.accept h.fine hl hu).mono fun z short j => by
      rw [← inner_sub_right, add_sub_assoc, add_sub_cancel_left]
      grw [abs_real_inner_le_norm, short, mul_comm, hN j]
  obtain ⟨x, exact⟩ := exists_out_exact (N := N) (g := g) (J := J) (f := f) (ζ := ζ) c (l + u)
  refine ⟨near, ⟨x, exact.mono (exactAns_le h.pos)⟩, near.bind fun z hz => .step fun j => ?_⟩
  obtain ⟨n, integer⟩ := (mem_dual.1 hl).2 (c j) (hc.mem j)
  obtain ⟨lower, upper⟩ := abs_le.1 (hz j)
  rw [real_inner_comm l, integer] at lower upper ⊢
  rw [roundInner, Int.cast_inj, round_eq_iff]
  constructor <;> linarith

/-- The output with the exact vectors determines `λ`, by Theorem 10.3; so the translates of the set of the good error
vectors by the dual lattice are pairwise disjoint. -/
private theorem eq_of_goodErr (h : Gradients M f θ ζ g J) {l' u' : V} (hl : l ∈ dual M) (hl' : l' ∈ dual M)
    (hu : GoodErr J θ f ζ g u) (hu' : GoodErr J θ f ζ g u') (e : l' + u' = l + u) : l = l' := by
  obtain ⟨c, hc⟩ := exists_isBasis h.spans.isLattice
  obtain ⟨N, large⟩ := pow_unbounded_of_one_lt (4 * (1 / (2 * J) * ∑ j, ‖c j‖)) (one_lt_two (α := ℝ))
  have hN (j) : (2 ^ N)⁻¹ * (1 / (2 * J)) * ‖c j‖ ≤ (1 / 4 : ℝ) := by
    rw [mul_assoc, inv_mul_le_iff₀ (by positivity)]
    grw [Finset.single_le_sum (f := fun j => ‖c j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)]
    linarith
  let _ := Enc.unread V
  obtain ⟨x, exact⟩ := exists_out_exact (N := N) (g := g) (J := J) (f := f) (ζ := ζ) c (l + u)
  have determined {l u : V} (hl : l ∈ dual M) (hu : GoodErr J θ f ζ g u)
      (exact : (decode ℝ (pinv g) N (l + u) (roundInner c)).Out (exactAns J f ζ) x) (j) : (x j : ℝ) = ⟪c j, l⟫_ℝ :=
    ((exactDecoding hc h hN).1 l hl u hu).2.2 x (exact.mono (exactAns_le h.pos)) j
  have same (j) : ⟪c j, l⟫_ℝ = ⟪c j, l'⟫_ℝ := by rw [← determined hl hu exact, ← determined hl' hu' (e ▸ exact)]
  refine ext_inner_left ℝ fun x => ?_
  have spanned : x ∈ Submodule.span ℝ (Set.range c) := hc.linearSpan_eq.le (h.spans.top.ge Submodule.mem_top)
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 spanned
  simp only [sum_inner, real_inner_smul_left, same]

/-- The Cauchy-Schwarz step: `ν_r(S)² ≤ vol(S) 2^(-k/2) r^(-k)`. -/
private theorem sq_gaussianMeasure_le {r : ℝ} (hr : 0 < r) {S : Set V} (hS : MeasurableSet S) (fin : volume S ≠ ⊤) :
    (gaussianMeasure V r).real S ^ 2 ≤ volume.real S * (√2 * r)⁻¹ ^ finrank ℝ V := by
  let ϖ (x : V) : ℝ := gaussianWeight r x / r ^ finrank ℝ V
  have square (x) : ϖ x ^ 2 = gaussianWeight (r / √2) x / (r ^ finrank ℝ V) ^ 2 := by
    rw [div_pow, gaussianWeight, gaussianWeight, ← Real.exp_nat_mul, div_pow, Real.sq_sqrt zero_le_two]
    congr 2
    push_cast
    field
  have int : Integrable fun x => ϖ x ^ 2 := funext square ▸ (integrable_gaussianWeight (by positivity)).div_const _
  have total : ∫ x, ϖ x ^ 2 = (√2 * r)⁻¹ ^ finrank ℝ V := by
    simp only [square]
    rw [integral_div, integral_gaussianWeight (by positivity), ← pow_mul, mul_comm _ 2, pow_mul, ← div_pow]
    congr 1
    field
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 fin
  have mem : MemLp ϖ 2 (volume.restrict S) := (memLp_two_iff_integrable_sq (by fun_prop)).2 int.integrableOn
  calc _ = (∫ x in S, ϖ x) ^ 2 := by rw [gaussianMeasure_real_apply hr hS]
    _ ≤ volume.real S * ∫ x in S, ϖ x ^ 2 := by simpa using sq_integral_mul_le (memLp_const 1) mem
    _ ≤ volume.real S * ∫ x, ϖ x ^ 2 := by
        gcongr ?_ * ?_
        exact setIntegral_le_integral int (.of_forall fun _ => sq_nonneg _)
    _ = _ := by rw [total]

/-- `(1 - ε₀)² ≤ det Λ · 2^(-k/2) r^(-k)`. -/
private theorem le_covol_dual (h : Gradients M f θ ζ g J) :
    (1 - 8.4e-5) ^ 2 ≤ covolume (dual M) * (√2 * (1 / (2 * J)))⁻¹ ^ finrank ℝ V := by
  obtain ⟨_, _⟩ := h.spans.dual.isZLattice
  have J_pos : 0 < J := h.fine.one_le
  have meas : MeasurableSet {u | GoodErr J θ f ζ g u} :=
    (isClosed_goodErr h.accept.toIsAcceptanceFunction).measurableSet
  have likely : 1 - 8.4e-5 ≤ (gaussianMeasure V (1 / (2 * J))).real {u | GoodErr J θ f ζ g u} := by
    have unlikely : (gaussianMeasure V (1 / (2 * J))).real {u | GoodErr J θ f ζ g u}ᶜ ≤ 8.4e-5 := h.leastSquares.2.1
    linarith [probReal_compl_eq_one_sub (μ := gaussianMeasure V (1 / (2 * J))) meas]
  have small : volume {u | GoodErr J θ f ζ g u} ≤ .ofReal (covolume (dual M)) :=
    volume_le_covol meas fun u hu l hl hu' => eq_of_goodErr h hl (zero_mem _) hu hu' (zero_add _)
  grw [likely, sq_gaussianMeasure_le (by positivity) meas (ne_top_of_le_ne_top ENNReal.ofReal_ne_top small),
    measureReal_def, ENNReal.toReal_le_of_le_ofReal h.spans.dual.isLattice.covol_pos.le small]

/-- PAPER. P03 Corollary 10.4. -/
theorem covol_le_of_system (hk : 1 ≤ finrank ℝ V) (hM : IsFullRankLattice M) (h : IsSystem f θ ζ g) (hθ : 0 < θ)
    (hf : IsAcceptOn (dual M) f) (hJ : FineJ J θ m) :
    covolume M ≤ 1.0002 * (√2 * J) ^ finrank ℝ V ∧ ∀ σ : ℝ, 2 * J ≤ σ → (cosetLaw M σ 0).real 0 ≤ 0.7073 := by
  have J_pos : (0 : ℝ) < J := Nat.cast_pos.2 hJ.one_le
  have covol_pos : 0 < covolume M := hM.isLattice.covol_pos
  have covol_dual : covolume (dual M) * covolume M = 1 := hM.isLattice.covol_dual
  have key := le_covol_dual ⟨hk, hM, hf, hθ, h, hJ⟩
  have dual_pos : 0 < covolume (dual M) := hM.dual.isLattice.covol_pos
  have constant : ((1 - 8.4e-5) ^ 2 : ℝ)⁻¹ ≤ 1.0002 := by norm_num
  have width : (√2 * (1 / (2 * J)) : ℝ)⁻¹ = √2 * J := by
    field_simp
    simp
  rw [width] at key
  refine ⟨?_, fun σ hσ => ?_⟩
  · calc covolume M = (covolume (dual M))⁻¹ := eq_inv_of_mul_eq_one_right covol_dual
      _ ≤ ((1 - 8.4e-5) ^ 2)⁻¹ * (√2 * J) ^ finrank ℝ V := by
          rwa [le_inv_mul_iff₀ (by norm_num), mul_inv_le_iff₀' dual_pos]
      _ ≤ _ := by grw [constant]
  have σ_pos : 0 < σ := by linarith
  have poisson : (1 - 8.4e-5) ^ 2 * √2 ^ finrank ℝ V * (σ * (1 / (2 * J))) ^ finrank ℝ V ≤ gaussianMass σ (M : Set V) :=
    calc _ ≤ covolume (dual M) * (√2 * J) ^ finrank ℝ V * √2 ^ finrank ℝ V * (σ * (1 / (2 * J))) ^ finrank ℝ V := by
          grw [key]
      _ = σ ^ finrank ℝ V * covolume (dual M) := by
          rw [mul_assoc, mul_assoc, ← mul_pow, ← mul_pow, mul_comm]
          congr 2
          field_simp
          simp
      _ = σ ^ latticeRank M / covolume M := by rw [hM.rk_eq, eq_div_iff covol_pos.ne', mul_assoc, covol_dual, mul_one]
      _ ≤ _ := (rhoSet_mul_le hM.isLattice σ_pos le_rfl).1
  have wide : 1 ≤ σ * (1 / (2 * J)) := by rwa [mul_one_div, one_le_div (by positivity)]
  have rank : √2 ≤ √2 ^ finrank ℝ V := le_self_pow₀ Real.one_lt_sqrt_two.le (by omega)
  have mass : (cosetLaw M σ 0).real 0 = 1 / gaussianMass σ (M : Set V) := by
    have fiber : (fun y : M => (y : V) + 0) ⁻¹' {0} = {0} := by
      ext
      simp
    rw [cosetLaw, ← PMF.pr_singleton, PMF.pr_map, fiber, PMF.pr_singleton, latticeGaussian_real hM.isLattice σ_pos]
    simp [gaussianWeight_zero, rhoCoset_zero]
  calc _ = 1 / gaussianMass σ (M : Set V) := mass
    _ ≤ 1 / ((1 - 8.4e-5) ^ 2 * √2 * 1) := by grw [← poisson, ← rank, ← one_le_pow₀ wide]
    _ ≤ _ := by interval

end QL.P03

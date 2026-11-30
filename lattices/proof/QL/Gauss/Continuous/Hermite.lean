/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Probability.Distributions.Gaussian.Fernique
import QL.Gauss.Continuous.Stein
import QL.Prob.Measure.Moments
public import QL.Gauss.Weight.Mild
import QL.Comb.Sums
import QL.Num.Special.Exp
import QL.Num.Field.Inequality

/-! # The Hermite basis of `L²` of a Gaussian measure, and Mehler's formula

[OD14, Propositions 11.33 and 11.37], for a centered Gaussian measure `μ` on a
Euclidean space and vectors `y_j` that span it and whose linear forms are independent and standard normal. -/

public section

namespace QL.Hermite

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace Nat

local notation "γ" => gaussianReal 0 1

/-! ## One variable: everything follows from Gaussian integration by parts, `E[x p(x)] = E[p'(x)]` -/

section
open Polynomial

/-- The Hermite polynomial `He_n` with real coefficients. -/
@[expose] noncomputable def He (n : ℕ) : ℝ[X] := (hermite n).map (Int.castRingHom ℝ)

/-- The normalized Hermite polynomial `h_n = He_n / √n!`. -/
@[expose] noncomputable def he (n : ℕ) (x : ℝ) : ℝ := (He n).eval x / √(n !)

@[simp] theorem He_zero : He 0 = 1 := by simp [He]

theorem He_succ (n : ℕ) : He (n + 1) = X * He n - derivative (He n) := by simp [He, hermite_succ]

theorem derivative_He_succ (n : ℕ) : derivative (He (n + 1)) = C ((n : ℝ) + 1) * He n := by
  induction n with
  | zero => simp [He_succ]
  | succ n ih =>
    rw [He_succ (n + 1), derivative_sub, derivative_mul, ih, derivative_C_mul, He_succ n]
    simp only [derivative_X, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
    ring

private theorem integrable_eval (p : ℝ[X]) : Integrable (fun x => p.eval x) γ :=
  Mild.integrable (by simp only [eval_eq_sum_range]; fun_prop) (by fun_prop)

/-- The mean of a polynomial under the standard normal distribution. -/
private noncomputable def E : ℝ[X] →ₗ[ℝ] ℝ := polyMean integrable_eval

private theorem E_apply (p : ℝ[X]) : E p = ∫ x, p.eval x ∂γ := rfl

private theorem E_C_mul (c : ℝ) (p : ℝ[X]) : E (C c * p) = c * E p := by rw [C_mul', map_smul, smul_eq_mul]

private theorem E_one : E 1 = 1 := by simp [E_apply]

private theorem E_X_mul (p : ℝ[X]) : E (X * p) = E (derivative p) := by
  simpa [E_apply] using stein_gaussianReal p.hasDerivAt (integrable_eval p) (integrable_eval _)
    ((integrable_eval (X * p)).congr (.of_forall fun x => by simp))

private theorem E_He_succ_mul (n : ℕ) (p : ℝ[X]) : E (He (n + 1) * p) = E (He n * derivative p) := by
  rw [He_succ, sub_mul, map_sub, mul_assoc, E_X_mul, derivative_mul, map_add]; ring

private theorem E_He_mul_He (n m : ℕ) : E (He n * He m) = if n = m then (n ! : ℝ) else 0 := by
  induction n generalizing m with
  | zero => cases m with
    | zero => simp [E_one]
    | succ m => rw [mul_comm, E_He_succ_mul]; simp
  | succ n ih => cases m with
    | zero => rw [E_He_succ_mul]; simp
    | succ m =>
      rw [E_He_succ_mul, derivative_He_succ, mul_left_comm, E_C_mul, ih]
      split_ifs <;> simp_all [Nat.factorial_succ]

private theorem E_He_comp {a s : ℝ} (has : a ^ 2 + s ^ 2 = 1) (v : ℝ) (n : ℕ) :
    E ((He n).comp (C (a * v) + C s * X)) = a ^ n * (He n).eval v := by
  induction n using Nat.twoStepInduction with
  | zero => simp [E_one]
  | one =>
    have := E_X_mul 1
    simp only [He_succ, He_zero, mul_one, derivative_one, sub_zero, X_comp, map_add, E_C_mul, map_zero] at this ⊢
    rw [this, ← mul_one (C _), E_C_mul, E_one]; simp
  | more n ih ih' =>
    rw [He_succ, sub_comp, mul_comp, X_comp, add_mul, mul_assoc, map_sub, map_add, E_C_mul, E_C_mul, E_X_mul,
      derivative_comp, derivative_He_succ, ih']
    simp only [derivative_add, derivative_C, derivative_C_mul, derivative_X, zero_add, mul_one, mul_comp, C_comp,
      E_C_mul, ih, eval_sub, eval_mul, eval_X, eval_C]
    linear_combination (n + 1) * a ^ n * eval v (He n) * has

@[simp] theorem he_zero (x : ℝ) : he 0 x = 1 := by simp [he]

@[simp] theorem he_one (x : ℝ) : he 1 x = x := by simp [he, He_succ]

@[fun_prop] theorem continuous_he (n : ℕ) : Continuous (he n) := by unfold he; fun_prop

theorem integrable_he_mul_he (n m : ℕ) : Integrable (fun x => he n x * he m x) γ := by
  simpa only [he, div_mul_div_comm, eval_mul] using (integrable_eval (He n * He m)).div_const _

/-- The three-term recurrence: `x h_n` is a combination of `h_(n+1)` and `h_(n-1)`. -/
theorem mul_he (n : ℕ) : ∃ a b : ℝ, ∀ x, x * he n x = a * he (n + 1) x + b * he (n - 1) x := by
  refine ⟨√((n + 1)!) / √(n !), n * √((n - 1)!) / √(n !), fun x => ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    simp only [he, He_succ (n + 1), derivative_He_succ, eval_sub, eval_mul, eval_X, eval_C, Nat.add_sub_cancel]
    field_simp
    push_cast
    ring

/-- The polynomials `h_n` are orthonormal. -/
theorem integral_he_mul_he (n m : ℕ) : ∫ x, he n x * he m x ∂γ = if n = m then 1 else 0 := by
  have := E_He_mul_He n m
  simp only [E_apply, eval_mul] at this
  simp only [he, div_mul_div_comm, integral_div, this]
  split_ifs with e
  · subst e; rw [mul_self_sqrt (by positivity), div_self (by positivity)]
  · simp

/-- Mehler's formula in one variable. -/
theorem integral_he_add {a s : ℝ} (has : a ^ 2 + s ^ 2 = 1) (v : ℝ) (n : ℕ) :
    ∫ z, he n (a * v + s * z) ∂γ = a ^ n * he n v := by
  have := E_He_comp has v n
  simp only [E_apply, eval_comp, eval_add, eval_mul, eval_C, eval_X] at this
  simp only [he, integral_div, this, mul_div_assoc]

end

/-! ## Several variables -/

open Submodule

variable {V : Type} {ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Fintype ι] {μ : Measure V} {y : ι → V} {f : V → ℝ}

/-- A function in `L²(μ)` that is orthogonal to all powers of linear forms is zero. -/
theorem ae_eq_zero_of_moments [FiniteDimensional ℝ V] [IsGaussian μ] (hf : MemLp f 2 μ)
    (h0 : ∀ t k, ∫ v, f v * ⟪v, t⟫_ℝ ^ k ∂μ = 0) : f =ᵐ[μ] 0 := by
  refine MeasureTheory.ae_eq_zero_of_fourier (hf.integrable one_le_two) fun t => ?_
  have series (v : V) : HasSum (fun n => |f v| * (|⟪v, t⟫_ℝ| ^ n / n !)) (|f v| * exp |⟪v, t⟫_ℝ|) :=
    (hasSum_pow_div_factorial _).mul_left _
  have dominated : Integrable (fun v => ∑' n, |f v| * (|⟪v, t⟫_ℝ| ^ n / n !)) μ := by
    have memLp_exp (t : V) : MemLp (fun v => exp ⟪v, t⟫_ℝ) 2 μ :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (((Mild.exp_inner t).pow 2).integrable (by fun_prop))
    simp only [fun v => (series v).tsum_eq]
    refine (hf.abs.integrable_mul ((memLp_exp t).add (memLp_exp (-t)))).mono' ?_ (ae_of_all _ fun v => ?_)
    · exact hf.aestronglyMeasurable.norm.mul (by fun_prop)
    · simp only [norm_mul, Real.norm_eq_abs, abs_abs, abs_exp, Pi.mul_apply, Pi.abs_apply, Pi.add_apply,
        inner_neg_right]
      grw [exp_abs_le]
  let term (n : ℕ) (v : V) := f v • ((⟪v, t⟫_ℝ * Complex.I) ^ n / n !)
  have expansion (v : V) : HasSum (term · v) (f v • Complex.exp (⟪v, t⟫_ℝ * Complex.I)) :=
    (Complex.hasSum_pow_div_factorial _).const_smul (f v)
  have vanish (n : ℕ) : ∫ v, term n v ∂μ = 0 := by
    have factor (v : V) : term n v = (f v * ⟪v, t⟫_ℝ ^ n) • (Complex.I ^ n / n !) := by
      simp [term, mul_pow, mul_assoc, mul_div_assoc]
    simp only [factor, integral_smul_const, h0, zero_smul]
  have termwise := hasSum_integral_of_dominated_convergence _ (fun n => hf.aestronglyMeasurable.smul (by fun_prop))
    (fun n => ae_of_all _ fun v => by simp) (ae_of_all _ fun v => (series v).summable) dominated
    (ae_of_all _ expansion)
  exact termwise.unique (hasSum_zero.congr_fun vanish)

/-- The linear forms `⟪y_j, ·⟫` are coordinates on `V`, independent and standard normal under the centered measure
`μ`. -/
structure StdCoords (μ : Measure V) (y : ι → V) : Prop where
  mean : μ[id] = 0
  top : span ℝ (Set.range y) = ⊤
  law : MeasurePreserving (fun v j => ⟪y j, v⟫_ℝ) μ (Measure.pi fun _ => γ)

/-- The normalized Hermite polynomial `h_𝐢` in the coordinates `⟪y_j, ·⟫`. -/
@[expose] noncomputable def heProd (y : ι → V) (i : ι → ℕ) (v : V) : ℝ := ∏ j, he (i j) ⟪y j, v⟫_ℝ

section
omit [MeasurableSpace V] [BorelSpace V]

@[fun_prop] theorem continuous_heProd (i : ι → ℕ) : Continuous (heProd y i) := by unfold heProd; fun_prop

private theorem heProd_update [DecidableEq ι] (i : ι → ℕ) (j : ι) (n : ℕ) (v : V) :
    heProd y (Function.update i j n) v = he n ⟪y j, v⟫_ℝ * ∏ k ∈ Finset.univ.erase j, he (i k) ⟪y k, v⟫_ℝ :=
  Finset.prod_apply_update (fun k n => he n ⟪y k, v⟫_ℝ) ..

theorem heProd_single [DecidableEq ι] (j : ι) (v : V) : heProd y (Pi.single j 1) v = ⟪y j, v⟫_ℝ := by
  simp [Pi.single, heProd_update]

private theorem pow_mem (top : span ℝ (Set.range y) = ⊤) (t : V) (k : ℕ) :
    (fun v => ⟪v, t⟫_ℝ ^ k) ∈ span ℝ (Set.range (heProd y)) := by
  classical
  let form : V →ₗ[ℝ] V → ℝ := .pi fun v => innerₗ V v
  have closed : map₂ (.mul ℝ _ ∘ₗ form) ⊤ (span ℝ (Set.range (heProd y))) ≤ span ℝ (Set.range (heProd y)) := by
    rw [← top, map₂_span_span, span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
    obtain ⟨a, b, recurrence⟩ := mul_he (i j)
    have shifted (n) : heProd y (Function.update i j n) ∈ span ℝ (Set.range (heProd y)) := subset_span ⟨_, rfl⟩
    refine Set.mem_of_eq_of_mem (funext fun v => ?_)
      (add_mem (smul_mem _ a (shifted (i j + 1))) (smul_mem _ b (shifted (i j - 1))))
    have split := heProd_update (y := y) i j (i j) v
    rw [Function.update_eq_self] at split
    simp [form, split, heProd_update, ← mul_assoc, real_inner_comm (y j), recurrence, add_mul]
  induction k with
  | zero => exact subset_span ⟨0, by ext; simp [heProd]⟩
  | succ k ih => simpa only [pow_succ'] using! closed (apply_mem_map₂ _ (mem_top (x := t)) ih)

end

/-- The indices of degree one. -/
theorem exists_eq_single [DecidableEq ι] {i : ι → ℕ} (hi : ∑ j, i j = 1) : ∃ j, Pi.single j 1 = i := by
  obtain ⟨j, e⟩ := (Finsupp.sum_eq_one_iff (Finsupp.equivFunOnFinite.symm i)).1 (by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]; exact hi)
  exact ⟨j, by simpa [Finsupp.single_eq_pi_single] using (congrArg DFunLike.coe e).symm⟩

namespace StdCoords

variable (hy : StdCoords μ y)
include hy

omit [BorelSpace V] in
private theorem integral_coords {g : ι → ℝ → ℝ} (hg : ∀ j, Continuous (g j)) :
    ∫ v, ∏ j, g j ⟪y j, v⟫_ℝ ∂μ = ∏ j, ∫ x, g j x ∂γ := by
  rw [← integral_fintype_prod_eq_prod, ← hy.law.map_eq,
    integral_map hy.law.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]

theorem memLp_heProd (i : ι → ℕ) : MemLp (heProd y i) 2 μ := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  simpa only [heProd, sq, ← Finset.prod_mul_distrib, Function.comp_def] using
    hy.law.integrable_comp_of_integrable (Integrable.fintype_prod fun j => integrable_he_mul_he (i j) (i j))

/-- The function `h_𝐢` as an element of `L²(μ)`. -/
@[expose] noncomputable def vec (i : ι → ℕ) : Lp ℝ 2 μ := (hy.memLp_heProd i).toLp _

theorem inner_vec (i : ι → ℕ) (g : Lp ℝ 2 μ) : ⟪hy.vec i, g⟫_ℝ = ∫ v, g v * heProd y i v ∂μ :=
  integral_congr_ae ((hy.memLp_heProd i).coeFn_toLp.mono fun v hv => by simp [vec, hv])

theorem inner_vec_toLp (i : ι → ℕ) (hf : MemLp f 2 μ) : ⟪hy.vec i, hf.toLp f⟫_ℝ = ∫ v, f v * heProd y i v ∂μ :=
  (hy.inner_vec i _).trans (integral_congr_ae (hf.coeFn_toLp.mono fun v hv => by simp [hv]))

theorem orthonormal : Orthonormal ℝ hy.vec := by
  refine orthonormal_iff_ite.2 fun i i' => ?_
  rw [vec.eq_1 hy i', inner_vec_toLp]
  simp only [heProd, ← Finset.prod_mul_distrib]
  rw [hy.integral_coords (g := fun j x => he (i' j) x * he (i j) x) (by fun_prop)]
  simp [integral_he_mul_he, Finset.prod_boole, funext_iff, eq_comm]

variable [FiniteDimensional ℝ V]

theorem orthogonal_eq_bot [IsGaussian μ] : (span ℝ (Set.range hy.vec))ᗮ = ⊥ := by
  refine eq_bot_iff.2 fun g hg => Lp.eq_zero_iff_ae_eq_zero.2 (ae_eq_zero_of_moments (Lp.memLp g) fun t k => ?_)
  suffices ∀ p ∈ span ℝ (Set.range (heProd y)), MemLp p 2 μ ∧ ∫ v, g v * p v ∂μ = 0 from (this _ (pow_mem hy.top t k)).2
  intro p hp
  induction hp using span_induction with
  | mem p hp => obtain ⟨i, rfl⟩ := hp; exact ⟨hy.memLp_heProd i, hy.inner_vec i g ▸ hg _ (subset_span ⟨i, rfl⟩)⟩
  | zero => simp
  | add p q _ _ h h' =>
    refine ⟨h.1.add h'.1, ?_⟩
    simp only [Pi.add_apply, mul_add]
    exact (integral_add ((Lp.memLp g).integrable_mul h.1) ((Lp.memLp g).integrable_mul h'.1)).trans
      ((congrArg₂ _ h.2 h'.2).trans (add_zero _))
  | smul c p _ h => exact ⟨h.1.const_smul c, by simp [mul_left_comm _ c, integral_const_mul, h.2]⟩

/-- [OD14, Proposition 11.33]: the functions `h_𝐢` form an orthonormal basis of `L²(μ)`. -/
@[expose] noncomputable def basis [IsGaussian μ] : HilbertBasis (ι → ℕ) ℝ (Lp ℝ 2 μ) :=
  .mkOfOrthogonalEqBot hy.orthonormal hy.orthogonal_eq_bot

@[simp] theorem coe_basis [IsGaussian μ] : ⇑hy.basis = hy.vec := HilbertBasis.coe_mkOfOrthogonalEqBot ..

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- [OD14, Proposition 11.37] (Mehler's formula): the noise operator multiplies `h_𝐢` by `a^|𝐢|`. -/
theorem integral_heProd_add {a s : ℝ} (has : a ^ 2 + s ^ 2 = 1) (i : ι → ℕ) (v : V) :
    ∫ z, heProd y i (a • v + s • z) ∂μ = a ^ (∑ j, i j) * heProd y i v := by
  simp only [heProd, inner_add_right, inner_smul_right]
  rw [hy.integral_coords (g := fun j x => he (i j) (a * ⟪y j, v⟫_ℝ + s * x)) (by fun_prop)]
  simp only [integral_he_add has, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Mehler's formula for the coefficients of a function in `L²(μ)`; the noise operator is self-adjoint. -/
theorem integral_noise_mul [IsGaussian μ] (hf : MemLp f 2 μ) {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 1) (i : ι → ℕ) :
    ∫ v, (∫ z, f (x • v + √(1 - x ^ 2) • z) ∂μ) * heProd y i v ∂μ = x ^ (∑ j, i j) * ∫ v, f v * heProd y i v ∂μ := by
  have rotate (θ : ℝ) : MeasurePreserving (ContinuousLinearMap.rotation θ) (μ.prod μ) (μ.prod μ) :=
    ⟨by fun_prop, IsGaussian.map_rotation_eq_self hy.mean θ⟩
  set s := √(1 - x ^ 2)
  have circle : x ^ 2 + s ^ 2 = 1 := by
    rw [sq_sqrt (one_sub_sq_nonneg (abs_le.2 ⟨h0, h1⟩))]
    ring
  let G (p : V × V) := f p.1 * heProd y i (x • p.1 + (-s) • p.2)
  have int : Integrable G (μ.prod μ) := by
    simpa [G, ContinuousLinearMap.rotation_apply, cos_arccos h0 h1, sin_arccos, Function.comp_def, Pi.mul_def] using
      (hf.comp_measurePreserving measurePreserving_fst).integrable_mul ((hy.memLp_heProd i).comp_measurePreserving
        (measurePreserving_fst.comp (rotate (-arccos x))))
  have rotated (p : V × V) :
      G (ContinuousLinearMap.rotation (arccos x) p) = f (x • p.1 + s • p.2) * heProd y i p.1 := by
    simp only [G, ContinuousLinearMap.rotation_apply, cos_arccos h0 h1, sin_arccos]
    congr 2
    linear_combination (norm := module) circle • p.1
  have int_rotated : Integrable (fun p : V × V => f (x • p.1 + s • p.2) * heProd y i p.1) (μ.prod μ) := by
    simpa only [Function.comp_def, rotated] using (rotate (arccos x)).integrable_comp_of_integrable int
  calc ∫ v, (∫ z, f (x • v + s • z) ∂μ) * heProd y i v ∂μ
      = ∫ p, G (ContinuousLinearMap.rotation (arccos x) p) ∂μ.prod μ := by
        simp only [rotated, integral_prod _ int_rotated, integral_mul_const]
    _ = ∫ p, G p ∂μ.prod μ := by
        rw [← integral_map (rotate _).aemeasurable ((rotate _).map_eq.symm ▸ int.1), (rotate _).map_eq]
    _ = _ := by
        simp only [integral_prod _ int, G, integral_const_mul, hy.integral_heProd_add (neg_sq s ▸ circle),
          mul_left_comm _ (x ^ _)]

end StdCoords

end QL.Hermite

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Lwe.Score
import QL.P02.Decoder.Ideal
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Paper 2, Section 20: sentences of the running text -/

public section

namespace QL.P02

open Euclid InnerProductSpace Real Submodule MeasureTheory Matrix

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Submodule ℤ F} {x u : F} {σ χ : ℝ}

/-- PAPER. P02 Section 20: the embedding lattice contains `(σ u, χ)`, whose norm is `(σ² ‖u‖² + χ²)^(1/2)`. -/
theorem mem_emb_of_mem (hx : x - u ∈ dual X) : (WithLp.toLp 2 (σ • u, χ) : Ext F) ∈ emb X σ χ x ∧
    ‖(WithLp.toLp 2 (σ • u, χ) : Ext F)‖ = √(σ ^ 2 * ‖u‖ ^ 2 + χ ^ 2) :=
  ⟨⟨-(x - u), neg_mem hx, 1, by simp⟩, by rw [WithLp.prod_norm_eq_of_L2]; simp [norm_smul, mul_pow]⟩

end

variable {n k m q : ℕ} {X : Submodule ℤ (Vec (Fin n))} {c : Conf n}

/-- PAPER. P02 Section 20.4: the noise rate is the norm of `(σ u, χ)`, a multiple of `(ū, 1)`. -/
theorem Conf.rate_eq (hc : c.Valid X) :
    c.σ • c.offset = c.χ • c.u ∧ c.rate = ‖(WithLp.toLp 2 (c.σ • c.offset, c.χ) : Ext _)‖ := by
  have e : c.σ • c.offset = c.χ • c.u := by rw [offset, smul_smul, mul_div_cancel₀ _ hc.σ_pos.ne']
  refine ⟨e, ?_⟩
  rw [e, WithLp.prod_norm_eq_of_L2, rate, cOf, ← sqrt_sq hc.χ_pos.le, ← sqrt_mul (sq_nonneg _), sqrt_sq hc.χ_pos.le]
  simp [norm_smul, mul_pow, mul_add, add_comm]

/-- PAPER. P02 Section 20.4: the orthogonal complement of `(ū, 1)` is the image of `J`. -/
theorem dotProduct_eq_zero_iff (u : Fin n → ℝ) (g : Fin (n + 1) → ℝ) :
    (Fin.snoc u 1 : Fin (n + 1) → ℝ) ⬝ᵥ g = 0 ↔ g = matJ u *ᵥ fun i => g i.castSucc := by
  rw [matJ_mulVec, funext_iff, Fin.forall_fin_succ']
  simp [dotProduct, Fin.sum_univ_castSucc, eq_neg_iff_add_eq_zero, add_comm]

/-- PAPER. P02 Section 20.4: `σ⁻¹ J v ∈ Λ(u)`. -/
theorem Conf.matJ_mem {v : Vec (Fin n)} (hv : v ∈ X) (hc : c.Valid X) : ⟪c.offset, v⟫_ℝ / c.χ = ⟪c.u, v⟫_ℝ / c.σ ∧
    (WithLp.toLp 2 (c.σ⁻¹ • v, -⟪c.offset, v⟫_ℝ / c.χ) : Ext _) ∈ lamOf X c.σ c.χ c.offset :=
  ⟨by have := hc.χ_pos; rw [offset, real_inner_smul_left]; field_simp, v, hv, 0, by simp⟩

/-- PAPER. P02 Section 20.4: if `Jᵀ Γ = 0`, the last column of `Γ` is `(tr Γ / c_ū²) (ū, 1)`. -/
theorem col_last_eq {A : EMat n} (hA : A.IsSymm) {u : Vec (Fin n)} (h : (matJ u)ᵀ * A = 0) :
    A.col (.last n) = (A.trace / cOf u ^ 2) • (Fin.snoc u 1 : Fin (n + 1) → ℝ) := by
  obtain ⟨h₁, h₂⟩ := regression hA u
  have e : A.trace / cOf u ^ 2 = A (.last n) (.last n) := by
    rw [h₂, h]
    simp [dotProduct]
    field_simp
  ext i
  induction i using Fin.lastCases <;> simp [e, h₁, h]

/-- PAPER. P02 Section 20.4: if moreover `tr Γ ≠ 0`, this column determines `ū`, hence the offset `χ ū / σ`. -/
theorem offset_eq_of_col_last {A : EMat n} (hA : A.IsSymm) (h : (matJ c.u)ᵀ * A = 0) (ne : A.trace ≠ 0) (i) :
    c.offset i = c.χ / c.σ * (A i.castSucc (.last n) / A (.last n) (.last n)) := by
  have col := congrFun (col_last_eq hA h)
  have factor : A.trace / cOf c.u ^ 2 ≠ 0 := div_ne_zero ne (pow_pos (cOf_pos _) 2).ne'
  rw [show A i.castSucc (.last n) = _ from col _, show A (.last n) (.last n) = _ from col _]
  simp [Conf.offset, mul_div_cancel_left₀ _ factor]

variable (O : Over X k q) (hc : c.Valid X)

private theorem norm_pt_sq (y : O.Y × ℝ) : ‖O.pt c y‖ ^ 2 = ‖c.σ⁻¹ • (y.1 : Vec (Fin n))‖ ^ 2 + (y.2 / c.χ) ^ 2 := by
  simp [Over.pt_apply, Fin.sum_univ_castSucc, EuclideanSpace.real_norm_sq_eq, div_eq_inv_mul]

include hc

private theorem integral_norm_pt_sq : Integrable (fun y => ‖O.pt c y‖ ^ 2) (ptLaw O c.σ c.χ) ∧
    ∫ y, ‖O.pt c y‖ ^ 2 ∂ptLaw O c.σ c.χ = ((cosetLaw O.Y c.σ 0).expectation fun z => ‖c.σ⁻¹ • z‖ ^ 2) +
      1 / (2 * π) := by
  have sum : (cosetLaw O.Y c.σ 0).HasEx fun z => ‖c.σ⁻¹ • z‖ ^ 2 :=
    Mild.summable_cosetLaw O.isLat hc.σ_pos (by fun_prop) 0
  rw [cosetLaw_zero, PMF.HasEx.map_iff] at sum
  have lattice : Integrable (fun z : O.Y => ‖c.σ⁻¹ • (z : Vec (Fin n))‖ ^ 2) (latticeGaussian O.Y c.σ 0).toMeasure :=
    (PMF.integrable_iff_summable _).2 sum
  have noise : Integrable (fun e : ℝ => (e / c.χ) ^ 2) (gaussianMeasure ℝ c.χ) := by
    simpa only [div_pow, id] using ProbabilityTheory.IsGaussian.memLp_two_id.integrable_sq.div_const _
  have variance : ∫ e, (e / c.χ) ^ 2 ∂gaussianMeasure ℝ c.χ = 1 / (2 * π) := by
    simp only [div_pow, integral_div, gaussianMeasure_real, integral_sq_realGaussian]
    field_simp
  simp only [norm_pt_sq, ptLaw]
  refine ⟨(lattice.comp_fst _).add (noise.comp_snd _), ?_⟩
  rw [integral_add (lattice.comp_fst _) (noise.comp_snd _),
    integral_fun_fst fun z : O.Y => ‖c.σ⁻¹ • (z : Vec (Fin n))‖ ^ 2, integral_fun_snd fun e : ℝ => (e / c.χ) ^ 2,
    PMF.integral_eq_ex, cosetLaw_zero, PMF.ex_map_eq, variance]
  simp

private theorem real_ne_zero (μ : ℝ) (z : O.Y) : (cosetLaw O.Y (c.σ * exp μ) 0).real z ≠ 0 :=
  PMF.mem_support_iff_real.1 ((mem_support_cosetLaw O.isLat (mul_pos hc.σ_pos (exp_pos μ))).2 (by simp))

private theorem hasDerivAt_log_density (y : O.Y × ℝ) : HasDerivAt
    (fun μ => log ((cosetLaw O.Y (c.σ * exp μ) 0).real y.1 * (gaussianWeight (c.χ * exp μ) y.2 / (c.χ * exp μ))))
    (2 * π * (‖O.pt c y‖ ^ 2 - ∫ y, ‖O.pt c y‖ ^ 2 ∂ptLaw O c.σ c.χ)) 0 := by
  have := hc.χ_pos
  have noise (μ : ℝ) : log (gaussianWeight (c.χ * exp μ) y.2 / (c.χ * exp μ)) =
      -π * (y.2 / c.χ) ^ 2 * exp (-2 * μ) - (log c.χ + μ) := by
    rw [log_div (gaussianWeight_pos ..).ne' (by positivity), log_mul this.ne' (exp_ne_zero μ), log_exp, gaussianWeight,
      log_exp, show -2 * μ = -(μ + μ) by ring, exp_neg, exp_add, norm_eq_abs, sq_abs]
    congr 1
    field_simp
  convert (hasDerivAt_log_dgauss O.isLat hc.σ_pos y.1.2 0).fun_add
    ((((hasDerivAt_id' 0).const_mul (-2)).exp.const_mul _).fun_sub ((hasDerivAt_id' 0).const_add _)) using 1
  · funext μ
    rw [log_mul (real_ne_zero O hc μ y.1) (div_pos (gaussianWeight_pos ..) (by positivity)).ne', noise]
  · rw [(integral_norm_pt_sq O hc).2, norm_pt_sq]
    simp only [exp_zero, mul_one, mul_zero]
    field

omit hc in
/-- PAPER. P02 Section 20.4: given the points `gᵢ`, the expectation of `tr Ξ` is the logarithmic derivative at `μ = 0`
of the density of the `(zᵢ, eᵢ)` when `σ` and `χ` are multiplied by `e^μ`. -/
theorem hasDerivAt_log_pointDensity (hc : c.Valid X) (x : Fin m → O.Y × ℝ) : HasDerivAt
    (fun μ => log
      (∏ i, (cosetLaw O.Y (c.σ * exp μ) 0).real (x i).1 * (gaussianWeight (c.χ * exp μ) (x i).2 / (c.χ * exp μ))))
    (∫ x', (score O c (x, x')).trace ∂Measure.pi fun _ => ptLaw O c.σ c.χ) 0 := by
  have int := (integral_norm_pt_sq O hc).1
  convert HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hasDerivAt_log_density O hc (x i) using 1
  · funext μ
    exact log_prod fun i _ => mul_ne_zero (real_ne_zero O hc μ _) (div_pos (gaussianWeight_pos ..) (by positivity)).ne'
  · have each (i : Fin m) : Integrable (fun x : Fin m → O.Y × ℝ => ‖O.pt c (x i)‖ ^ 2) _ :=
      (measurePreserving_eval (fun _ => ptLaw O c.σ c.χ) i).integrable_comp_of_integrable int
    simp only [trace_score]
    rw [integral_const_mul, integral_sub (integrable_const _) (integrable_finsetSum _ fun i _ => each i),
      integral_finsetSum _ fun i _ => each i]
    simp [integral_comp_eval (μ := fun _ : Fin m => ptLaw O c.σ c.χ) int.aestronglyMeasurable, Finset.mul_sum, mul_sub,
      mul_left_comm]

end QL.P02

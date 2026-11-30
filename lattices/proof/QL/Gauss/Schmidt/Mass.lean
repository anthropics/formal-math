/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Form.Basic
import QL.Num.Logs.Basic
import QL.Gauss.Int.Mass
public import QL.LinAlg.Gram.Definite

/-! # Masses along the Gram-Schmidt vectors (P01 Lemma A.6 (a)) -/

namespace QL

open scoped Real Matrix

variable {a : ℝ} {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}

/-- The Gaussian function is a product along the Gram-Schmidt vectors. -/
public theorem exp_quad_eq_prod (hS : S.PosDef) (y : Fin n → ℝ) :
    Real.exp (-π * quad S y) = ∏ i, Real.exp (-π * (gsSq S i * (y i - gsCenter S y i) ^ 2)) := by
  rw [quad_eq_sum_gsSq hS, Finset.mul_sum, Real.exp_sum]

private theorem tsum_tail_head {f : (Fin (n + 1) → ℤ) → ℝ} (hf : Summable f) :
    ∑' z, f z = ∑' (z : Fin n → ℤ) (k : ℤ), f (Fin.cons k z) := by
  rw [← ((Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => ℤ)).tsum_eq f]
  exact (((Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => ℤ)).summable_iff.mpr hf).tsum_prod

/-- Proof of A.6 (a): the sum over `z₁`; a bound for it passes to the mass. -/
private theorem formMass_succ_le {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.PosDef) (u : Fin (n + 1) → ℝ)
    {r : ℝ} (h : ∀ μ, intMass (√(A 0 0))⁻¹ μ ≤ r) : formMass A u ≤ formMass (schur A) (Fin.tail u) * r := by
  have hS := gaussSummable_form (posDef_schur hA) (Fin.tail u)
  have h0 : 0 < A 0 0 := hA.diag_pos
  have e (z : Fin n → ℤ) : ∑' k : ℤ, Real.exp (-π * quad A fun i => (Fin.cons k z : Fin (n + 1) → ℤ) i - u i) =
      Real.exp (-π * quad (schur A) fun j => z j - Fin.tail u j) *
        intMass (√(A 0 0))⁻¹ (u 0 + gsCenter A (Fin.cons 0 fun j => z j - Fin.tail u j) 0) := by
    rw [intMass, gaussianSum, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have h : (fun i => ((Fin.cons k z : Fin (n + 1) → ℤ) i : ℝ) - u i) =
        Fin.cons ((k : ℝ) - u 0) fun j => (z j : ℝ) - Fin.tail u j := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
    rw [h, quad_cons hA.isSymm h0.ne', ← Real.exp_add, inv_pow, Real.sq_sqrt h0.le, div_inv_eq_mul]
    ring_nf
  rw [formMass, gaussianSum, tsum_tail_head (gaussSummable_form hA u), formMass, gaussianSum, ← tsum_mul_right]
  simp only [e]
  have hle (z : Fin n → ℤ) := mul_le_mul_of_nonneg_left
    (h (u 0 + gsCenter A (Fin.cons 0 fun j => z j - Fin.tail u j) 0))
    (Real.exp_pos (-π * quad (schur A) fun j => z j - Fin.tail u j)).le
  exact (Summable.of_nonneg_of_le (fun z => mul_nonneg (Real.exp_pos _).le (gaussianSum_nonneg _)) hle
    (hS.mul_right r)).tsum_le_tsum hle (hS.mul_right r)

/-- Proof of A.6 (a), summing over `z₁`, then over `z₂`, and so on: if all widths `sᵢ = (gsSq S i)^(-1/2)` are at least
`a ≥ 1`, then `ρ(L - c) ≤ (1 + θ)^m ∏ sᵢ`. -/
public theorem formMass_le_of_gsSq (hS : S.PosDef) (ha : 1 ≤ a) (h : ∀ i, a ^ 2 * gsSq S i ≤ 1) (c : Fin n → ℝ) :
    formMass S c ≤ (1 + 2.01 * Real.exp (-π * a ^ 2)) ^ n * (√S.det)⁻¹ := by
  induction n with
  | zero => simp [formMass, gaussianSum, quad_apply]
  | succ n ih =>
    have h0 : 0 < S 0 0 := hS.diag_pos
    have hs : a ≤ (√(S 0 0))⁻¹ := by logs [show a ^ 2 * S 0 0 ≤ 1 from h 0]
    refine (formMass_succ_le hS c fun μ => (intMass_mem ha hs μ).2).trans ?_
    rw [det_eq_mul_det_schur S h0.ne', Real.sqrt_mul h0.le]
    refine (mul_le_mul_of_nonneg_right (ih (posDef_schur hS) (fun i => h i.succ) _) (by positivity)).trans_eq ?_
    ring

/-- P01 Lemma A.6 (a), with `a = s / R₁`. -/
public theorem formMass_inv_le_of_gsSq (hS : S.PosDef) (ha : 1 ≤ a) (h : ∀ i, a ^ 2 * gsSq S i ≤ 1) :
    formMass S⁻¹ 0 ≤ (1 + 2.01 * Real.exp (-π * a ^ 2)) ^ n := by
  have mass_le := formMass_le_of_gsSq hS ha h 0
  rw [formMass_zero_eq_inv hS, mul_comm] at mass_le
  exact le_of_mul_le_mul_right mass_le (inv_pos.2 (Real.sqrt_pos.2 hS.det_pos))

end QL

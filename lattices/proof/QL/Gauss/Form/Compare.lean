/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Form.Basic
import QL.LinAlg.Positive.Factor
import QL.Prob.Distance.Reweight
import QL.Num.Logs.Basic

/-! # Discrete Gaussians for two forms that are close to each other (P01 Proposition 30.6, Step 3) -/

namespace QL

open scoped Real

/-- Proof of 30.6, Step 3: `(1 - η')^(-n/2) ≤ e^(ε/15)` for `η' = ε/(8n)`. -/
private theorem rpow_le_exp {n ε : ℝ} (hn : 1 ≤ n) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    (1 - ε / (8 * n)) ^ (-n / 2) ≤ Real.exp (ε / 15) := by
  have small : ε / (8 * n) ≤ 1 / 16 := by logs [hn, h1]
  have log_ge : 1 - (1 - ε / (8 * n))⁻¹ ≤ Real.log (1 - ε / (8 * n)) := Real.one_sub_inv_le_log_of_pos (by linarith)
  have inv_le : (1 - ε / (8 * n))⁻¹ ≤ 1 + 16 / 15 * (ε / (8 * n)) := by logs [small]
  logs [log_ge, inv_le]

/-- Proof of 30.6, Step 3: `e^(ε/15) (1 + ε/64)/(1 - ε/64) ≤ 1 + ε/8`. -/
private theorem exp_mul_le {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    Real.exp (ε / 15) * ((1 + ε / 64) / (1 - ε / 64)) ≤ 1 + 1 / 8 * ε := by
  have exp_le : Real.exp (ε / 15) ≤ 1 / (1 - ε / 15) :=
    Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)
  grw [exp_le]
  · rw [div_mul_div_comm, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    nlinarith [mul_pos h0 h0, mul_pos h0 (mul_pos h0 h0)]
  · exact div_nonneg (by linarith) (by linarith)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Proof of 30.6, Step 3: `E g ≤ (1 - η')^(-n/2) (1 + δ)/(1 - δ)`, by the proof of A.2(b) for the identity operator and
by A.2(a). -/
private theorem ex_exp_quad_le {S : Matrix ι ι ℝ} (hS : S.PosDef) {η δ : ℝ} (h0 : 0 ≤ η) (h1 : η < 1)
    (hδ : formMass S⁻¹ 0 - 1 ≤ δ) (hδ1 : δ < 1) (c : ι → ℝ) :
    (Summable fun z => (formLaw S c).real z * Real.exp (π * η * quad S fun i => z i - c i)) ∧
    ((formLaw S c).expectation fun z => Real.exp (π * η * quad S fun i => z i - c i)) ≤
      (1 - η) ^ (-(Fintype.card ι : ℝ) / 2) * ((1 + δ) / (1 - δ)) := by
  have hη : 0 < 1 - η := sub_pos.2 h1
  have hT := hS.smul hη
  have e : (fun z : ι → ℤ => Real.exp (π * η * quad S fun i => z i - c i)) = fun z : ι → ℤ =>
      Real.exp (π * ((quad S fun i => z i - c i) - quad ((1 - η) • S) fun i => z i - c i)) := by
    ext z
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    ring_nf
  have moment := hasSum_gaussianLaw_mul_exp (gaussSummable_form hS c) (gaussSummable_form hT c)
  simp only [← congrFun e] at moment
  refine ⟨moment.summable, moment.tsum_eq.trans_le ?_⟩
  have det : √(S.det / ((1 - η) • S).det) = (1 - η) ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [Matrix.det_smul]
    logs [hS.det_pos]
  have mass : formMass ((1 - η) • S) c ≤ (1 - η) ^ (-(Fintype.card ι : ℝ) / 2) * formMass S 0 :=
    det ▸ formMass_le_of_le hS hT
      (fun x => by rw [map_smul, Pi.smul_apply, smul_eq_mul]; nlinarith [hS.posSemidef.quad_nonneg x]) c
  refine (div_le_div_of_nonneg_right mass (formMass_pos hS c).le).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (((poissonSum_form hS).nearConst hδ).div_le hδ1 0 c) (by positivity)

/-- Proof of 30.6, Step 3: two forms `S` (for `‖·‖²/s²`) and `Q` with `|Q - S| ≤ η' S`, `η' = ε/(8n)`. -/
private theorem tv_formLaw_le {S Q : Matrix ι ι ℝ} (hS : S.PosDef) (hQ : Q.PosDef) {ε : ℝ} (hn : 1 ≤ Fintype.card ι)
    (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (h : ∀ x, |quad Q x - quad S x| ≤ ε / (8 * Fintype.card ι) * quad S x)
    (hδ : formMass S⁻¹ 0 - 1 ≤ ε / 64) (c : ι → ℝ) : (formLaw S c).totalVariation (formLaw Q c) ≤ ε := by
  replace hn : (1 : ℝ) ≤ Fintype.card ι := mod_cast hn
  set η := ε / (8 * Fintype.card ι)
  have hη : η < 1 := by logs [η]
  have hη0 : 0 ≤ η := by positivity
  let f (z : ι → ℤ) := Real.exp (π * ((quad S fun i => z i - c i) - quad Q fun i => z i - c i))
  let g (z : ι → ℤ) := Real.exp (π * η * quad S fun i => z i - c i)
  obtain ⟨sum, le⟩ := ex_exp_quad_le hS hη0 hη hδ (by linarith) c
  have mean : (formLaw S c).expectation g ≤ 1 + 1 / 8 * ε :=
    calc (formLaw S c).expectation g ≤ (1 - η) ^ (-(Fintype.card ι : ℝ) / 2) * ((1 + ε / 64) / (1 - ε / 64)) := le
      _ ≤ Real.exp (ε / 15) * ((1 + ε / 64) / (1 - ε / 64)) :=
        mul_le_mul_of_nonneg_right (rpow_le_exp hn h0 h1) (div_nonneg (by linarith) (by linarith))
      _ ≤ 1 + 1 / 8 * ε := exp_mul_le h0 h1
  have density (z) : (formLaw Q c).real z = (formLaw S c).real z * (f z / (formLaw S c).expectation f) := by
    rw [← mul_div_assoc, formLaw_real hQ]
    unfold formLaw
    rw [gaussianLaw_real_mul_exp (q' := fun z : ι → ℤ => quad Q fun i => z i - c i) (gaussSummable_form hS c),
      PMF.expectation, (hasSum_gaussianLaw_mul_exp (gaussSummable_form hS c) (gaussSummable_form hQ c)).tsum_eq]
    exact (div_div_div_cancel_right₀ (formMass_pos hS c).ne' ..).symm
  have one_le (z) : 1 ≤ g z := Real.one_le_exp (mul_nonneg (by positivity) (hS.posSemidef.quad_nonneg _))
  have lower (z) : (g z)⁻¹ ≤ f z := by logs [f, g, h fun i => z i - c i]
  have upper (z) : f z ≤ g z := by logs [f, g, h fun i => z i - c i]
  calc (formLaw S c).totalVariation (formLaw Q c) ≤ 1 / 8 * ε / (1 - 1 / 8 * ε) :=
        PMF.tv_le_of_density density sum one_le lower upper (by linarith) mean
    _ ≤ ε := by logs [h0, h1]

/-- Proof of 30.6, Step 3, in coordinates: `P` and `H` are the Gram matrices of `s² ⟨·,·⟩` and `s² b_ω̃` on `𝔪`. -/
public theorem tv_dualLaw_le {P H : Matrix ι ι ℝ} (hP : P.PosDef) (hH : H.PosDef) {ε : ℝ} (hn : 1 ≤ Fintype.card ι)
    (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (lo : ∀ x, (1 - ε / (16 * Fintype.card ι)) * quad P x ≤ quad H x)
    (hi : ∀ x, quad H x ≤ (1 + ε / (16 * Fintype.card ι)) * quad P x) (hδ : formMass P 0 - 1 ≤ ε / 64) (c : ι → ℝ) :
    (dualLaw P c).totalVariation (dualLaw H c) ≤ ε := by
  have close (x) : |quad H⁻¹ x - quad P⁻¹ x| ≤ ε / (8 * Fintype.card ι) * quad P⁻¹ x :=
    (abs_quad_inv_sub_le hP (κ := ε / (16 * Fintype.card ι)) (by positivity) (by logs [hn, h1])
      (le_of_quad (hP.isSymm.smul _) hH.isSymm (by simpa using lo))
      (le_of_quad hH.isSymm (hP.isSymm.smul _) (by simpa using hi)) x).trans_eq (by ring)
  exact tv_formLaw_le hP.inv hH.inv hn h0 h1 close
    (by rwa [Matrix.nonsing_inv_nonsing_inv _ hP.isUnit_det]) c

end QL

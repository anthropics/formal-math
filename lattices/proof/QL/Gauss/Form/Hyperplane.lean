/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Form.Basic
public import QL.LinAlg.Positive.RankOne
import QL.Gauss.Form.Ball
import QL.Num.Interval.Tactic
import QL.LinAlg.Field.Perp

/-! # The mass of a hyperplane, by stretching the form (P01 A.6 (b), A.7) -/

namespace QL

open scoped Real Matrix MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}

/-- The mass of an affine hyperplane [Reg09, Lemma 3.15] (P01, proofs of A.6 (b), A.7, 19.1 (c); P02, proof of Lemma 5.3
(c)). It is at most the sum with the weight `exp (-π k (w y - t)²)`, hence the mass of a coset for the form that is
stretched by `θ` in the direction dual to `w`; by (Poisson) the determinant of the lattice is larger by the factor
`√θ`. -/
public theorem tsum_hyperplane_form_le (hS : S.PosDef) {w : ι → ℝ} (hw : w ≠ 0) {θ : ℝ} (hθ : 1 ≤ θ) (c : ι → ℝ)
    (t : ℝ) : (gaussianSum fun z : {z : ι → ℤ | (w ⬝ᵥ fun i => z i - c i) = t} => quad S fun i => z.1 i - c i) ≤
      (√θ)⁻¹ * (√S.det)⁻¹ * formMass (stretchForm S w θ)⁻¹ 0 := by
  have hT := posDef_stretchForm (w := w) hS hθ
  let c' := c + ((θ - 1) / quad S⁻¹ w * t / θ) • S⁻¹ *ᵥ w
  have square (z : ι → ℤ) : quad (stretchForm S w θ) (fun i => z i - c' i) ≤
      quad S (fun i => z i - c i) + (θ - 1) / quad S⁻¹ w * ((w ⬝ᵥ fun i => z i - c i) - t) ^ 2 :=
    (congrArg _ (funext fun i => (sub_sub ..).symm)).trans_le (quad_stretchForm_sub_le hS hw hθ t _)
  have weighted := (gaussSummable_form hT c').of_le square
  calc _ ≤ _ := (congrArg _ (funext fun z => by simp [show _ = t from z.2])).trans_le
        (gaussianSum_comp_le weighted Subtype.val_injective)
    _ ≤ formMass (stretchForm S w θ) c' := gaussianSum_anti (gaussSummable_form hT c') square
    _ ≤ formMass (stretchForm S w θ) 0 := formMass_le_zero hT c'
    _ = _ := by rw [formMass_zero_eq_inv hT, det_stretchForm hS hw, Real.sqrt_mul (by linarith), mul_inv]

@[inherit_doc tsum_hyperplane_form_le]
public theorem tsum_hyperplane_form_le_smul (hS : S.PosDef) {w : ι → ℝ} (hw : w ≠ 0) {θ : ℝ} (hθ : 1 ≤ θ) (c : ι → ℝ)
    (t : ℝ) : (gaussianSum fun z : {z : ι → ℤ | (w ⬝ᵥ fun i => z i - c i) = t} => quad S fun i => z.1 i - c i) ≤
      (√θ)⁻¹ * (√S.det)⁻¹ * formMass (θ⁻¹ • S⁻¹) 0 := by
  refine (tsum_hyperplane_form_le hS hw hθ c t).trans ?_
  gcongr
  exact formMass_anti (hS.inv.smul (by positivity)) (quad_mono (smul_inv_le_inv_stretchForm hS hθ)) 0

private theorem pr_hyperplane_le (hS : S.PosDef) {w : ι → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (h : (gaussianSum fun z : {z : ι → ℤ | (w ⬝ᵥ fun i => z i - (0 : ι → ℝ) i) = 0} =>
      quad S fun i => z.1 i - (0 : ι → ℝ) i) ≤ (√S.det)⁻¹ * x) :
    (formLaw S 0).prob {z | w ⬝ᵥ (fun i => (z i : ℝ)) = 0} ≤ x := by
  rw [show {z : ι → ℤ | w ⬝ᵥ (fun i => (z i : ℝ)) = 0} = {z | (w ⬝ᵥ fun i => z i - (0 : ι → ℝ) i) = 0} by simp, formLaw,
    pr_gaussianLaw (gaussSummable_form hS 0)]
  exact (div_le_iff₀' (formMass_pos hS 0)).2 (h.trans (mul_le_mul_of_nonneg_right (inv_sqrt_det_le_formMass hS) hx))

/-- A hyperplane through the center. The form dual to the stretched one is
`S⁻¹ - (1 - θ⁻¹) (S⁻¹ w)(S⁻¹ w)ᵀ / S⁻¹(w, w)`. -/
public theorem formLaw_hyperplane (hS : S.PosDef) {w : ι → ℝ} (hw : w ≠ 0) {θ : ℝ} (hθ : 1 ≤ θ) :
    (formLaw S 0).prob {z | w ⬝ᵥ (fun i => (z i : ℝ)) = 0} ≤
      formMass (stretchForm S w θ)⁻¹ 0 / √θ :=
  pr_hyperplane_le hS (div_nonneg (gaussianSum_nonneg _) (Real.sqrt_nonneg _))
    ((tsum_hyperplane_form_le hS hw hθ 0 0).trans_eq (by ring))

/-- The same with the cruder bound `θ⁻¹ S⁻¹` for the dual form. -/
public theorem formLaw_hyperplane_le (hS : S.PosDef) {w : ι → ℝ} (hw : w ≠ 0) {θ : ℝ} (hθ : 1 ≤ θ) :
    (formLaw S 0).prob {z | w ⬝ᵥ (fun i => (z i : ℝ)) = 0} ≤ formMass (θ⁻¹ • S⁻¹) 0 / √θ :=
  pr_hyperplane_le hS (div_nonneg (gaussianSum_nonneg _) (Real.sqrt_nonneg _))
    ((tsum_hyperplane_form_le_smul hS hw hθ 0 0).trans_eq (by ring))

/-- Lemma A.6 (b): a proper subspace has probability at most `½ ρ_{2/s}(L*)`. -/
public theorem formLaw_subspace_le (hS : S.PosDef) {V : Submodule ℝ (ι → ℝ)} (hV : V ≠ ⊤) :
    (formLaw S 0).prob {z | (fun i => (z i : ℝ)) ∈ V} ≤ 1 / 2 * formMass ((4 : ℝ)⁻¹ • S⁻¹) 0 := by
  obtain ⟨w, h, hw⟩ := Submodule.exists_mem_perp_ne_zero hV
  refine le_trans (PMF.pr_mono _ fun z hz => ?_) ((formLaw_hyperplane_le hS hw (θ := 4) (by norm_num)).trans_eq ?_)
  · exact (dotProduct_comm ..).trans (h _ hz)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, one_div_mul_eq_div]

/-- Lemma A.7; `l` is a lower bound for `ς λ₁(M*)`. -/
public theorem formLaw_subspace_le_of_dual (hS : S.PosDef) {l : ℝ}
    (hl : ∀ w : ι → ℤ, w ≠ 0 → l ^ 2 ≤ quad S⁻¹ fun i => (w i : ℝ)) (h : √(Fintype.card ι) + 5 ≤ √(2 * π) * l)
    {V : Submodule ℝ (ι → ℝ)} (hV : V ≠ ⊤) : (formLaw S 0).prob {z | (fun i => (z i : ℝ)) ∈ V} ≤ 3 / 4 := by
  obtain ⟨w, hVw, hw⟩ := Submodule.exists_mem_perp_ne_zero hV
  have hT := posDef_stretchForm (w := w) hS one_le_two
  have trace : ((stretchForm S w 2)⁻¹⁻¹ * S⁻¹).trace = Fintype.card ι + 1 := by
    rw [Matrix.nonsing_inv_nonsing_inv _ hT.isUnit_det, trace_stretchForm hS hw]
    norm_num
  have norm : S⁻¹ ≤ (2 : ℝ) • (stretchForm S w 2)⁻¹ := by
    simpa [smul_smul] using
      smul_le_smul_of_nonneg_left (smul_inv_le_inv_stretchForm (w := w) hS one_le_two) (zero_le_two (α := ℝ))
  have threshold : √(Fintype.card ι + 1) + √(2 * 4 * 2) ≤ √(Fintype.card ι) + 5 := by
    have root : √(Fintype.card ι + 1) ≤ √(Fintype.card ι) + 1 := by
      rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (by positivity)]
      linarith [Real.sqrt_nonneg (Fintype.card ι)]
    rw [show (2 * 4 * 2 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have dual_mass : formMass (stretchForm S w 2)⁻¹ 0 - 1 ≤ 2 * Real.exp (-4) :=
    formMass_sub_one_le hT.inv hS.inv.posSemidef trace.le two_pos (Matrix.le_iff.1 norm) (by norm_num) hl
      (threshold.trans h)
  calc _ ≤ (formLaw S 0).prob {z | w ⬝ᵥ (fun i => (z i : ℝ)) = 0} :=
        PMF.pr_mono _ fun z hz => (dotProduct_comm ..).trans (hVw _ hz)
    _ ≤ formMass (stretchForm S w 2)⁻¹ 0 / √2 := formLaw_hyperplane hS hw one_le_two
    _ ≤ (1 + 2 * Real.exp (-4)) / √2 := by gcongr; exact sub_le_iff_le_add'.1 dual_mass
    _ ≤ 3 / 4 := by interval

end QL

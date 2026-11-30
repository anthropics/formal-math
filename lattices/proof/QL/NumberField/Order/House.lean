/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.NumberField.Order.Reduced
public import QLStatement.Base.Number.Places
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-! # The largest absolute value of a conjugate in a `ℚ`-algebra of finite dimension -/

public section

namespace QL

open Module Matrix

variable {K ι : Type} [CommRing K] [Algebra ℚ K] [Module.Finite ℚ K]

variable (K) in
/-- The largest absolute value of a conjugate; for a number field it is `NumberField.house`. -/
noncomputable def house : RingSeminorm K :=
  letI := Fintype.ofFinite (K →+* ℂ)
  { toFun x := ‖fun σ : K →+* ℂ => σ x‖
    map_zero' := by simp [← Pi.zero_def]
    add_le' x y := by simpa [← Pi.add_def] using norm_add_le (fun σ : K →+* ℂ => σ x) fun σ => σ y
    neg' x := by simp [← Pi.neg_def]
    mul_le' x y := by simpa [← Pi.mul_def] using norm_mul_le (fun σ : K →+* ℂ => σ x) fun σ => σ y }

theorem norm_le_house (x : K) (σ : K →+* ℂ) : ‖σ x‖ ≤ house K x :=
  letI := Fintype.ofFinite (K →+* ℂ)
  norm_le_pi_norm (fun σ : K →+* ℂ => σ x) σ

theorem house_le {x : K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ c) : house K x ≤ c :=
  letI := Fintype.ofFinite (K →+* ℂ)
  (pi_norm_le_iff_of_nonneg hc).2 h

theorem house_le_iff [Nonempty (K →+* ℂ)] {x : K} {c : ℝ} : house K x ≤ c ↔ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ c :=
  letI := Fintype.ofFinite (K →+* ℂ)
  pi_norm_le_iff_of_nonempty (f := fun σ : K →+* ℂ => σ x)

theorem house_one_le : house K 1 ≤ 1 := house_le zero_le_one (by simp)

theorem house_smul (q : ℚ) (x : K) : house K (q • x) = |(q : ℝ)| * house K x := by
  let := Fintype.ofFinite (K →+* ℂ)
  rw [← Real.norm_eq_abs, Rat.norm_cast_real]
  exact (congrArg norm (funext fun σ : K →+* ℂ => map_rat_smul σ q x)).trans (norm_smul q fun σ : K →+* ℂ => σ x)

theorem house_map_le {L : Type} [CommRing L] [Algebra ℚ L] [Module.Finite ℚ L] (τ : K →+* L) (x : K) :
    house L (τ x) ≤ house K x := house_le (apply_nonneg ..) fun σ => norm_le_house x (σ.comp τ)

/-- In a totally real field the conjugates are the values at the places. -/
theorem house_le_iff_place {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E] {x : E} {c : ℝ} :
    house E x ≤ c ↔ ∀ v : Place E, |v x| ≤ c := by
  simp [house_le_iff, bijective_ofReal_comp.2.forall]

variable [IsReduced K]

theorem abs_trace_le (x : K) : |(Algebra.trace ℚ K x : ℝ)| ≤ finrank ℚ K * house K x := by
  have := Fintype.ofFinite (K →+* ℂ)
  rw [← Complex.norm_ratCast, trace_eq_sum_hom]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun σ _ => norm_le_house x σ).trans_eq ?_)
  rw [Finset.card_univ, card_ringHom, nsmul_eq_mul]

variable [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)

/-- The coordinates are bounded through the inverse of the trace form. -/
theorem abs_equivFun_le {A B : ℝ} (inverse : ∀ i j, |((Algebra.traceMatrix ℚ b)⁻¹ i j : ℝ)| ≤ A)
    (basis : ∀ j, house K (b j) ≤ B) (x : K) (i) :
    |(b.equivFun x i : ℝ)| ≤ Fintype.card ι ^ 2 * A * B * house K x := by
  have term (j) : |((Algebra.traceMatrix ℚ b)⁻¹ i j * Algebra.trace ℚ K (x * b j) : ℝ)| ≤
      A * (Fintype.card ι * (house K x * B)) := by
    have := (abs_nonneg _).trans (inverse i j)
    grw [abs_mul, inverse, abs_trace_le, map_mul_le_mul, basis, finrank_eq_card_basis b]
  rw [equivFun_eq_inv_mulVec, mulVec, dotProduct]
  push_cast
  grw [Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ _ fun j _ => term j, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

end QL

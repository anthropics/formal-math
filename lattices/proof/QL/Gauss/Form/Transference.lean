/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Form.Basic
import QL.Gauss.Form.Hyperplane
import QL.Gauss.Form.Tail
import QL.Num.Logs.Basic
import QL.LinAlg.Field.Minors
import QL.LinAlg.Matrix.Inverse

/-! # Banaszczyk's transference theorem in coordinates -/

public section

namespace QL

open Matrix Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}

/-- If no hyperplane contains `A`, then `A` contains a full-rank family. -/
private theorem exists_det_ne {A : Set (ι → ℤ)} (h : ∀ w : ι → ℝ, w ≠ 0 → ∃ y ∈ A, w ⬝ᵥ (fun i => (y i : ℝ)) ≠ 0) :
    ∃ W : Matrix ι ι ℤ, W.det ≠ 0 ∧ ∀ i, W i ∈ A := by
  obtain ⟨W, det, mem⟩ := exists_det_ne_zero_of_forall_dotProduct (S := castVec (Int.castRingHom ℝ) '' A)
    fun w hw => (h w hw).elim fun y hy => ⟨_, ⟨y, hy.1, rfl⟩, (dotProduct_comm ..).trans_ne hy.2⟩
  choose Z inside cast using mem
  exact ⟨of Z, (det_map_ne_zero (f := Int.castRingHom ℝ) Int.cast_injective).1 (funext cast ▸ det :), inside⟩

/-- If a sample lies in a hyperplane with probability at most `p` and outside `A` with probability less than `1 - p`,
then `A` contains a full-rank family. -/
theorem exists_det_ne_of_pr (hS : S.PosDef) {A : Set (ι → ℤ)} {θ : ℝ} (hθ : 1 ≤ θ)
    (h : formMass (θ⁻¹ • S⁻¹) 0 / √θ + (formLaw S 0).prob Aᶜ < 1) : ∃ W : Matrix ι ι ℤ, W.det ≠ 0 ∧ ∀ i, W i ∈ A := by
  refine exists_det_ne fun w hw => ?_
  by_contra! hA
  have inside := (PMF.pr_mono _ (A := A) hA).trans (formLaw_hyperplane_le hS hw hθ)
  rw [PMF.pr_compl] at h
  linarith

/-- Banaszczyk's transference theorem `λ₁(L) λ_m(L*) ≤ m` in coordinates: if the nonzero vectors of `L` have norm at
least `l`, then `L*` contains a full-rank set of norm at most `m/l`. -/
theorem exists_short_dual (hS : S.PosDef) {l : ℝ} (hl : 0 < l)
    (h : ∀ z : ι → ℤ, z ≠ 0 → l ^ 2 ≤ quad S fun i => (z i : ℝ)) :
    ∃ W : Matrix ι ι ℤ, W.det ≠ 0 ∧ ∀ i, l ^ 2 * quad S⁻¹ (fun j => (W i j : ℝ)) ≤ Fintype.card ι ^ 2 := by
  have hu := hS.isUnit_det
  rcases le_or_gt (Fintype.card ι) 1 with hm | hm
  · have := Fintype.card_le_one_iff_subsingleton.1 hm
    refine ⟨1, by simp, fun i => ?_⟩
    have : Unique ι := uniqueOfSubsingleton i
    obtain rfl : i = default := Subsingleton.elim ..
    have generator := h 1 one_ne_zero
    have diag_pos := hS.diag_pos (i := default)
    simp [quad_apply, mulVec, dotProduct] at generator ⊢
    rwa [mul_inv_le_iff₀ diag_pos, one_mul]
  have tail {T : Matrix ι ι ℝ} (hT : T.PosDef) :
      (formLaw T 0).prob {z | 3 / 4 * Fintype.card ι ≤ quad T fun i => (z i : ℝ)} ≤ 1 / 8 :=
    (formLaw_quad_tail_two hT _).trans (by logs)
  set c := 3 * l ^ 2 / (4 * Fintype.card ι) with hc
  have c0 : 0 < c := by positivity
  refine exists_det_ne_of_pr (A := {y | l ^ 2 * quad S⁻¹ (fun j => (y j : ℝ)) ≤ Fintype.card ι ^ 2})
    (hS.inv.smul c0) (θ := (4 / 3) ^ 2) (by norm_num) ?_
  rw [Matrix.inv_smul_of_ne c0.ne', nonsing_inv_nonsing_inv _ hu, smul_smul, sqrt_sq (by norm_num)]
  have hT := hS.smul (a := ((4 / 3) ^ 2)⁻¹ * c⁻¹) (by positivity)
  have mass_pos := formMass_pos hT 0
  have nonzero := (PMF.pr_mono _ (A := {0}ᶜ) fun z hz => ?_).trans (tail hT)
  · have long := (PMF.pr_mono _ (A := {y | l ^ 2 * quad S⁻¹ (fun j => (y j : ℝ)) ≤ Fintype.card ι ^ 2}ᶜ)
      fun z hz => ?_).trans (tail (hS.inv.smul c0))
    · rw [formLaw, pr_gaussianLaw_compl (gaussSummable_form hT 0) (by simp [quad_apply]), ← formMass,
        div_le_iff₀ mass_pos] at nonzero
      linarith
    · rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
      rw [Set.mem_ofPred_eq, map_smul, Pi.smul_apply, smul_eq_mul, hc, div_mul_eq_mul_div (3 * l ^ 2),
        le_div_iff₀ (by positivity)]
      linarith
  · rw [Set.mem_ofPred_eq, map_smul, Pi.smul_apply, smul_eq_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h z hz) (by positivity))
    rw [hc]
    field_simp

end QL

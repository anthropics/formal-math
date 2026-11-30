/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Reduce.Gram.Profile
public import QLStatement.Base.Routines.Reduce
public import QL.LinAlg.Gram.Definite
public import QL.LinAlg.Gram.Triangular

/-! # Size reduction (P01 Lemma A.1)

An integer matrix `N`, lower triangular with ones on the diagonal, makes all `|μⱼᵢ| ≤ 1/2` in the basis with Gram
matrix `N Γ Nᵀ` and keeps the Gram-Schmidt norms. -/

public section

namespace QL

open Matrix

variable {K : Type*} [Field K] [LinearOrder K] [FloorRing K]

theorem sizeRed_lower : ∀ {n : ℕ} (Γ : Matrix (Fin n) (Fin n) K) {i l : Fin n}, i < l → sizeRed Γ i l = 0
  | 0, _, i, _, _ => i.elim0
  | n + 1, Γ, i, l, h => by
    induction l using Fin.cases with
    | zero => exact absurd h (Fin.not_lt_zero i)
    | succ l' =>
      induction i using Fin.cases with
      | zero => simp [sizeRed]
      | succ i' => simpa [sizeRed] using sizeRed_lower (schur Γ) (Fin.succ_lt_succ_iff.mp h)

theorem sizeRed_diag : ∀ {n : ℕ} (Γ : Matrix (Fin n) (Fin n) K) (i : Fin n), sizeRed Γ i i = 1
  | 0, _, i => i.elim0
  | n + 1, Γ, i => by
    induction i using Fin.cases with
    | zero => simp [sizeRed]
    | succ i' => simpa [sizeRed] using sizeRed_diag (schur Γ) i'

theorem isLowerUnitriangular_sizeRed {n : ℕ} (Γ : Matrix (Fin n) (Fin n) K) : (sizeRed Γ).IsLowerUnitriangular :=
  ⟨fun _ _ => sizeRed_lower Γ, sizeRed_diag Γ⟩

theorem det_sizeRed {n : ℕ} (Γ : Matrix (Fin n) (Fin n) K) : (sizeRed Γ).det = 1 := (isLowerUnitriangular_sizeRed Γ).det

theorem gsSq_sizeRed {n : ℕ} {Γ : Matrix (Fin n) (Fin n) K} (h0 : ∀ i, gsSq Γ i ≠ 0) (i : Fin n) :
    gsSq (rowsGram Γ (sizeRed Γ)) i = gsSq Γ i :=
  gsSq_rowsGram_unitri h0 (isLowerUnitriangular_sizeRed Γ) i

variable [IsStrictOrderedRing K] in
theorem isSizeReduced_sizeRed : ∀ {n : ℕ} {Γ : Matrix (Fin n) (Fin n) K}, (∀ i, gsSq Γ i ≠ 0) →
    IsSizeReduced (rowsGram Γ (sizeRed Γ))
  | 0, _, _, j, _ => j.elim0
  | n + 1, Γ, h0, j, i => by
    have hN : ∀ l : Fin n, (sizeRed Γ).map (Int.castRingHom K) 0 l.succ = 0 := fun l => by simp [sizeRed]
    have ha : (sizeRed Γ).map (Int.castRingHom K) 0 0 = 1 := by simp [sizeRed]
    induction j using Fin.cases with
    | zero => simp
    | succ j' =>
      induction i using Fin.cases with
      | zero =>
        rw [rowsGram_eq, gsMu_conj_lower_zero _ _ hN (by rw [ha]; exact one_ne_zero) (h0 0), ha, div_one]
        simpa [sizeRed, neg_add_eq_sub] using abs_sub_round (∑ k, (sizeRed (schur Γ) j' k : K) * gsMu Γ k.succ 0)
      | succ i' =>
        rw [rowsGram_eq, gsMu_succ_succ, schur_conj_lower _ _ hN (by rw [ha]; exact one_ne_zero) (h0 0),
          show ((sizeRed Γ).map (Int.castRingHom K)).submatrix Fin.succ Fin.succ =
            (sizeRed (schur Γ)).map (Int.castRingHom K) by ext; simp [sizeRed], ← rowsGram_eq]
        exact isSizeReduced_sizeRed (fun k => h0 k.succ) j' i'

omit [FloorRing K]

variable [IsStrictOrderedRing K] [StarRing K] [TrivialStar K] {n : ℕ} {G : Matrix (Fin n) (Fin n) K}

open Finset

/-- `‖b_k‖² ≤ ‖b̃_k‖² + (1/4) ∑_(i < k) ‖b̃_i‖²` in a size-reduced basis. -/
theorem IsSizeReduced.diag_le (h : IsSizeReduced G) (hG : G.PosDef) (k : Fin n) :
    G k k ≤ gsSq G k + 1 / 4 * ∑ i ∈ Iio k, gsSq G i := by
  have e : G k k = quad G (Pi.single k 1) := by simp [quad_apply]
  have c (i) : gsCenter G (Pi.single k 1) i = -gsMu G k i := by simp [gsCenter, Pi.single_apply]
  have le (i) : gsSq G i * ((Pi.single k 1 : Fin n → K) i - gsCenter G (Pi.single k 1) i) ^ 2 ≤
      (if i = k then gsSq G k else 0) + if i < k then 1 / 4 * gsSq G i else 0 := by
    rcases lt_trichotomy i k with l | rfl | l
    · have := sq_le_sq' (abs_le.1 (h k i)).1 (abs_le.1 (h k i)).2
      simp only [c, l, l.ne, Pi.single_eq_of_ne l.ne, ite_true, ite_false]
      nlinarith [gsSq_pos hG i]
    · simp [c, gsMu_eq_zero G le_rfl]
    · simp [c, gsMu_eq_zero G l.le, l.ne', l.not_gt]
  rw [e, quad_eq_sum_gsSq hG]
  refine (sum_le_sum fun i _ => le i).trans_eq ?_
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), ← sum_filter, mul_sum, filter_gt_eq_Iio]

/-- A size-reduced basis vector is not longer than the Gram-Schmidt vectors up to it together. -/
theorem diag_le_sum_Iic_gsSq (hG : G.PosDef) (h : IsSizeReduced G) (k : Fin n) :
    G k k ≤ ∑ i ∈ Iic k, gsSq G i :=
  (h.diag_le hG k).trans (add_quarter_sum_le_sum (fun i => (gsSq_pos hG i).le) k)

/-- A size-reduced basis vector is not longer than all Gram-Schmidt vectors together. -/
theorem diag_le_sum_gsSq (hG : G.PosDef) (h : IsSizeReduced G) (k : Fin n) :
    G k k ≤ ∑ i, gsSq G i :=
  (diag_le_sum_Iic_gsSq hG h k).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (gsSq_pos hG i).le)

/-- The vectors of a size-reduced basis are at most `√n` times as long as the longest Gram-Schmidt vector. -/
theorem IsSizeReduced.diag_le_mul (h : IsSizeReduced G) (hG : G.PosDef) {r : K} (le : ∀ i, gsSq G i ≤ r)
    (k : Fin n) : G k k ≤ n * r := by
  simpa using (diag_le_sum_gsSq hG h k).trans (sum_le_card_nsmul _ _ _ fun i _ => le i)

end QL

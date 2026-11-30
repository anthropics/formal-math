/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Hermite.Basic
import QL.LinAlg.Tensor.Exterior
import QL.LinAlg.Gram.Hadamard

/-! # The entries of a Hermite normal form are bounded by its Gram determinant (P01 Lemma C.1 (a)) -/

public section

namespace QL

open Matrix

variable {g ν : ℕ} {T : Matrix (Fin g) (Fin ν) ℤ} {j : Fin g → Fin ν} {d : ℝ}

/-- P01, proof of Lemma C.1 (a), first sentence: every minor of order `g` is at most `d` in absolute value. -/
private theorem abs_minor_le (hd : 0 ≤ d) (e : d ^ 2 = (T * Tᵀ).det) (s : Fin g → Fin ν) :
    |((T.submatrix id s).det : ℝ)| ≤ d :=
  abs_le_of_sq_le_sq' (e ▸ mod_cast sq_minor_le T s) hd |> abs_le.2

/-- P01, proof of Lemma C.1 (a), third sentence (Cramer's rule): the coefficients are minors divided by `Δ₀`. -/
private theorem IsHNFWith.eq_sum_minor_div (h : IsHNFWith T j) (i : Fin g) (k : Fin ν) : (T i k : ℝ) =
    ∑ l, T i (j l) * ((T.submatrix id (Function.update j l k)).det / (T.submatrix id j).det : ℝ) := by
  have minor_ne : ((T.submatrix id j).det : ℝ) ≠ 0 := mod_cast h.minor_pos.ne'
  have cramer_eq (l) : cramer (T.submatrix id j) (T.col k) l = (T.submatrix id (Function.update j l k)).det := by
    rw [cramer_apply]
    congr 1
    ext a b
    by_cases e : b = l <;> simp [e]
  simp only [← mul_div_assoc, ← Finset.sum_div, eq_div_iff minor_ne, ← cramer_eq]
  exact_mod_cast (mul_comm ..).trans (congrFun (mulVec_cramer (T.submatrix id j) (T.col k)) i).symm

/-- P01, proof of Lemma C.1 (a), for `T` in Hermite normal form whose rows span a lattice of determinant `d`. -/
theorem IsHNF.abs_cast_le (h : IsHNF T) (hd : 0 ≤ d) (e : d ^ 2 = (T * Tᵀ).det) (i : Fin g) (k : Fin ν) :
    |(T i k : ℝ)| ≤ g * d ^ 2 := by
  obtain ⟨j, h⟩ := h.exists_with
  have one_le : (1 : ℝ) ≤ (T.submatrix id j).det := mod_cast h.minor_pos
  have minor_le := (le_abs_self _).trans (abs_minor_le hd e j)
  have pivot_column (l) : |(T i (j l) : ℝ)| ≤ d := by
    have pivot_le : T l (j l) ≤ (T.submatrix id j).det := h.prod_pivot ▸
      Int.le_of_dvd (Finset.prod_pos fun l _ => h.pos l) (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))
    exact le_trans (mod_cast (h.abs_le_pivot i l).trans pivot_le) minor_le
  by_cases hk : k ∈ Set.range j
  · obtain ⟨l, rfl⟩ := hk
    exact (pivot_column l).trans ((le_self_pow₀ (one_le.trans minor_le) two_ne_zero).trans
      (le_mul_of_one_le_left (sq_nonneg d) (Nat.one_le_cast.2 i.pos)))
  rw [h.eq_sum_minor_div]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (d ^ 2) fun l _ => ?_).trans_eq (by simp))
  rw [abs_mul, abs_div, abs_of_pos (one_pos.trans_le one_le), sq]
  exact mul_le_mul (pivot_column l) ((div_le_self (abs_nonneg _) one_le).trans (abs_minor_le hd e _)) (by positivity) hd

/-- P01 Lemma C.1 (a): the entries are at most `g d²`, where `d² = det (T Tᵀ)`. -/
theorem IsHNF.abs_apply_le (h : IsHNF T) (i : Fin g) (k : Fin ν) : |T i k| ≤ g * (T * Tᵀ).det := by
  have nonneg : (0 : ℝ) ≤ (T * Tᵀ).det := mod_cast T.int_det_mul_transpose_mem_Icc.1
  exact_mod_cast (h.abs_cast_le (Real.sqrt_nonneg _) (Real.sq_sqrt nonneg) i k).trans_eq
    (congrArg _ (Real.sq_sqrt nonneg))

end QL

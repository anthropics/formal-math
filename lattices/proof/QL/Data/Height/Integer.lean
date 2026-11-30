/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.LinAlg.Form.Integer
public import QL.Data.Height.Matrix
import QL.LinAlg.Det.Entries
import QL.Num.Special.Exp
import QL.Comb.Sums
import QL.LinAlg.Matrix.Dot

/-! # The bit lengths of determinants, inverses and dual norms of integer matrices are linear in those of the data -/

public section

namespace QL.IntMatrix

open Matrix

variable {ι : Type} [Fintype ι] [Enumeration ι] [Enc ι]

theorem sum_abs_le (y : ι → ℤ) : ∑ j, |(y j : ℚ)| ≤ 2 ^ leafCount y :=
  calc _ ≤ ∏ j, (1 + |(y j : ℚ)|) :=
        (le_add_of_nonneg_left zero_le_one).trans (Finset.one_add_sum_le_prod_one_add fun _ _ => abs_nonneg _)
    _ ≤ ∏ j, 2 ^ leafCount (y j) := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ =>
        mod_cast (add_comm ..).trans_le (Int.add_one_le_of_lt (abs_lt_two_pow_leafCount (y j)))
    _ ≤ _ := (Finset.prod_pow_eq_pow_sum ..).trans_le (pow_le_pow_right₀ one_le_two (finsetSum_leafCount_le y))

variable [DecidableEq ι]

private theorem abs_det_le_of {A G : Matrix ι ι ℤ} (h : ∀ i, ∑ j, |(A i j : ℚ)| ≤ 2 ^ leafCount (G i)) :
    |(A.det : ℚ)| ≤ 2 ^ leafCount G := by
  rw [Int.cast_det]
  exact (abs_det_le_two_pow_sum h).trans (pow_le_pow_right₀ one_le_two (finsetSum_leafCount_le G.row))

theorem abs_det_le (G : Matrix ι ι ℤ) : |(G.det : ℚ)| ≤ 2 ^ leafCount G := abs_det_le_of fun i => sum_abs_le (G i)

theorem natAbs_det_le (G : Matrix ι ι ℤ) : G.det.natAbs ≤ 2 ^ leafCount G := by
  have := abs_det_le G
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
  exact_mod_cast this

theorem abs_inv_le (G : Matrix ι ι ℤ) (i j : ι) : |(ratM G)⁻¹ i j| ≤ 2 ^ leafCount G := by
  have h : |(G.adjugate i j : ℚ)| ≤ 2 ^ leafCount G := adjugate_apply G i j ▸ abs_det_le_of fun k => by
    rcases eq_or_ne k j with rfl | e
    · simpa [Pi.single_apply, apply_ite] using one_le_pow₀ one_le_two
    · simpa [updateRow_ne e] using sum_abs_le (G k)
  rw [inv_map_eq_smul_adjugate, Matrix.smul_apply, smul_eq_mul, abs_mul, eq_intCast]
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) h
  rcases eq_or_ne G.det 0 with e | e
  · simp [e]
  · rw [abs_inv]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs e)

omit [Enumeration ι] [Enc ι] in
/-- The determinant clears the denominators of the inverse. -/
theorem den_le_of_inv {G : Matrix ι ι ℤ} {d : ℕ} (hd : 0 < d) {x : ℚ} {z : ℤ} (h : d * x = (G.det : ℚ)⁻¹ * z) :
    x.den ≤ d * max G.det.natAbs 1 := by
  rcases eq_or_ne G.det 0 with e | e
  · exact (Rat.den_le_of_mul_eq (z := 0) hd (by simpa [e] using h)).trans (Nat.le_mul_of_pos_right _ (by simp))
  · refine (Rat.den_le_of_mul_eq (d := d * G.det.natAbs) (z := G.det.sign * z) (by positivity) ?_).trans
      (Nat.mul_le_mul_left _ (le_max_left ..))
    have : (G.det.natAbs : ℚ) = G.det.sign * G.det := by
      rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_mul]
    push_cast
    rw [mul_right_comm, h, this]
    field_simp

theorem max_det_le (G : Matrix ι ι ℤ) : max G.det.natAbs 1 ≤ 2 ^ leafCount G :=
  max_le (natAbs_det_le G) Nat.one_le_two_pow

theorem abs_bilin_inv_le (G : Matrix ι ι ℤ) (y y' : ι → ℤ) :
    |(ratM G)⁻¹.bilin (ratV y) (ratV y')| ≤ 2 ^ (leafCount G + leafCount y + leafCount y') := by
  rw [bilin_apply]
  refine (abs_dotProduct_le _ (b := 2 ^ leafCount y' * 2 ^ leafCount G) fun i => ?_).trans ?_
  · rw [mulVec, dotProduct_comm]
    exact (abs_dotProduct_le _ (abs_inv_le G i)).trans (by gcongr; exact sum_abs_le y')
  · exact (mul_le_mul_of_nonneg_right (sum_abs_le y) (by positivity)).trans_eq (by ring)

theorem den_bilin_inv_le (G : Matrix ι ι ℤ) (y y' : ι → ℤ) :
    ((ratM G)⁻¹.bilin (ratV y) (ratV y')).den ≤ 2 ^ leafCount G :=
  (den_le_of_inv (d := 1) (z := y ⬝ᵥ G.adjugate *ᵥ y') one_pos (by
    rw [bilin_apply, inv_map_eq_smul_adjugate, smul_mulVec, ← castVec_mulVec, dotProduct_smul, castVec_dotProduct]
    simp)).trans
    ((one_mul _).trans_le (max_det_le G))

theorem ht_inv (G : Matrix ι ι ℤ) : Ht (leafCount G) (ratM G)⁻¹ := by
  rcases eq_or_ne G.det 0 with e | e
  · exact .of_int fun j k => ⟨⟨0, by simp [inv_map_eq_smul_adjugate, e]⟩, abs_inv_le ..⟩
  refine ht_rat.2
    ⟨_, Int.natAbs_pos.2 e, natAbs_det_le G, fun j k => ⟨⟨G.det.sign * G.adjugate j k, ?_⟩, abs_inv_le ..⟩⟩
  rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, inv_map_eq_smul_adjugate, Matrix.smul_apply, smul_eq_mul,
    eq_intCast, Int.cast_mul,
    Int.cast_mul, mul_assoc, mul_inv_cancel_left₀ (Int.cast_ne_zero.2 e)]
  rfl

end QL.IntMatrix

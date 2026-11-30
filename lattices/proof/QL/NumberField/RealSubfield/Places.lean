/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.NumberField.RealSubfield.Integers

/-! # Coordinates of `E_ℝ`; rounding to `𝓞_N` (P01 Lemma 15.2 (c), (C.1)) -/

public section

namespace QL

open NumberField Module

variable {k : ℕ}

theorem abs_theta_le_thetaSq (v : Place (EN k)) (j : ℕ) : |v (theta k j)| ≤ thetaSq j := by
  obtain ⟨i, -, hi⟩ := exists_place_cheb k v
  unfold theta thetaSq
  split_ifs
  · simp
  · rw [hi, abs_mul, abs_two]
    exact mul_le_of_le_one_right two_pos.le (Real.abs_cos_le_one _)

/-- Lemma 15.2 (a): `|θ_{j,v}| ≤ 2`. -/
theorem abs_theta_le (v : Place (EN k)) (j : ℕ) : |v (theta k j)| ≤ 2 :=
  (abs_theta_le_thetaSq v j).trans (mod_cast thetaSq_le j)

theorem mean_theta_mul (i j : Fin (2 ^ k)) :
    mean (fun v : Place (EN k) => v (theta k i) * v (theta k j)) = if i = j then (thetaSq i : ℝ) else 0 := by
  simp only [← map_mul, ← tr_eq_mean, tr_theta_mul]
  split_ifs <;> simp

theorem mean_mul_theta (x : Place (EN k) → ℝ) (j : Fin (2 ^ k)) :
    mean (fun v => x v * v (theta k j)) = thetaSq j * coordR x j := by
  rw [coordR, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (thetaSq_pos j).ne')]

theorem coordR_sum (c : Fin (2 ^ k) → ℝ) : coordR (fun v => ∑ j, c j * v (theta k j)) = c := by
  ext j
  simp [coordR, Finset.sum_mul, mean_sum, mul_assoc, mean_mul_left, mean_theta_mul, (thetaSq_pos j).ne']

theorem sum_coordR (x : Place (EN k) → ℝ) (v : Place (EN k)) : ∑ j, coordR x j * v (theta k j) = x v := by
  let A : Matrix (Place (EN k)) (Fin (2 ^ k)) ℝ := .of fun v j => v (theta k j)
  have hA (c) : A.mulVecLin c = fun v => ∑ j, c j * v (theta k j) := by
    ext; simp [A, Matrix.mulVec, dotProduct, mul_comm]
  obtain ⟨c, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.mulVecLin)
    (by simp [card_place])).1 (Function.LeftInverse.injective (g := coordR) fun c => hA c ▸ coordR_sum c) x
  rw [hA, coordR_sum]

theorem coordR_place (x : EN k) (j : Fin (2 ^ k)) : coordR (fun v => v x) j = coord x j := by
  simp [coordR, coord_eq_tr, tr_eq_mean]

theorem map_eq_sum_coord (v : Place (EN k)) (x : EN k) : v x = ∑ j, (coord x j : ℝ) * v (theta k j) := by
  simpa [coordR_place] using (sum_coordR (fun v => v x) v).symm

theorem mean_mul_eq_sum (x y : Place (EN k) → ℝ) :
    mean (fun v => x v * y v) = ∑ j : Fin (2 ^ k), thetaSq j * (coordR x j * coordR y j) := by
  conv_lhs => enter [1, v]; rw [← sum_coordR y v, Finset.mul_sum]
  rw [mean_sum]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [mul_left_comm (x _)]
    rw [mean_mul_left, mean_mul_theta]
    ring

/-- (C.1), first inequality. -/
theorem abs_coordR_le {x : Place (EN k) → ℝ} {c : ℝ} (h : ∀ v, |x v| ≤ c) (j : Fin (2 ^ k)) : |coordR x j| ≤ 2 * c := by
  have term_le (v) : |x v * v (theta k j)| ≤ c * thetaSq j :=
    abs_mul (x v) _ ▸ mul_le_mul (h v) (abs_theta_le_thetaSq v j) (abs_nonneg _) ((abs_nonneg _).trans (h v))
  have pos : (0 : ℝ) < thetaSq j := Nat.cast_pos.2 (thetaSq_pos j)
  have nonneg : 0 ≤ c := (abs_nonneg _).trans (h (Classical.arbitrary _))
  refine le_trans ?_ (show c ≤ 2 * c by linarith)
  rw [coordR, abs_div, abs_of_pos pos, div_le_iff₀ pos]
  exact abs_le.2 ⟨le_mean_of_le fun v => (abs_le.1 (term_le v)).1, mean_le_of_le fun v => (abs_le.1 (term_le v)).2⟩

/-- Proof of Lemma 15.2 (c): `∑_(j < N) |θ_(j,v)| ≤ 1 + 2 (N - 1)`. -/
private theorem sum_abs_theta_le_pred (v : Place (EN k)) : ∑ j : Fin (2 ^ k), |v (theta k j)| ≤ 1 + 2 * (2 ^ k - 1) :=
  calc _ ≤ ∑ j : Fin (2 ^ k), (thetaSq j : ℝ) := Finset.sum_le_sum fun j _ => abs_theta_le_thetaSq v j
    _ = _ := by
      rw [← Nat.cast_sum, sum_thetaSq, Nat.cast_pred (by positivity)]
      push_cast
      ring

/-- The estimate in the proof of Lemma 15.2 (c): `|x_v| ≤ c ∑_j |θ_(j,v)| ≤ (2N - 1) c` if all `|x_j| ≤ c`; it gives the
second inequality of (C.1). -/
theorem abs_le_of_coordR {x : Place (EN k) → ℝ} {c : ℝ} (h : ∀ j, |coordR x j| ≤ c) (v : Place (EN k)) :
    |x v| ≤ (2 * 2 ^ k - 1) * c :=
  have nonneg : 0 ≤ c := (abs_nonneg _).trans (h 0)
  calc |x v| = |∑ j, coordR x j * v (theta k j)| := by rw [sum_coordR]
    _ ≤ ∑ j : Fin (2 ^ k), c * |v (theta k j)| := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_right (h j) (abs_nonneg _)))
    _ ≤ c * (1 + 2 * (2 ^ k - 1)) := Finset.mul_sum _ _ c ▸ mul_le_mul_of_nonneg_left (sum_abs_theta_le_pred v) nonneg
    _ = _ := by ring

theorem abs_coord_le {x : EN k} {c : ℝ} (h : ∀ v : Place (EN k), |v x| ≤ c) (j : Fin (2 ^ k)) :
    |(coord x j : ℝ)| ≤ 2 * c := coordR_place x j ▸ abs_coordR_le h j

theorem abs_le_of_coord {x : EN k} {c : ℝ} (h : ∀ j, |(coord x j : ℝ)| ≤ c) (v : Place (EN k)) :
    |v x| ≤ (2 * 2 ^ k - 1) * c := abs_le_of_coordR (x := fun v => v x) (fun j => (coordR_place x j).symm ▸ h j) v

private theorem abs_sub_ofCoord_le {x : Place (EN k) → ℝ} {z : Fin (2 ^ k) → ℤ} {c : ℝ}
    (hz : ∀ j, |coordR x j - z j| ≤ c) (v : Place (EN k)) :
    |x v - v (ofCoord fun j => (z j : ℚ))| ≤ (2 * 2 ^ k - 1) * c := by
  refine abs_le_of_coordR (x := fun v => x v - v (ofCoord fun j => (z j : ℚ))) (fun j => ?_) v
  have coord_eq := coordR_place (ofCoord fun j => (z j : ℚ)) j
  simp only [coordR, coord_ofCoord, Rat.cast_intCast, sub_mul, mean_sub, sub_div] at coord_eq hz ⊢
  exact coord_eq ▸ hz j

/-- PAPER. P01 Lemma 15.2 (c), for any choice `z` of nearest integers. -/
theorem abs_sub_round_le (x : Place (EN k) → ℝ) {z : Fin (2 ^ k) → ℤ} (hz : ∀ j, |coordR x j - z j| ≤ 1 / 2) :
    IsIntegral ℤ (ofCoord fun j => (z j : ℚ)) ∧ ∀ v, |x v - v (ofCoord fun j => (z j : ℚ))| ≤ 2 ^ k :=
  ⟨isIntegral_iff_coord.2 fun j => ⟨z j, by simp⟩, fun v => (abs_sub_ofCoord_le hz v).trans (by linarith)⟩

/-- Second remark after D.2: rounding approximations `a_j` of the coordinates of `F` with errors of at most `1/2` gives
`y` with `|F_v - y_v| ≤ 2 N`. -/
theorem abs_sub_round_approx_le {F : Place (EN k) → ℝ} {a : Fin (2 ^ k) → ℚ}
    (ha : ∀ j, |a j - coordR F j| ≤ 1 / 2) (v : Place (EN k)) :
    |F v - v (ofCoord fun j => (round (a j) : ℚ))| ≤ 2 * 2 ^ k := by
  have err j : |coordR F j - round (a j)| ≤ 1 :=
    calc |coordR F j - round (a j)| ≤ |coordR F j - a j| + |(a j : ℝ) - round (a j)| := abs_sub_le ..
      _ ≤ 1 / 2 + 1 / 2 := by
          gcongr
          · exact (abs_sub_comm ..).trans_le (ha j)
          · simpa using (Rat.cast_le (K := ℝ)).2 (abs_sub_round (a j))
      _ = 1 := by norm_num
  exact (abs_sub_ofCoord_le err v).trans (by linarith)

theorem isIntegral_roundInt (x : EN k) : IsIntegral ℤ (roundInt x) :=
  isIntegral_iff_coord.2 fun j => ⟨round (coord x j), by simp [roundInt]⟩

theorem abs_sub_roundInt_le (x : EN k) (v : Place (EN k)) : |v x - v (roundInt x)| ≤ 2 ^ k :=
  (abs_sub_round_le (fun v => v x) fun j => by
    rw [coordR_place, ← Rat.round_cast (α := ℝ)]; exact abs_sub_round _).2 v

end QL

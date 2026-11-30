/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Three.Descent
public import QL.P01.DescentSetup.Signs
import QL.Data.Algebra.Place

/-! # The approximations in Lemma 22.18 (second remark after Definition D.2) -/

public section

namespace QL.Descent

open Real Matrix

variable {k : ℕ} {ι : Type}

private theorem abs_mul_sub_mul_le (x x' y y' : ℝ) : |x' * y' - x * y| ≤ |x' - x| * |y'| + |x| * |y' - y| := by
  rw [← abs_mul, ← abs_mul, show x' * y' - x * y = (x' - x) * y' + x * (y' - y) by ring]
  exact abs_add_le ..

section
variable {R ℓ : ℕ} {d : Fin R → EN k × (ι → EN k)} {σ : Fin (2 ^ k) ≃ Place (EN k)}
  {t : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℚ} {r : Fin R → Fin (2 ^ k) → ℚ} {e Y : ℝ}

/-- `|x_v| ≤ 2 Y` if the absolute values of the coordinates of `x` add up to at most `Y`. -/
private theorem abs_place_le {x : EN k} (hx : ∑ j, |(coord x j : ℝ)| ≤ Y) (v : Place (EN k)) : |v x| ≤ 2 * Y := by
  rw [map_eq_sum_coord v x]
  refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans (Finset.sum_le_sum fun j _ => ?_)
    ((Finset.mul_sum ..).ge.trans (mul_le_mul_of_nonneg_left hx zero_le_two)))
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_theta_le v j) (abs_nonneg _)

variable (small : e ≤ 1) (basis : ∀ j v, |t j v - σ v (theta k j)| ≤ e) (roots : ∀ l v, |r l v - √(σ v (d l).1)| ≤ e)
  (first : ∀ l, ∑ j, |(coord (d l).1 j : ℝ)| ≤ Y) (second : ∀ l a, ∑ j, |(coord ((d l).2 a) j : ℝ)| ≤ Y)
include small basis roots first second

/-- The size of a number `2^ℓ h_(l,v)^(1/2) u_(l,v)(e_a)`, and the error of its approximation. -/
private theorem terms_spec (l a v) : |2 ^ ℓ * (√(σ v (d l).1) * σ v ((d l).2 a))| ≤ 2 ^ ℓ * (4 * (1 + Y) ^ 2) ∧
    |terms ℓ d t r l a v - 2 ^ ℓ * (√(σ v (d l).1) * σ v ((d l).2 a))| ≤ 2 ^ ℓ * (2 * (1 + Y) ^ 2 * e) := by
  have e_nonneg : 0 ≤ e := (abs_nonneg _).trans (roots l v)
  have Y_nonneg : 0 ≤ Y := le_trans (by positivity) (first l)
  have root : |√(σ v (d l).1)| ≤ 2 * Y + 1 := by
    rw [abs_of_nonneg (sqrt_nonneg _), sqrt_le_left (by positivity)]
    nlinarith [le_of_abs_le (abs_place_le (first l) (σ v))]
  have value := abs_place_le (second l a) (σ v)
  set u : ℝ := ∑ j, coord ((d l).2 a) j * t j v with hu
  have error : |u - σ v ((d l).2 a)| ≤ Y * e := by
    rw [hu, map_eq_sum_coord (σ v), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans (Finset.sum_le_sum fun j _ => ?_)
      ((Finset.sum_mul ..).ge.trans (mul_le_mul_of_nonneg_right (second l a) e_nonneg)))
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (basis j v) (abs_nonneg _)
  have size : |u| ≤ 3 * Y := by nlinarith [abs_sub_abs_le_abs_sub u (σ v ((d l).2 a))]
  have product : |r l v * u - √(σ v (d l).1) * σ v ((d l).2 a)| ≤ 2 * (1 + Y) ^ 2 * e :=
    calc _ ≤ e * (3 * Y) + (2 * Y + 1) * (Y * e) := (abs_mul_sub_mul_le ..).trans (by gcongr; exact roots l v)
      _ ≤ _ := by nlinarith
  constructor
  · rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [mul_le_mul root value (abs_nonneg _) (by positivity)]
  · rw [terms]
    push_cast
    rw [← hu, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    gcongr

/-- Second remark after Definition D.2: the errors of the approximations of the coordinates. -/
private theorem abs_coord_sub_le (s : Fin R → Bool) (a : ι) (j : Fin (2 ^ k)) :
    |(t j ⬝ᵥ signedSum (terms ℓ d t r) s a / (2 ^ k * thetaSq j) : ℚ) -
      coordR (fun v => ∑ l, sgn (s l) * (2 ^ ℓ * (√(v (d l).1) * v ((d l).2 a)))) j| ≤
        10 * (R * 2 ^ ℓ * (1 + Y) ^ 2) * e := by
  have e_nonneg : 0 ≤ e := (abs_nonneg _).trans (basis j j)
  have sign l (x : ℝ) : |sgn (s l) * x| = |x| := by unfold sgn; split <;> simp
  have cast l : ((if s l then 1 else -1 : ℚ) : ℝ) = sgn (s l) := by unfold sgn; split <;> simp
  have sum {x : Fin R → ℝ} {c : ℝ} (h : ∀ l, |x l| ≤ c) : |∑ l, sgn (s l) * x l| ≤ R * c :=
    (Finset.abs_sum_le_sum_abs ..).trans
      ((Finset.sum_le_card_nsmul _ _ c fun l _ => (sign l _).trans_le (h l)).trans_eq (by simp))
  set F := fun v : Place (EN k) => ∑ l, sgn (s l) * (2 ^ ℓ * (√(v (d l).1) * v ((d l).2 a)))
  have size v : |F (σ v)| ≤ R * (2 ^ ℓ * (4 * (1 + Y) ^ 2)) :=
    sum fun l => (terms_spec small basis roots first second l a v).1
  have error v : |signedSum (terms ℓ d t r) s a v - F (σ v)| ≤ R * (2 ^ ℓ * (2 * (1 + Y) ^ 2 * e)) := by
    refine le_of_eq_of_le (congrArg _ ?_) (sum fun l => (terms_spec small basis roots first second l a v).2)
    simp only [signedSum, F, mul_sub, Finset.sum_sub_distrib, Rat.cast_sum, Rat.cast_mul, cast]
  have entry v : |(t j v : ℝ)| ≤ 3 := by
    linarith [abs_sub_abs_le_abs_sub (t j v : ℝ) (σ v (theta k j)), basis j v, abs_theta_le (σ v) j]
  have product v : |signedSum (terms ℓ d t r) s a v * t j v - F (σ v) * σ v (theta k j)| ≤
      10 * (R * 2 ^ ℓ * (1 + Y) ^ 2) * e :=
    calc _ ≤ R * (2 ^ ℓ * (2 * (1 + Y) ^ 2 * e)) * 3 + R * (2 ^ ℓ * (4 * (1 + Y) ^ 2)) * e :=
          (abs_mul_sub_mul_le ..).trans (by gcongr; exacts [error v, entry v, size v, basis j v])
      _ = _ := by ring
  have one_le : (1 : ℝ) ≤ thetaSq j := mod_cast thetaSq_pos j
  rw [coordR, mean, ← σ.sum_comp, finrank_EN, div_div, dotProduct_comm, dotProduct]
  push_cast
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, div_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun v _ => product v).trans ?_)
  rw [Finset.card_fin, nsmul_eq_mul, mul_comm, abs_of_pos (by positivity)]
  push_cast
  gcongr
  exact le_mul_of_one_le_right (by positivity) one_le

end

/-- Second remark after Definition D.2: with `digits ℓ d` binary places the errors are at most `1/2`. -/
theorem abs_coord_sub_le_half [Fintype ι] [DegreeFacts] [Part3.Apps] {R : ℕ} (ℓ : ℕ) (d : Fin R → EN k × (ι → EN k))
    (s : Fin R → Bool) (a : ι) (j : Fin (2 ^ k)) :
    let t := basisTable k (digits ℓ d)
    |(t j ⬝ᵥ signedSum (terms ℓ d t fun l => rootRow (digits ℓ d) (d l).1) s a / (2 ^ k * thetaSq j) : ℚ) -
      coordR (fun v => ∑ l, sgn (s l) * (2 ^ ℓ * (√(v (d l).1) * v ((d l).2 a)))) j| ≤ 1 / 2 := by
  set Y : ℚ := ∑ l, ∑ j, (|coord (d l).1 j| + ∑ a, |coord ((d l).2 a) j|)
  have part l : ∑ j, (|coord (d l).1 j| + ∑ a, |coord ((d l).2 a) j|) ≤ Y :=
    Finset.single_le_sum (f := fun l => ∑ j, (|coord (d l).1 j| + ∑ a, |coord ((d l).2 a) j|))
      (fun _ _ => by positivity) (Finset.mem_univ l)
  have first l : ∑ j, |coord (d l).1 j| ≤ Y :=
    (Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (by positivity)).trans (part l)
  have second l a : ∑ j, |coord ((d l).2 a) j| ≤ Y :=
    (Finset.sum_le_sum fun j _ => (Finset.single_le_sum (f := fun a => |coord ((d l).2 a) j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans (le_add_of_nonneg_left (abs_nonneg _))).trans (part l)
  have enough : (20 * R * (1 + Y) ^ 2 : ℝ) ≤ 2 ^ Nat.clog 2 ⌈20 * R * (1 + Y) ^ 2⌉₊ :=
    mod_cast (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_pow_clog one_lt_two _))
  have places : digits ℓ d = ℓ + Nat.clog 2 ⌈20 * R * (1 + Y) ^ 2⌉₊ := rfl
  generalize digits ℓ d = m at places ⊢
  have first' l : ∑ j, |(coord (d l).1 j : ℝ)| ≤ Y := mod_cast first l
  have second' l a : ∑ j, |(coord ((d l).2 a) j : ℝ)| ≤ Y := mod_cast second l a
  have error := abs_coord_sub_le (ℓ := ℓ) (σ := Part3.Apps.place k) (t := basisTable k m)
    (r := fun l => rootRow m (d l).1) (e := 2⁻¹ ^ m) (pow_le_one₀ (by norm_num) (by norm_num))
    (fun _ _ => (Part3.Apps.basis ..).spec m) (fun _ _ => (Part3.Apps.roots ..).spec m) first' second' s a j
  refine error.trans ?_
  rw [places, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), pow_add]
  nlinarith [mul_le_mul_of_nonneg_left enough (show (0 : ℝ) ≤ 2 ^ ℓ by positivity)]

end QL.Descent

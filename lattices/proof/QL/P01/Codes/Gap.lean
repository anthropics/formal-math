/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Geometry.Points
public import QL.P01.Codes.Hull
import QL.Lattice.Euclid.Short.Minima
import QL.Analysis.Measure.BallVolume
import QL.Lattice.Geometry.Codes
import QL.Num.Logs.Basic
import QL.Lattice.Geometry.Heuristic

/-! # The gap of a random Construction A lattice (Corollary 42.6 (b))

Step 2 of the proof: few integer points lie in the ball of radius `gh(L)/4`, and each lies in `L` with small
probability. With Step 1 (the hull) this gives part (b). -/

public section

namespace QL.Codes

open Euclid
open scoped Real

variable {p m k : ℕ}

/-! ## Balls and cubes in even dimension -/

/-- Balls are compared by their volumes. -/
private theorem pow_mul_ballVol_le_iff (hk : 1 ≤ k) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r ^ (2 * k) * ballVol (2 * k) ≤ s ^ (2 * k) * ballVol (2 * k) ↔ r ≤ s := by
  rw [mul_le_mul_iff_of_pos_right (ballVol_pos _), pow_le_pow_iff_left₀ hr hs (by omega)]

section Heuristic

variable {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hL : IsDiscreteLattice L) (hk : 1 ≤ k)
  (hr : latticeRank L = 2 * k)
include hL hk hr

private theorem ne_bot_of_rk : L ≠ ⊥ := hL.rk_eq_zero_iff.not.1 (by omega)

/-- `gh L` is the radius `r` with `v_m r^m = covol L`. -/
private theorem gh_eq_iff {r : ℝ} (r_nonneg : 0 ≤ r) : gh L = r ↔ r ^ (2 * k) * ballVol (2 * k) = covolume L := by
  rw [← gh_pow hL (ne_bot_of_rk hL hk hr), hr, mul_left_inj' (ballVol_pos _).ne',
    pow_left_inj₀ r_nonneg (gh_pos hL).le (by omega), eq_comm]

end Heuristic

/-! ## The radius `r₀` -/

/-- Proof of 42.6 (b), Step 2: `v_m ≤ (2πe/m)^(m/2)`. -/
private theorem ballVol_le_pow (hk : 1 ≤ k) (h : m = 2 * k) : ballVol (2 * k) ≤ (2 * π * Real.exp 1 / m) ^ k := by
  simpa [h] using ballVol_le (d := 2 * k) (by omega)

/-- Proof of 42.6 (b), Step 2: `p ≥ 8πe`. -/
private theorem eight_pi_exp_le (hp : 71 ≤ p) : 8 * π * Real.exp 1 ≤ p := by interval

variable (p m) in
/-- The radius `r₀ = √p v_m^(-1/m)`. -/
private noncomputable def radius : ℝ := √p * ballVol m ^ (-(m : ℝ)⁻¹)

@[sign] private theorem radius_nonneg : 0 ≤ radius p m :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (ballVol_pos _).le _)

section Radius

variable (hk : 1 ≤ k) (h : m = 2 * k)
include hk h

/-- A ball of radius `r₀` has volume `p^(m/2)`. -/
private theorem radius_pow_mul : radius p m ^ (2 * k) * ballVol (2 * k) = p ^ k := by
  have pos : 0 < ballVol m := ballVol_pos m
  rw [radius, mul_pow, pow_mul, Real.sq_sqrt p.cast_nonneg, Real.rpow_neg pos.le, inv_pow, ← h,
    Real.rpow_inv_natCast_pow pos.le (by omega), inv_mul_cancel_right₀ pos.ne']

/-- Proof of 42.6 (b), Step 2: `r₀ ≥ 2√m`. -/
private theorem le_radius (hp : 71 ≤ p) : 2 * √m ≤ radius p m := by
  have m_pos : 0 < m := by omega
  rw [← pow_mul_ballVol_le_iff hk (by positivity) radius_nonneg, radius_pow_mul hk h]
  calc (2 * √m) ^ (2 * k) * ballVol (2 * k) ≤ (2 * √m) ^ (2 * k) * (2 * π * Real.exp 1 / m) ^ k := by
        gcongr
        exact ballVol_le_pow hk h
    _ = (8 * π * Real.exp 1) ^ k := by logs
    _ ≤ p ^ k := by gcongr; exact eight_pi_exp_le hp

/-- Proof of 42.6 (b), Step 2: `r₀ ≤ ½ √(p m)`, as a ball of radius `½ √m` contains a unit cube. -/
private theorem radius_le : radius p m ≤ √(p * m) / 2 := by
  have one_le : 1 ≤ (√m / 2) ^ (2 * k) * ballVol (2 * k) := by
    simpa [h.symm] using card_le_ballVol (S := {0}) le_rfl (by simp)
  rw [← pow_mul_ballVol_le_iff hk radius_nonneg (by positivity), radius_pow_mul hk h]
  calc (p : ℝ) ^ k ≤ p ^ k * ((√m / 2) ^ (2 * k) * ballVol (2 * k)) := le_mul_of_one_le_right (by positivity) one_le
    _ = (√p * (√m / 2)) ^ (2 * k) * ballVol (2 * k) := by
      rw [mul_pow, pow_mul √p, Real.sq_sqrt p.cast_nonneg, mul_assoc]
    _ = (√(p * m) / 2) ^ (2 * k) * ballVol (2 * k) := by rw [Real.sqrt_mul p.cast_nonneg, mul_div_assoc]

/-- Proof of 42.6 (b), Step 2: `r₀ ≤ ½ √(p m) < 4p`. -/
private theorem radius_lt (hm : m ≤ p) (hp : 71 ≤ p) : radius p m < 4 * p := (radius_le hk h).trans_lt (by logs)

/-- Proof of 42.6 (b), Step 2: at most `v_m (r₀/2)^m = 2^(-m) p^(m/2)` integer points have norm at most `r₀/4`. -/
private theorem card_le_of_norm_le (hp : 71 ≤ p) (S : Finset (Fin m → ℤ))
    (hS : ∀ x ∈ S, ‖integerPoint x‖ ≤ radius p m / 4) : (S.card : ℝ) ≤ 1 / 2 ^ m * p ^ k := by
  have sum_le : radius p m / 4 + √m / 2 ≤ radius p m / 2 := by linarith [le_radius hk h hp]
  calc (S.card : ℝ) ≤ (radius p m / 4 + √m / 2) ^ (2 * k) * ballVol (2 * k) := h ▸ card_le_ballVol (by positivity) hS
    _ ≤ (radius p m / 2) ^ (2 * k) * ballVol (2 * k) :=
        (pow_mul_ballVol_le_iff hk (by positivity) (by positivity)).2 sum_le
    _ = 1 / 2 ^ m * p ^ k := by rw [div_pow, div_mul_eq_mul_div, radius_pow_mul hk h, ← h, one_div_mul_eq_div]

end Radius

/-- An integer point `x ≠ 0` of norm less than `p` is not in `pℤ^m`. -/
private theorem intCast_ne_zero {x : Fin m → ℤ} (hx : x ≠ 0) (short : ‖integerPoint x‖ < p) :
    (fun i => (x i : ZMod p)) ≠ 0 := by
  refine fun cast_zero => hx (funext fun i => ?_)
  have abs_lt : |(x i : ℝ)| < p := (PiLp.norm_apply_le (integerPoint x) i).trans_lt short
  exact Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun cast_zero i)) (mod_cast abs_lt)

private theorem finite_norm_le (s : ℝ) : {x : Fin m → ℤ | x ≠ 0 ∧ ‖integerPoint x‖ ≤ s}.Finite :=
  (((isLat_consA (⊤ : Code 0 m)).finite_norm_le s).preimage integerPoint_injective.injOn).subset
    fun x hx => ⟨⟨x, trivial, rfl⟩, hx.2⟩

/-! ## The first minimum of a random lattice -/

variable [Fact p.Prime]

private theorem gh_consA (hk : 1 ≤ k) (h : m = 2 * k) (C : Grass p m k) : gh (consA C.code) = radius p m := by
  have card_eq : Nat.card C.code = p ^ k :=
    (Module.natCard_eq_pow_finrank (K := ZMod p) (V := C.1)).trans (by rw [Nat.card_zmod, C.2])
  rw [gh_eq_iff (isLat_consA C.code) hk ((rk_consA _).trans h) radius_nonneg, radius_pow_mul hk h, covol_consA, card_eq,
    h, two_mul, pow_add, Nat.cast_pow, mul_div_cancel_right₀ _ (by positivity)]

/-- Proof of 42.6 (b), Step 2: `(p^(m/2) - 1)/(p^m - 1) ≤ p^(-m/2)`. -/
private theorem pr_mem_le (hk : 1 ≤ k) (h : m = 2 * k) {x : Fin m → ZMod p} (hx : x ≠ 0) :
    Grass.pr (fun C : Grass p m k => x ∈ C.1) ≤ 1 / p ^ k := by
  have one_lt : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have one_le_pow : (1 : ℝ) ≤ p ^ k := one_le_pow₀ one_lt.le
  rw [pr_mem (by omega) hx, div_le_div_iff₀ (sub_pos.2 (one_lt_pow₀ one_lt (by omega))) (by positivity), h, two_mul,
    pow_add]
  linarith

/-- Step 2: `λ₁(L) > gh(L)/4` except with probability at most `2^(-m)`. -/
theorem pr_short (hk : 1 ≤ k) (h : m = 2 * k) (hm : m ≤ p) (hp : 71 ≤ p) :
    Grass.pr (fun C : Grass p m k => successiveMinimum (consA C.code) 1 ≤ gh (consA C.code) / 4) ≤ 1 / 2 ^ m := by
  let S : Finset (Fin m → ℤ) := (finite_norm_le (radius p m / 4)).toFinset
  have mem_S {x} : x ∈ S ↔ x ≠ 0 ∧ ‖integerPoint x‖ ≤ radius p m / 4 := Set.Finite.mem_toFinset _
  have short_vector (C : Grass p m k) (hC : successiveMinimum (consA C.code) 1 ≤ gh (consA C.code) / 4) :
      ∃ x ∈ S, (fun i => (x i : ZMod p)) ∈ C.1 := by
    have lat : IsDiscreteLattice (consA C.code) := isLat_consA C.code
    obtain ⟨_, ⟨⟨x, x_mem, rfl⟩, x_ne⟩, norm_eq⟩ :=
      (isLeast_lam_one lat (ne_bot_of_rk lat hk ((rk_consA _).trans h))).1
    rw [gh_consA hk h, ← norm_eq] at hC
    exact ⟨x, mem_S.2 ⟨fun x_zero => x_ne (by simp [x_zero]), hC⟩, x_mem⟩
  have per_point (x) (hx : x ∈ S) : Grass.pr (fun C : Grass p m k => (fun i => (x i : ZMod p)) ∈ C.1) ≤ 1 / p ^ k := by
    obtain ⟨x_ne, norm_le⟩ := mem_S.1 hx
    exact pr_mem_le hk h (intCast_ne_zero x_ne (by linarith [radius_lt hk h hm hp]))
  calc _ ≤ ∑ x ∈ S, Grass.pr fun C : Grass p m k => (fun i => (x i : ZMod p)) ∈ C.1 := Grass.pr_le_sum S _ short_vector
    _ ≤ S.card • (1 / (p : ℝ) ^ k) := Finset.sum_le_card_nsmul _ _ _ per_point
    _ ≤ 1 / 2 ^ m * p ^ k * (1 / (p : ℝ) ^ k) := by
        rw [nsmul_eq_mul]
        gcongr
        exact card_le_of_norm_le hk h hp S fun x hx => (mem_S.1 hx).2
    _ = 1 / 2 ^ m := by field_simp

/-- Scaling does not change `gh / λ₁`, so that `L^♯` may be replaced by `p L^♯ = C^⊥ + pℤ^m`. -/
private theorem gap_lt_four (C : Code p m) (primal : gh (consA C) / 4 < successiveMinimum (consA C) 1)
    (dual : gh (consA (dualCode C)) / 4 < successiveMinimum (consA (dualCode C)) 1) : gap (consA C) < 4 := by
  have div_lt (C : Code p m) (long : gh (consA C) / 4 < successiveMinimum (consA C) 1) :
      gh (consA C) / successiveMinimum (consA C) 1 < 4 := by
    have pos : 0 < gh (consA C) := gh_pos (isLat_consA C)
    rw [div_lt_iff₀ (by linarith)]
    linarith
  refine max_lt (div_lt C primal) (lt_of_eq_of_lt ?_ (div_lt _ dual))
  rw [consA_dualCode]
  exact (gh_div_lam_smul (isLat_consA C).isLat_dual (Nat.cast_pos.2 (NeZero.pos p))).symm

/-- PAPER. Part (b) of Corollary 42.6: the proportion of the subspaces of dimension `m/2` with trivial hull and gap
below `4`. -/
theorem pr_hull_gap {p : ℕ} [Fact p.Prime] (h2 : 2 ≤ m) (he : Even m) (hp : max m 71 ≤ p) :
    let Codes := {C : Submodule (ZMod p) (Fin m → ZMod p) // Module.finrank (ZMod p) C = m / 2}
    1 - 3 / p - 2 ^ (1 - m : ℤ) ≤
      (Nat.card {C : Codes // hull C.1.toAddSubgroup = ⊥ ∧ gap (consA C.1.toAddSubgroup) < 4} /
        Nat.card Codes : ℝ) := by
  change _ ≤ Grass.pr fun C : Grass p m (m / 2) => hull C.code = ⊥ ∧ gap (consA C.code) < 4
  have hk : 1 ≤ m / 2 := by omega
  have h : m = 2 * (m / 2) := (Nat.two_mul_div_two_of_even he).symm
  obtain ⟨hm, hp⟩ := max_le_iff.1 hp
  let Short (C : Code p m) : Prop := successiveMinimum (consA C) 1 ≤ gh (consA C) / 4
  let event : Fin 4 → Grass p m (m / 2) → Prop :=
    ![fun C => hull C.code = ⊥ ∧ gap (consA C.code) < 4, fun C => hull C.code ≠ ⊥, fun C => Short C.code,
      fun C => Short (dualCode C.code)]
  have cover (C : Grass p m (m / 2)) (_ : True) : ∃ i ∈ Finset.univ, event i C := by
    by_contra! none
    have trivial_hull : hull C.code = ⊥ := not_not.1 (none 1 (Finset.mem_univ _))
    have small_gap : gap (consA C.code) < 4 :=
      gap_lt_four _ (not_le.1 (none 2 (Finset.mem_univ _))) (not_le.1 (none 3 (Finset.mem_univ _)))
    exact none 0 (Finset.mem_univ _) ⟨trivial_hull, small_gap⟩
  have total : Grass.pr (fun _ : Grass p m (m / 2) => True) = 1 := by
    rw [Grass.pr, Nat.card_subtype_true, div_self (Nat.cast_ne_zero.2 (Grass.card_pos (by omega)).ne')]
  have union := Grass.pr_le_sum Finset.univ event cover
  simp only [total, event, Fin.sum_univ_four, Matrix.cons_val] at union
  have hull_ne : Grass.pr (fun C : Grass p m (m / 2) => hull C.code ≠ ⊥) ≤ 3 / p := pr_hull_ne hk h hp
  have primal : Grass.pr (fun C : Grass p m (m / 2) => Short C.code) ≤ 1 / 2 ^ m := pr_short hk h hm hp
  have dual : Grass.pr (fun C : Grass p m (m / 2) => Short (dualCode C.code)) ≤ 1 / 2 ^ m :=
    (pr_dualCode h Short).trans_le primal
  have two_zpow : (2 : ℝ) ^ (1 - m : ℤ) = 2 * (1 / 2 ^ m) := by
    rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast, mul_one_div]
  linarith

end QL.Codes

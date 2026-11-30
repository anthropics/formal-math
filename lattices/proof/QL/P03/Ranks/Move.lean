/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Ranks.Chain
import QL.Close.Short.FP
import QL.P03.Quick
import QL.Num.Logs.Basic
public import QL.Num.Round.Log

/-! # Paper 3, Proposition 20.4 -/

public section

namespace QL.P03

open QL.Common Real

/-! ## The numbers -/

section
variable (κ c N n g : ℕ)

/-- `1/ε₁` for `K = κ` and `ε = 1/(2 κ)`. -/
@[expose] def moveM : ℕ := 80 * κ * Nat.clog 2 (4 * κ)

/-- A level `i` such that `ξ = ξ_i` satisfies `2 - ξ ≤ ε₁²`. -/
@[expose] def moveLevel : ℕ := 2 * Nat.clog 2 (moveM κ)

/-- A bound for the number of applications. -/
@[expose] def moveJ : ℕ := 2 * Nat.clog 2 (4 * κ) * moveM κ

/-- `C₁ lg N` -/
@[expose] def moveL : ℕ := 2 * c * Nat.clog 2 N

/-- The choice of `x`. -/
@[expose] noncomputable def moveX : ℚ :=
  if n ≤ N ∧ n ≤ (moveStep (moveLevel κ) c (1 - 1 / moveM κ) (moveL c N) (N, g)).1 then 1 - 1 / moveM κ
    else 1 + 1 / moveM κ

/-- The constant of Proposition 20.4, if `c` is that of Lemma 20.3. -/
@[expose] def moveC : ℕ := (c + 2) ^ 2 * moveM κ ^ 7

end

variable {x : ℚ} {κ l c L N n g r j : ℕ} {s : ℕ × ℚ} {e : ℝ}

@[sign] private theorem two_le_log (hκ : 2 ≤ κ) : 2 ≤ log (4 * κ) := by interval

private theorem log_le_clog : log (4 * κ) ≤ Nat.clog 2 (4 * κ) := by logs

/-- `ε₁ ∈ [1/2, 1] · ε/(40 ln (4 K))` -/
theorem moveM_mem (hκ : 2 ≤ κ) :
    (1 / moveM κ : ℝ) ∈ Set.Icc (1 / 2 * (1 / (2 * κ) / (40 * log (4 * κ)))) (1 / (2 * κ) / (40 * log (4 * κ))) := by
  have clog_le : Nat.clog 2 (4 * κ) ≤ 2 * log (4 * κ) := by logs
  constructor <;> logs [moveM, log_le_clog (κ := κ)]

private theorem three_le_clog (hκ : 2 ≤ κ) : 3 ≤ Nat.clog 2 (4 * κ) := (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega)

private theorem le_moveM (hκ : 2 ≤ κ) : 240 * κ ≤ moveM κ := by logs [moveM, three_le_clog hκ]

private theorem two_sub_xi_moveLevel_le (hκ : 2 ≤ κ) : 2 - xi (moveLevel κ) ≤ (1 / moveM κ) ^ 2 :=
  (two_sub_xi_le _).trans (by logs [moveLevel, le_moveM hκ])

theorem mul_moveJ_le (hκ : 2 ≤ κ) : 2 * ((c + 1) * (2 ^ (moveJ κ).size + 1)) ≤ moveC κ c := by
  have clog_le : Nat.clog 2 (4 * κ) ≤ moveM κ := Nat.le_mul_of_pos_left _ (by omega)
  have pow_le : 2 ^ (moveJ κ).size + 1 ≤ 8 * moveM κ ^ 2 := by logs [Nat.two_pow_size_le (moveJ κ), moveJ, le_moveM hκ]
  logs [moveC, le_moveM hκ, c + 1 ≤ c + 2]

theorem le_moveC (hκ : 2 ≤ κ) : c ≤ moveC κ c := by logs [moveC, le_moveM hκ]

theorem add_two_le_moveC (hκ : 2 ≤ κ) : 4 * κ + 2 ≤ moveC κ c := by logs [moveC, le_moveM hκ]

/-- What is used of the constants; `e = ε₁`. -/
@[sign] structure MoveBig (κ c N g L l : ℕ) (e : ℝ) : Prop where
  two : 2 ≤ κ
  pos : 0 < e
  eps : 40 * log (4 * κ) * e ≤ 1 / (2 * κ)
  small : 240 * κ * e ≤ 1
  xi : 2 - e ^ 2 ≤ xi l
  rank : (c + 2) ^ 2 ≤ e ^ 7 * N
  factor : (c + 2) ^ 2 * logb 2 N ≤ e ^ 7 * g
  half : 2 * g < N
  add : 2 * c * logb 2 N ≤ L ∧ L ≤ 4 * c * logb 2 N

/-- The pair after `j` applications. -/
structure MoveInv (N g L : ℕ) (e x : ℝ) (j : ℕ) (s : ℕ × ℚ) : Prop where
  le_rank : (x - 4 * e ^ 2) ^ j * N ≤ s.1
  rank_le : s.1 ≤ x ^ j * N
  le_factor : x ^ j * g ≤ s.2
  factor_le : s.2 ≤ x ^ j * g + j * (1 + e) ^ j * L

/-- The pairs that are considered: `N/(4 K) ≤ N_j ≤ 4 K N`, `f_j ≥ f/(3 K)` and `j ≤ 2 ln (4 K)/ε₁`. -/
structure MoveNear (κ N g : ℕ) (e : ℝ) (j : ℕ) (s : ℕ × ℚ) : Prop where
  steps : (j + 2) * e ≤ 2 * log (4 * κ)
  le_rank : (N : ℝ) ≤ 4 * κ * s.1
  rank_le : (s.1 : ℝ) ≤ 4 * κ * N
  le_factor : (g : ℝ) ≤ 3 * κ * s.2

private theorem moveInv_zero {y : ℝ} : MoveInv N g L e y 0 (N, g) := by constructor <;> simp

/-- `2 - 1/x = 1 ± ε₁ - ε₁² + O(ε₁³)` -/
private theorem abs_two_sub_inv_le {y : ℝ} (pos : 0 < e) (le : e ≤ 1 / 480) (hy : y = 1 + e ∨ y = 1 - e) :
    |2 - 1 / y - (y - e ^ 2)| ≤ 2 * e ^ 3 := by
  have le_y : 1 / 2 ≤ y := by rcases hy with h | h <;> linarith
  have expand : 2 - 1 / y - (y - e ^ 2) = e ^ 2 * (y - 1) / y := by
    rcases hy with h | h <;> field_simp <;> rw [h] <;> ring
  have dist : |y - 1| = e := by rcases hy with rfl | rfl <;> simp [pos.le]
  rw [expand, abs_div, abs_mul, dist, abs_of_nonneg (sq_nonneg e), abs_of_pos (by linarith)]
  logs

/-- The main term of the bound for `N'`, if the error term `t` is at most `ε₁²`. -/
private theorem main_term_mem {ξ y t : ℝ} (pos : 0 < e) (le : e ≤ 1 / 480) (hξ : 2 - e ^ 2 ≤ ξ ∧ ξ ≤ 2)
    (hy : y = 1 + e ∨ y = 1 - e) (t_nonneg : 0 ≤ t) (t_le : t ≤ e ^ 2) :
    y - 3 * e ^ 2 ≤ ξ / 2 * (2 - 1 / y) * (1 - t) ∧ ξ / 2 * (2 - 1 / y) * (1 - t) ≤ y := by
  have y_mem : 479 / 480 ≤ y ∧ y ≤ 481 / 480 := by rcases hy with h | h <;> constructor <;> linarith
  obtain ⟨le_coef, coef_le⟩ := abs_le.1 (abs_two_sub_inv_le pos le hy)
  have cube_le : 2 * e ^ 3 ≤ 0.01 * e ^ 2 := by logs
  have sq_le : e ^ 2 ≤ 1 / 1000 := by nlinarith
  rw [mul_right_comm]
  generalize 2 - 1 / y = u, e ^ 2 = d at *
  have le_prod : 1 - 3 / 2 * d ≤ ξ / 2 * (1 - t) := by nlinarith [hξ.1]
  have prod_le : ξ / 2 * (1 - t) ≤ 1 := by nlinarith [hξ.1, hξ.2]
  generalize ξ / 2 * (1 - t) = w at *
  constructor <;> nlinarith

namespace MoveBig

local notation "ε" => (1 / (2 * κ) : ℝ)
local notation "next" => moveStep l c x L s
local notation "C" => ((c + 2) ^ 2 / e ^ 7 : ℝ)
local notation "C₀" => (2 * c / e ^ 2 : ℝ)
local notation "C₂" => (128 * κ ^ 2 * log (4 * κ) * c / e : ℝ)

variable (H : MoveBig κ c N g L l e)
include H

@[sign] private theorem two_le : (2 : ℝ) ≤ κ := mod_cast H.two

private theorem le : e ≤ 1 / 480 := by nlinarith [H.small, H.pos, H.two_le]

private theorem eps_le : ε ≤ 1 / 4 := by logs

private theorem le_eps : 40 * e ≤ ε := by nlinarith [H.eps, two_le_log H.two, H.pos]

private theorem four_mul_le : 4 * κ ≤ (N : ℝ) := by logs [H.rank, H.small, H.le]

@[sign] private theorem N_pos : (0 : ℝ) < N := by linarith [H.four_mul_le, H.two_le]

@[sign] private theorem one_le_lg : 1 ≤ logb 2 N := one_le_logb (by linarith [H.four_mul_le, H.two_le])

/-- The terms `C₁ lg N` add up to at most `C₂ lg N`. -/
private theorem sum_le (hj : j * e ≤ 2 * log (4 * κ)) : j * (1 + e) ^ j * L ≤ C₂ * logb 2 N := by
  have pow_le : (1 + e) ^ j ≤ (4 * κ) ^ 2 := (one_add_pow_le_exp (by linarith [H.pos]) j).trans (by logs)
  logs [H.add.2, H.pos, two_le_log H.two, H.one_le_lg]

/-- `f ≥ C lg N` -/
private theorem lg_le : C * logb 2 N ≤ g := by logs [H.factor, H.pos]

/-- `C` is large compared with `C₂`. -/
private theorem const_le : C₂ ≤ e ^ 4 * C := by logs [H.eps, H.small, two_le_log H.two, (c : ℝ) ≤ (c + 2) ^ 2]

/-- `C₂ lg N` is small compared with `f`. -/
private theorem lg_term_le : C₂ * logb 2 N ≤ e ^ 4 * g :=
  calc C₂ * logb 2 N ≤ e ^ 4 * (C * logb 2 N) := by grw [H.const_le, mul_assoc]
    _ ≤ e ^ 4 * g := by grw [H.lg_le]

section
variable {y : ℝ} (hy : N ≤ 4 * κ * y) (y_nonneg : 0 ≤ y)
include hy y_nonneg

private theorem mul_rank_le : e * N ≤ y / 60 := by logs [H.small]

private theorem sq_le_mul : (c + 2) ^ 2 ≤ e ^ 4 * y := by logs [H.rank, H.small, H.le]

private theorem sq_le : (c + 2) ^ 2 ≤ y := by logs [H.sq_le_mul hy y_nonneg, H.le]

/-- The error term `c √N_j`. -/
private theorem root_error_le : c * √y + 2 ≤ e ^ 2 * y := by
  have one_le_root : 1 ≤ √y := by logs [H.sq_le hy y_nonneg]
  logs [H.sq_le_mul hy y_nonneg, H.pos, c * √y + 2 ≤ (c + 2) * √y]

end

private theorem g_pos : (0 : ℝ) < g :=
  (mul_pos_iff_of_pos_left (pow_pos H.pos 7)).1 (lt_of_lt_of_le (by positivity) H.factor)

/-- `f/(3 K) ≥ C₀ lg N` -/
private theorem lg_le_div : C₀ * logb 2 N ≤ g / (3 * κ) :=
  calc C₀ * logb 2 N ≤ C * logb 2 N / (3 * κ) := by
        logs [H.small, H.le, 2 * c ≤ (c + 2) ^ 2]
    _ ≤ g / (3 * κ) := by grw [H.lg_le]

/-- The error term `c lg N_j/f_j`, as `f_j ≥ f/(3 K) ≥ C₀ lg N`. -/
private theorem lg_error_le {z : ℝ} (hz : g ≤ 3 * κ * z) : 2 * c * logb 2 N ≤ e ^ 2 * z := by
  have le_z : C₀ * logb 2 N ≤ z := H.lg_le_div.trans ((div_le_iff₀' (by positivity)).2 hz)
  rwa [div_mul_eq_mul_div, div_le_iff₀' (pow_pos H.pos 2)] at le_z

/-- In all cases `f_J ≤ (1 + ε) (n/N) f`, because `(n/N) f ≥ (C/K) lg N`. -/
private theorem le_target {y : ℝ} (lower : N ≤ κ * n) (h : y ≤ (1 + 1 / 2 * ε) * (n / N) * g + C₂ * logb 2 N) :
    y ≤ (1 + ε) * (n / N) * g := by
  have le_main : C / κ * logb 2 N ≤ n / N * g := by logs [H.lg_le]
  have const_le : C₂ ≤ 1 / 2 * ε * (C / κ) := H.const_le.trans (by logs [H.small, H.le])
  have error_le : C₂ * logb 2 N ≤ 1 / 2 * ε * (n / N * g) := by grw [const_le, mul_assoc, le_main]
  linarith

/-- `J ≤ 2 ln (4 K)/ε₁`, with room for two more applications, if `J` applications, each by a factor `x_±` with
`|ln x_±| ≥ 0.9 ε₁`, change the rank by a factor of at most `2 K`. -/
private theorem steps_le (h : exp (0.9 * e) ^ j ≤ 2 * κ) : (j + 2) * e ≤ 2 * log (4 * κ) := by
  have log_le : 0.9 * (j * e) ≤ log (2 * κ) := by logs
  logs [H.le]

private theorem factor_pos (near : MoveNear κ N g e j s) : (0 : ℝ) < s.2 :=
  (pos_iff_pos_of_mul_pos (H.g_pos.trans_le near.le_factor)).1 (by linarith [H.two_le])

private theorem rank_le_sq (near : MoveNear κ N g e j s) : (s.1 : ℝ) ≤ N ^ 2 := by logs [near.rank_le, H.four_mul_le]

private theorem lg_rank_le (near : MoveNear κ N g e j s) : c * logb 2 s.1 ≤ 2 * c * logb 2 N := by
  logs [near.le_rank, H.rank_le_sq near, logb 2 s.1 ≤ 2 * logb 2 N]

section
variable (hx : x = 1 + e ∨ x = 1 - e)
include hx

private theorem le_x : (479 / 480 : ℝ) ≤ x := by rcases hx with h | h <;> linarith [H.le, H.pos]

private theorem x_le : (x : ℝ) ≤ 1 + e := by rcases hx with h | h <;> linarith [H.pos]

private theorem le_x_sub : 0.99 ≤ x - 4 * e ^ 2 := by nlinarith [H.le_x hx, H.le, H.pos]

private theorem rank_pos (I : MoveInv N g L e x j s) : (0 : ℝ) < s.1 :=
  lt_of_lt_of_le (mul_pos (pow_pos (by linarith [H.le_x_sub hx]) j) H.N_pos) I.le_rank

/-- `x/x_± ≤ 1 + 6 ε₁²` -/
private theorem ratio_le : x / (x - 4 * e ^ 2) ≤ 1 + 6 * e ^ 2 := by
  have le_x_sub := H.le_x_sub hx
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg e]

/-- P03 (20.1) -/
theorem trips (I : MoveInv N g L e x j s) (hj : j * e ≤ 2 * log (4 * κ)) :
    (s.2 / s.1 : ℝ) ≤ exp (12 * e * log (4 * κ)) * (g / N) + C₂ * logb 2 N / s.1 ∧
      exp (12 * e * log (4 * κ)) * (g / N) + C₂ * logb 2 N / s.1 ≤ (1 + 2 / 5 * ε) * (g / N) + C₂ * logb 2 N / s.1 := by
  have rank_pos := H.rank_pos hx I
  have le_x := H.le_x hx
  have le_x_sub := H.le_x_sub hx
  have eps_le := H.eps_le
  have eps_pos : 0 < ε := by positivity
  have pow_le : (1 + 6 * e ^ 2) ^ j ≤ exp (12 * e * log (4 * κ)) :=
    (one_add_pow_le_exp (by nlinarith) j).trans (exp_le_exp.2 (by nlinarith [H.pos]))
  have exp_le : exp (12 * e * log (4 * κ)) ≤ 1 + 2 / 5 * ε :=
    calc exp (12 * e * log (4 * κ)) ≤ exp (0.3 * ε) := exp_le_exp.2 (by linarith [H.eps])
      _ ≤ 1 + 0.3 * ε + (0.3 * ε) ^ 2 := exp_le_quadratic (by linarith) (by linarith)
      _ ≤ 1 + 2 / 5 * ε := by nlinarith
  have main_le : (x : ℝ) ^ j * g ≤ exp (12 * e * log (4 * κ)) * (g / N) * s.1 := by logs [I.le_rank, H.ratio_le hx]
  refine ⟨?_, by gcongr⟩
  rw [div_le_iff₀ rank_pos, add_mul, div_mul_cancel₀ _ rank_pos.ne']
  exact I.factor_le.trans (add_le_add main_le (H.sum_le hj))

private theorem factor_le_of_trips (I : MoveInv N g L e x j s) (hj : j * e ≤ 2 * log (4 * κ)) :
    s.2 ≤ (1 + 2 / 5 * ε) * (g / N) * s.1 + C₂ * logb 2 N := by
  have rank_pos := H.rank_pos hx I
  have trips := (H.trips hx I hj).1.trans (H.trips hx I hj).2
  rwa [div_le_iff₀ rank_pos, add_mul, div_mul_cancel₀ _ rank_pos.ne'] at trips

/-- If the last rank satisfies `N_J ≤ (1 + 2 ε₁) n`, (20.1) gives `f_J ≤ (1 + ε/2) (n/N) f + C₂ lg N`, which is at
most `(1 + ε) (n/N) f`. -/
private theorem le_target_of_inv (I : MoveInv N g L e x j s) (hj : j * e ≤ 2 * log (4 * κ)) (lower : N ≤ κ * n)
    (h : s.1 ≤ (1 + 2 * e) * n) : s.2 ≤ (1 + ε) * (n / N) * g := by
  have coef_le : (1 + 2 / 5 * ε) * (1 + 2 * e) ≤ 1 + 1 / 2 * ε := by nlinarith [H.le_eps, H.eps_le, H.pos]
  refine H.le_target lower ?_
  calc (s.2 : ℝ) ≤ (1 + 2 / 5 * ε) * (g / N) * s.1 + C₂ * logb 2 N := H.factor_le_of_trips hx I hj
    _ ≤ (1 + 2 / 5 * ε) * (g / N) * ((1 + 2 * e) * n) + C₂ * logb 2 N := by gcongr
    _ = (1 + 2 / 5 * ε) * (1 + 2 * e) * (n / N) * g + C₂ * logb 2 N := by ring
    _ ≤ (1 + 1 / 2 * ε) * (n / N) * g + C₂ * logb 2 N := by gcongr

variable (near : MoveNear κ N g e j s)
include near

/-- One application multiplies the rank by a number within `4 ε₁²` of `x`. -/
private theorem next_mem : (x - 4 * e ^ 2) * s.1 ≤ (next).1 ∧ (next).1 ≤ (x : ℝ) * s.1 := by
  have factor_pos := H.factor_pos near
  have lg_le : c * logb 2 s.1 ≤ e ^ 2 * s.2 := (H.lg_rank_le near).trans (H.lg_error_le near.le_factor)
  have root_le := H.root_error_le near.le_rank s.1.cast_nonneg
  obtain ⟨le_main, main_le⟩ := main_term_mem H.pos H.le ⟨H.xi, (xi_spec.1 l).2.le⟩ hx (by positivity)
    ((div_le_iff₀ factor_pos).2 lg_le)
  constructor
  · refine le_trans ?_ sub_le_moveStep_fst
    unfold roundRank
    linarith [mul_le_mul_of_nonneg_right le_main s.1.cast_nonneg]
  · refine moveStep_fst_le (mul_nonneg (by linarith [H.le_x hx]) s.1.cast_nonneg) ?_
    exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_right main_le s.1.cast_nonneg)

variable (I : MoveInv N g L e x j s)
include I

/-- All `f_j` are at most `N_j`. -/
private theorem factor_le_rank : s.2 ≤ (s.1 : ℝ) := by
  have eps_le := H.eps_le
  have ratio_le : (g / N : ℝ) ≤ 1 / 2 := by logs [H.half]
  have error_le : C₂ * logb 2 N ≤ s.1 / 60 :=
    H.lg_term_le.trans (by logs [H.half, H.le, H.mul_rank_le near.le_rank s.1.cast_nonneg])
  calc (s.2 : ℝ) ≤ (1 + 2 / 5 * ε) * (g / N) * s.1 + C₂ * logb 2 N :=
        H.factor_le_of_trips hx I (by linarith [near.steps, H.pos])
    _ ≤ (1 + 2 / 5 * (1 / 4)) * (1 / 2) * s.1 + s.1 / 60 := by gcongr
    _ ≤ s.1 := by linarith [s.1.cast_nonneg (α := ℝ)]

private theorem applies : Applies c x L (N ^ 2) s where
  range.rank := by
    have le_rank : (c : ℝ) ≤ s.1 := by nlinarith [H.sq_le near.le_rank s.1.cast_nonneg, c.cast_nonneg (α := ℝ)]
    exact_mod_cast le_rank
  range.factor := by
    have factor_nonneg := (H.factor_pos near).le
    refine ⟨(H.lg_rank_le near).trans ?_, H.factor_le_rank hx near I⟩
    exact (H.lg_error_le near.le_factor).trans (by logs [H.le])
  range.ratio := ⟨by linarith [H.le_x hx], by linarith [H.x_le hx, H.le]⟩
  range.given := by simp
  lg_le := (H.lg_rank_le near).trans H.add.1
  rank_le := mod_cast H.rank_le_sq near

private theorem moveInv_next : MoveInv N g L e x (j + 1) next := by
  have pos := H.pos
  have x_le := H.x_le hx
  have x_nonneg : (0 : ℝ) ≤ x := by linarith [H.le_x hx]
  obtain ⟨le_next, next_le⟩ := H.next_mem hx near
  constructor
  · exact le_trans (by logs [I.le_rank, H.le_x_sub hx]) le_next
  · exact next_le.trans (by logs [I.rank_le, H.le_x hx])
  · rw [cast_moveStep_snd, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left I.le_factor x_nonneg).trans (le_add_of_nonneg_right L.cast_nonneg)
  · have one_le_pow : 1 ≤ (1 + e) ^ (j + 1) := one_le_pow₀ (by linarith)
    rw [cast_moveStep_snd]
    calc (x * s.2 + L : ℝ) ≤ x * (x ^ j * g + j * (1 + e) ^ j * L) + L := by gcongr; exact I.factor_le
      _ = x ^ (j + 1) * g + (x * (j * (1 + e) ^ j * L) + 1 * L) := by ring
      _ ≤ x ^ (j + 1) * g + ((1 + e) * (j * (1 + e) ^ j * L) + (1 + e) ^ (j + 1) * L) := by gcongr
      _ = _ := by push_cast; ring

end

section
variable (hx : x = 1 + e)
include hx

private theorem one_lt_x : 1 < x := by num [H.pos]

/-- `ln x₊ ≥ 0.9 ε₁` -/
private theorem exp_le_x_sub : exp (0.9 * e) ≤ x - 4 * e ^ 2 :=
  calc exp (0.9 * e) ≤ 1 + 0.9 * e + (0.9 * e) ^ 2 := exp_le_quadratic (by linarith [H.pos]) (by linarith [H.le])
    _ ≤ x - 4 * e ^ 2 := by nlinarith [H.pos, H.le]

private theorem near_up (upper : n ≤ κ * N) (I : MoveInv N g L e x j s) (lt : s.1 < n) : MoveNear κ N g e j s := by
  have exp_le : exp (0.9 * e) ^ j * N ≤ s.1 := le_trans (by gcongr; exact H.exp_le_x_sub hx) I.le_rank
  have le_factor : (g : ℝ) ≤ s.2 := le_trans (by logs [hx]) I.le_factor
  have rank_le : (s.1 : ℝ) ≤ κ * N := by logs
  have le_rank : (N : ℝ) ≤ s.1 := le_trans (by logs) exp_le
  have total : exp (0.9 * e) ^ j ≤ 2 * κ := by logs
  exact { steps := H.steps_le total, le_rank := by logs, rank_le := by logs, le_factor := by logs }

/-- The case `n > N`. -/
private theorem reach_up (lower : N ≤ κ * n) (upper : n ≤ κ * N) (hr : r ≤ n) (J : ℕ) (I : MoveInv N g L e x j s)
    (lt : s.1 < n) (hJ : 2 * log (4 * κ) ≤ (j + J) * e) : Reach l c x L n (N ^ 2) r ((1 + ε) * (n / N) * g) J s := by
  induction J generalizing j s with
  | zero =>
    rw [Nat.cast_zero] at hJ
    linarith [(H.near_up hx upper I lt).steps, H.pos]
  | succ J ih =>
    have pos := H.pos
    have near := H.near_up hx upper I lt
    have inv := H.moveInv_next (.inl hx) near I
    refine ⟨H.applies (.inl hx) near I, ?_⟩
    simp only [Again, H.one_lt_x hx, ite_true]
    split_ifs with again
    · exact ih inv again (by push_cast at hJ ⊢; linarith)
    · refine ⟨hr.trans (not_lt.1 again),
        H.le_target_of_inv (.inl hx) inv (by push_cast; linarith [near.steps]) lower ?_⟩
      exact (H.next_mem (.inl hx) near).2.trans
        (mul_le_mul (by linarith) (Nat.cast_le.2 lt.le) s.1.cast_nonneg (by positivity))

/-- The case `n ≤ N` with `x = 1 + ε₁`. -/
private theorem reach_once (lower : N ≤ κ * n) (hr : r ≤ n) (le : n ≤ N) (close : N ≤ (1 + 2 * e) * n) (J : ℕ) :
    Reach l c x L n (N ^ 2) r ((1 + ε) * (n / N) * g) (J + 1) (N, g) := by
  have pos := H.pos
  have le_eps := H.le_eps
  have steps : 2 * e ≤ 2 * log (4 * κ) := by linarith [two_le_log H.two, H.le]
  have near : MoveNear κ N g e 0 (N, g) :=
    { steps := by simpa using steps, le_rank := by logs, rank_le := by logs, le_factor := by simpa using by logs }
  have le_next : N ≤ (moveStep l c x L (N, g)).1 := by logs [(H.next_mem (.inl hx) near).1, H.le, 1 ≤ x - 4 * e ^ 2]
  have ge := le.trans le_next
  have add_le : L ≤ C₂ * logb 2 N :=
    calc (L : ℝ) ≤ (1 : ℕ) * (1 + e) ^ 1 * L := by logs
      _ ≤ C₂ * logb 2 N := H.sum_le (by push_cast; linarith)
  have coef_le : (1 + e) * (1 + 2 * e) ≤ 1 + 1 / 2 * ε := by nlinarith [H.le]
  have factor_le : (1 + e) * g + L ≤ (1 + 1 / 2 * ε) * (n / N) * g + L := by
    gcongr
    logs
  refine ⟨H.applies (.inl hx) near moveInv_zero, ?_⟩
  simp only [Again, H.one_lt_x hx, ite_true, ge.not_gt, ite_false]
  refine ⟨hr.trans ge, H.le_target lower ?_⟩
  rw [cast_moveStep_snd, Rat.cast_natCast, hx]
  exact factor_le.trans (add_le_add_right add_le _)

end

variable (hx : x = 1 - e)
include hx

/-- `ln x₋ ≤ -0.9 ε₁` -/
private theorem x_le_exp : (x : ℝ) ≤ exp (-(0.9 * e)) := by linarith [add_one_le_exp (-(0.9 * e)), H.pos]

variable (lower : N ≤ κ * n)
include lower

private theorem near_down (I : MoveInv N g L e x j s) (ge : n ≤ s.1) : MoveNear κ N g e j s := by
  have x_pos : (0 : ℝ) < x := by linarith [H.le]
  have x_le := H.x_le_exp hx
  have one_le : 1 ≤ κ * (x : ℝ) ^ j := by logs [I.rank_le]
  have rank_le : (s.1 : ℝ) ≤ N := by logs [I.rank_le]
  have le_factor : (g : ℝ) ≤ κ * s.2 := by logs [I.le_factor, H.g_pos]
  have total : exp (0.9 * e) ^ j ≤ 2 * κ := by logs
  exact { steps := H.steps_le total, le_rank := by logs, rank_le := by logs, le_factor := by linarith [H.g_pos] }

/-- If the next application gives a rank less than `n`, then the rank is at most `(1 + 2 ε₁) n`. -/
private theorem le_of_next_lt (I : MoveInv N g L e x j s) (ge : n ≤ s.1) (lt : ¬n ≤ (next).1) :
    s.1 ≤ (1 + 2 * e) * n := by
  have one_le : 1 ≤ (1 + 2 * e) * (x - 4 * e ^ 2) := by
    rw [hx]
    nlinarith [H.le, show e ^ 3 ≤ e by logs [H.le], mul_pos H.pos H.pos, H.pos]
  logs [(H.next_mem (.inr hx) (H.near_down hx lower I ge)).1, (next).1 ≤ n, H.le_x_sub (.inr hx)]

/-- The case `n ≤ N` with `x = 1 - ε₁`. -/
private theorem reach_down (hr : r ≤ n) (J : ℕ) (I : MoveInv N g L e x j s) (ge : n ≤ s.1) (next_ge : n ≤ (next).1)
    (hJ : 2 * log (4 * κ) ≤ (j + J) * e) : Reach l c x L n (N ^ 2) r ((1 + ε) * (n / N) * g) J s := by
  have pos := H.pos
  have not_lt : ¬1 < x := by
    rw [← Rat.cast_lt (K := ℝ), hx]
    simpa using pos.le
  induction J generalizing j s with
  | zero =>
    rw [Nat.cast_zero] at hJ
    linarith [(H.near_down hx lower I ge).steps]
  | succ J ih =>
    have near := H.near_down hx lower I ge
    have inv := H.moveInv_next (.inr hx) near I
    refine ⟨H.applies (.inr hx) near I, ?_⟩
    simp only [Again, not_lt, ite_false]
    split_ifs with again
    · exact ih inv next_ge again (by push_cast at hJ ⊢; linarith)
    · exact ⟨hr.trans next_ge, H.le_target_of_inv (.inr hx) inv (by push_cast; linarith [near.steps]) lower
        (H.le_of_next_lt hx lower inv next_ge again)⟩

end MoveBig

private theorem moveBig (hκ : 2 ≤ κ) (rank : moveC κ c ≤ N) (factor : moveC κ c * logb 2 N ≤ g) (half : 2 * g < N) :
    MoveBig κ c N g (moveL c N) (moveLevel κ) (1 / moveM κ) := by
  have le_M := le_moveM hκ
  have two_le : 2 ≤ N := by linarith [add_two_le_moveC (c := c) hκ]
  exact {
    two := hκ, half
    pos := by num
    eps := (le_div_iff₀' (by positivity)).1 (moveM_mem hκ).2
    small := by logs
    xi := sub_le_comm.1 (two_sub_xi_moveLevel_le hκ)
    rank := by logs [moveC]
    factor := by logs [moveC]
    add := by logs [moveL, (Real.clog_bounds 2 N).1, clog_le_two_mul_logb two_le] }

/-- The numbers are as the proof chooses them. -/
theorem moveChoice (hκ : 2 ≤ κ) (hc : 8 ≤ c) (rank : moveC κ c ≤ N) (factor : moveC κ c * logb 2 N ≤ g)
    (half : 2 * g < N) :
    MoveChoice κ (1 / κ / 2) c N (1 / moveM κ) (xi (moveLevel κ)) (moveL c N) fun x =>
      moveStep (moveLevel κ) c x (moveL c N) where
  exponent := hc
  eps := by simpa only [div_div, mul_comm (κ : ℝ) 2, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using moveM_mem hκ
  xi := by simpa using two_sub_xi_moveLevel_le hκ
  add := (moveBig hκ rank factor half).add
  rank _ _ := ⟨sub_le_moveStep_fst, moveStep_fst_le (le_max_left ..) (le_max_right ..)⟩
  factor _ _ := rfl

/-- The proof of Proposition 20.4 for `f = g < N/2` and `ε = 1/(2 κ)`. -/
theorem reach_move (hκ : 2 ≤ κ) (rank : moveC κ c ≤ N) (factor : moveC κ c * logb 2 N ≤ g) (half : 2 * g < N)
    (lower : N ≤ κ * n) (upper : n ≤ κ * N) (hr : r ≤ n) :
    Reach (moveLevel κ) c (moveX κ c N n g) (moveL c N) n (N ^ 2) r ((1 + 1 / (2 * κ)) * (n / N) * g) (moveJ κ) (N,
      g) := by
  have H := moveBig hκ rank factor half
  have M_pos : (0 : ℝ) < moveM κ := one_div_pos.1 H.pos
  have hJ : 2 * log (4 * κ) ≤ ((0 : ℕ) + moveJ κ) * (1 / moveM κ : ℝ) := by logs [moveJ, log_le_clog (κ := κ)]
  unfold moveX
  split_ifs with down
  · exact H.reach_down (by simp) lower hr _ moveInv_zero down.1 down.2 hJ
  rcases lt_or_ge N n with lt | le
  · exact H.reach_up (by simp) lower upper hr _ moveInv_zero lt hJ
  · have close := H.le_of_next_lt (x := 1 - 1 / moveM κ) (by simp) lower moveInv_zero le fun h => down ⟨le, h⟩
    obtain ⟨J, e⟩ : ∃ J, moveJ κ = J + 1 :=
      Nat.exists_eq_succ_of_ne_zero (mul_ne_zero (by linarith [three_le_clog hκ]) (mod_cast M_pos.ne'))
    exact e ▸ H.reach_once (by simp) lower hr le close J

/-! ## The reductions -/

/-- The constant of Proposition 20.4 for `K = κ` and `ε = 1/κ`. -/
@[expose] def cMove (κ : ℕ) : ℕ := moveC κ (cRound (moveLevel κ))

/-- The numbers of Proposition 20.4 for `K = κ` and `ε = 1/κ`; the others are those of Theorem 20.1. -/
@[expose] noncomputable def setup (κ i₀ : ℕ) (R : RankRules := ⟨0, 0, 0⟩) : Setup :=
  let c := cRound (moveLevel κ)
  ⟨R, thmBBoth, c, moveLevel κ, moveJ κ, i₀, cMove κ, 1 / moveM κ, roundPick cB, moveL c,
    fun N x => moveStep (moveLevel κ) c x (moveL c N)⟩

theorem setup_start {i₀ R} : (setup κ i₀ R).start N n g = let c := cRound (moveLevel κ)
    (moveX κ c N n g, moveStep (moveLevel κ) c (moveX κ c N n g) (moveL c N) (N, g)) :=
  (apply_ite (fun x => (x, (setup κ i₀ R).next N x (N, g))) ..).symm

theorem poly_start {Γ : Ctx} {n N g : Γ.ι → ℕ} (κ c : ℕ) (hN : Poly Γ N) (hn : Poly Γ n) (hg : Poly Γ g) :
    Poly Γ fun i => let x := moveX κ c (N i) (n i) (g i)
      (x, moveStep (moveLevel κ) c x (moveL c (N i)) (N i, g i)) := by
  have given := hN.mk hg.rat_natCast
  refine (show Poly Γ fun i => moveL c (N i) by poly [moveL]).share ?_
  keep summand
  refine (poly_moveStep (moveLevel κ) c (.const (1 - 1 / moveM κ : ℚ)) summand given).share ?_
  keep down
  have up := poly_moveStep (moveLevel κ) c (.const (1 + 1 / moveM κ : ℚ)) summand given
  exact (Poly.ite' (.and (hn.nat_le hN) (hn.nat_le down.fst).weakenSub) ((Poly.const (1 - 1 / moveM κ : ℚ)).mk down)
    ((Poly.const (1 + 1 / moveM κ : ℚ)).mk up)).congr fun i =>
      (apply_ite (fun x => (x, moveStep (moveLevel κ) c x (moveL c (N i)) (N i, g i))) ..).symm

theorem RankRules.Quick.zero : RankRules.Quick ⟨0, 0, 0⟩ := ⟨Poly.fp (.const 0), Poly.fp (.const 0), Poly.fp (.const 0)⟩

theorem quick_setup (κ i₀ : ℕ) {R : RankRules} (rules : R.Quick) : (setup κ i₀ R).Quick := by
  have input := Poly.given (x := fun p : ℕ × ℚ × ℕ × ℚ => p)
  have rank := input.fst
  have add : Poly (.given fun p : ℕ × ℚ × ℕ × ℚ => p) fun p => moveL (cRound (moveLevel κ)) p.1 := by poly [moveL]
  exact ⟨(add.mk (poly_moveStep _ _ input.snd.fst add input.snd.snd)).fp, rules⟩

/-- The numbers of the library. -/
theorem Chosen.of_rat {K ε : ℝ} {Φ : Setup → ℕ → ℝ → ℝ → Prop} {κ i₀ R} (K' ε' : ℚ) (rules : RankRules.Quick R)
    (hK : K ≤ K') (pos : 0 < ε') (hε : ε' ≤ ε) (h : Φ (setup κ i₀ R) cB K' ε') : Chosen K ε Φ :=
  ⟨K', ε', _, quick_setup _ _ rules, ⟨fun _ => rfl, rfl, rfl⟩, hK, pos, hε, h⟩

/-- The same for `K' = j` and `ε' = 1/j`. -/
theorem Chosen.of_setup {K ε : ℝ} {Φ : Setup → ℕ → ℝ → ℝ → Prop} {κ i₀ R} {j : ℕ} (B : Setup)
    (made : B = setup κ i₀ R) (hK : K ≤ j) (hε : 1 / j ≤ ε) (h : Φ B cB j (1 / j)) (hj : 2 ≤ j := by assumption)
    (rules : R.Quick := by exact .zero) : Chosen K ε Φ :=
  .of_rat (κ := κ) (i₀ := i₀) j (1 / j) rules (mod_cast hK) (by positivity) (by push_cast; exact hε)
    (by push_cast; exact made ▸ h)

/-- The hypotheses of Proposition 20.4 for `K = κ`; `g` is the given integer and `r` the rank of the input. -/
structure MoveRange (κ N n g r : ℕ) (f : ℝ) : Prop where
  rank : cMove κ ≤ N
  factor : cMove κ * logb 2 N ≤ f
  lower : N ≤ κ * n
  upper : n ≤ κ * N
  given : f ≤ g ∧ g ≤ f + 2
  input : 1 ≤ r ∧ r ≤ n

namespace MoveRange

theorem of_le {K f : ℝ} (K_pos : 0 < K) (hK : K ≤ κ) (rank : cMove κ ≤ N) (factor : cMove κ * logb 2 N ≤ f)
    (lower : N / K ≤ n) (upper : n ≤ K * N) (given : f ≤ g ∧ g ≤ f + 2) (input : 1 ≤ r ∧ r ≤ n) :
    MoveRange κ N n g r f := ⟨rank, factor, by logs, by logs, given, input⟩

variable {f : ℝ} (hκ : 2 ≤ κ) (H : MoveRange κ N n g r f)
include hκ H

@[sign] private theorem two_le : 2 ≤ N := le_trans (by omega) ((add_two_le_moveC hκ).trans H.rank)

/-- `f` is replaced by the given integer, and `ε` by `ε/2`. -/
private theorem given_le : (1 + 1 / (2 * κ)) * (n / N) * g ≤ (1 + 1 / κ) * (n / N) * f := by
  have le_f : (4 * κ + 2 : ℝ) ≤ f := by
    logs [add_two_le_moveC (c := cRound (moveLevel κ)) hκ, H.factor, cMove, one_le_logb_natCast (H.two_le hκ)]
  have coef_le : (1 + 1 / (2 * κ)) * (f + 2) ≤ (1 + 1 / κ) * f := by
    field_simp
    nlinarith [show (0 : ℝ) < κ by positivity]
  logs [H.given.2]

/-- If `f ≥ N/2`, then `2^(n/2) ≤ 2^(n f/N)`. -/
private theorem half_le (h : N ≤ 2 * g) : r / 2 ≤ (1 + 1 / (2 * κ : ℝ)) * (n / N) * g :=
  calc (r / 2 : ℝ) ≤ n / 2 := by logs [H.input.2]
    _ ≤ n * g / N := by logs [H.two_le hκ]
    _ ≤ _ := by logs [H.two_le hκ]

end MoveRange

/-- P03 Proposition 20.4, for `K = κ` and `ε = 1/κ`, with the unitary implementation at the end of the proof. -/
theorem sivpBy_move [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow]
    (hκ : 2 ≤ κ) (i₀ : ℕ) {ι : Type} [Enc ι] {N n g r b : ι → ℕ} {f : ι → ℝ} (hN : PolyU (.of ι) N)
    (hn : PolyU (.of ι) n) (hg : Poly (.of ι) g) (hr : PolyU (.of ι) r) (hb : PolyU (.of ι) b)
    (H : ∀ i, MoveRange κ (N i) (n i) (g i) (r i) (f i)) (R : RankRules := ⟨0, 0, 0⟩) :
    SivpBy (BySivp N f fun i => N i ^ cMove κ) r (fun i => (1 + 1 / κ) * (n i / N i) * f i) (fun i => N i ^ cMove κ) b
      fun i => moveText (setup κ i₀ R) cB κ (1 / κ) (N i) (n i) (g i) (r i) := by
  refine .stored [20, 4, 1] (hN.toPoly.mk (hn.toPoly.mk hg)) ?_
  let given := Recorded fun i => (N i, n i, g i)
  have par : (Ctx.of given).Le (.of ι) (·.1.1) := Recorded.le
  have read : Poly (.of given) _ := Recorded.read
  replace hN : PolyU (.of given) fun p => N p.1.1 := .of_bd read.fst (hN.bd.le par)
  replace hn : PolyU (.of given) fun p => n p.1.1 := .of_bd read.snd.fst (hn.bd.le par)
  replace hg : Poly (.of given) fun p => g p.1.1 := read.snd.snd
  replace hr : PolyU (.of given) fun p => r p.1.1 := hr.le par
  replace hb : PolyU (.of given) fun p => b p.1.1 := hb.le par
  replace H (p : given) := H p.1.1
  have hc := hN.un_pow (cMove κ)
  have pos p := two_pos.trans_le ((H p).two_le hκ)
  let small (p : given) := N p.1.1 ≤ 2 * g p.1.1
  refine .ite (R := small) (by poly) hc hb ?_ ?_
  · exact sivpBy_lll (fun _ _ h => h.1) (polyU_on hc) (polyU_on hb)
      fun p => ((H p).half_le hκ p.2).trans ((H p).given_le hκ)
  have reach (p : {p // ¬small p}) := reach_move hκ (H p).rank ((H p).factor.trans (H p).given.1) (not_le.1 p.2)
    (H p).lower (H p).upper (H p).input.2
  have choice (p : {p // ¬small p}) :=
    moveChoice hκ (by unfold cRound; omega) (H p).rank ((H p).factor.trans (H p).given.1) (not_le.1 p.2)
  let c := cRound (moveLevel κ)
  let start (p : {p // ¬small p}) := (setup κ i₀ R).start (N p.1.1.1) (n p.1.1.1) (g p.1.1.1)
  have first := (Recorded.read (v := start)).congr fun _ => setup_start
  have large : (Ctx.of (Recorded start)).Le (.of given) (·.1.1.1) := Recorded.le.trans le_sub_val
  have summand : Poly (.of given) fun p => moveL c (N p.1.1) := by poly [moveL]
  have chain := sivpBy_reach (moveJ κ) _ (Nat.lt_size_self _).le (summand.le large) (hn.toPoly.le large)
    ((hN.un_pow 2).le large) (hr.le large) (hb.le large) first.fst ((hN.toPoly.mk hg.rat_natCast).le large)
    (fun _ => (H _).input.1) first.snd fun p => reach p.1.1
  have formed := (poly_on (poly_start κ c hN.toPoly hn.toPoly hg)).congr (a' := start) fun _ => setup_start.symm
  refine .provided (.stored (v := start) [20, 4, 2] formed ?_) choice
  refine .congr ?_ fun _ => by simp only [start, setup_start]; rfl
  refine chain.mono (fun w _ h => h.sivp_mono ?_ ?_) (fun p => (H p.1.1).given_le hκ) (hc.le large) fun p => ?_
  · simpa using (H w.1.1.1).given.1
  · exact Nat.pow_le_pow_right (pos _) (le_moveC hκ)
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (pos _) (mul_moveJ_le hκ)

variable (G : Type) [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Turned G]

/-- The situations of Proposition 20.4. -/
structure MoveAt (κ : ℕ) : Type where
  (N n g r : ℕ)
  f : ℝ
  V : QuantumCircuit G
  range : MoveRange κ N n g r f
  solves : SolvesUpTo V (SIVP N (2 ^ f)) (N ^ cMove κ)

instance : Enc (MoveAt G κ) := ⟨fun z => enc (UnaryNumber.mk z.N, UnaryNumber.mk z.n, z.g, UnaryNumber.mk z.r)⟩

/-- The programs of Proposition 20.4, for `K ≤ κ` and `ε ≥ 1/κ`; `C` can be chosen above the exponents of their time. -/
theorem exists_move {τ₀} (words : Words G τ₀) (hκ : 2 ≤ κ) : ∃ᵈ (s : MadeA) (s' : MadeM) (e : ℕ),
    ∀ K ε : ℝ, 0 < K → K ≤ κ → 1 / κ ≤ ε → ∀ _ : Form, let _ := Form.circuits G τ₀
      ∀ C ≥ cMove κ, Move G (setup κ 0) cB κ (1 / κ) K ε C (.made s s' e) := by
  let Γ := told (ι := Σ i : MoveAt G κ, {B : RatMatrix i.r i.r // HasIndependentColumns B}) (fun j => j.1.N)
    fun j => (((j.1.N, j.1.n, j.1.g), j.2.1), unary j.1.V.inputQubits, unary j.1.V.outputQubits)
  have par : Poly (.of (MoveAt G κ)) fun z => (UnaryNumber.mk z.N, UnaryNumber.mk z.n, z.g, UnaryNumber.mk z.r) :=
    Poly.self.of_enc fun _ => rfl
  have input : Poly Γ _ := .given
  have hN : PolyU Γ fun j => j.1.N := input.fst
  have hn : PolyU Γ fun j => j.1.n :=
    .of_bd input.snd.fst.fst.snd.fst (((PBd.const κ).mul hN.bd).of_le fun j => j.1.range.upper)
  have hr : PolyU Γ fun j => j.1.r := input.snd.fst.snd.enum_of_matrix.un
  have move [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow] :=
    (sivpBy_move hκ 0 par.fst par.snd.fst par.snd.snd.fst par.snd.snd.snd (.un_const 0) (·.range)).text
  obtain ⟨s, s', e, solves⟩ := ToSivp.exists_both words move (u := (·.N)) (g := fun z => (z.N, z.n, z.g)) (V := (·.V))
    (·.solves.1) (fun z E => z.solves.solver E) ((hN.mk (hn.mk (input.snd.fst.fst.snd.snd.mk hr))).of_enc fun _ => rfl)
    (·.fst) fun z => Nat.zero_lt_of_lt ((add_two_le_moveC hκ).trans z.range.rank)
  refine ⟨s, s', e, fun K ε K_pos hK hε φ C hC N n g f V rank factor lower upper le_g g_le hV => ?_⟩
  have f_nonneg : 0 ≤ f := (RoundRange.lg_nonneg ..).trans factor
  have pow_le : N ^ cMove κ ≤ N ^ C :=
    Nat.pow_le_pow_right (Nat.zero_lt_of_lt ((add_two_le_moveC hκ).trans (hC.trans rank))) hC
  have each r one_le le := solves φ ⟨N, n, g, r, f, V, .of_le K_pos hK (hC.trans rank) (le_trans (by gcongr) factor)
    lower upper ⟨le_g, g_le⟩ ⟨one_le, le⟩, hV.mono (.refl _) pow_le⟩
  refine ⟨fun r one_le le B hB => ((each r one_le le).1 _ (mod_cast pow_le) B hB).mono fun μ wins => wins.trans ?_,
    fun r one_le le => (each r one_le le).2⟩
  exact sivp_wins_mono (rpow_le_rpow_of_exponent_le one_le_two (by gcongr)) ..

theorem exists_level (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ κ : ℕ, 2 ≤ κ ∧ K ≤ κ ∧ 1 / κ ≤ ε := by
  obtain ⟨κ, h⟩ := exists_nat_ge (max 2 (max K (1 / ε)))
  simp only [max_le_iff] at h
  exact ⟨κ, mod_cast h.1, h.2.1, (one_div_le (by linarith) hε).2 h.2.2⟩

end QL.P03

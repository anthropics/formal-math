/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P03.Ranks.Round
public import QLStatement.P03.Solvers
public import QL.P03.Levels.Lwe
import QL.Num.Logs.Basic

/-! # Paper 3, proof of Theorem 20.1: the parameters

Throughout `ε = 1/κ` and `K ≤ κ`; `B` and `e` are the constant and the exponent of Theorem B, `M` is the constant of
Proposition 20.4. -/

public section

namespace QL.P03

open QL.Common Real

noncomputable instance (α : ℚ) : HasApp (lgInv α) := .ofEq (x := logb 2 (1 / α : ℚ)) (by simp [lgInv])

noncomputable instance (k q : ℕ) (α : ℚ) : HasApp (slope k q α) :=
  inferInstanceAs (HasApp (lgInv α ^ 2 / (4 * k * logb 2 q)))

section
variable (κ e M : ℕ) (a : LweArgs) (n k' q' : ℕ) (α' : ℚ)

/-- A number that `k` and the constant `C` exceed. -/
@[expose] def ranksT : ℕ := 10 ^ 4 * κ ^ 4 * (cSlack ^ 2 + e + M + 1)

/-- `N₀ = ⌊(1 - ε/8) N_*⌋` in part (a). -/
@[expose] noncomputable def redRank : ℕ := ⌊(1 - 1 / κ / 8) * rankStar a.k a.q a.α⌋₊

/-- `f₀ = ℓ_α/2 + O(lg k)` in part (a), an integer. -/
@[expose] def redFactor : ℕ := ceilLog (1 / a.α) / 2 + 1 + (5 * κ + 12) * Nat.clog 2 a.k

/-- An integer in `[f₀, f₀ + 2]` in part (b). -/
@[expose] noncomputable def attFactor (k q : ℕ) (α : ℚ) : ℕ := ⌈appUp ((1 - 1 / κ : ℚ) * slope k q α * n) 1⌉₊

/-- The increased dimension in part (c), where `ε` is decreased to `3/(5 κ)`. -/
@[expose] noncomputable def lweDim : ℕ :=
  max k' ⌊app (slope 1 q' α' / ((1 + 3 / (5 * κ) : ℚ) * slope a.k a.q a.α)) 4 - 1 / 16⌋₊

/-- `⌈N_*⌉` is the number of the `j` with `q^(2k) α^j > 1`; those below `m` are counted. -/
@[expose] def ceilStar (k m q : ℕ) (α : ℚ) : ℕ := (List.range m).countP fun j => 1 < (q ^ (2 * k) * α ^ j : ℚ)

end

variable {κ B e M C C' n k k' m q q' N p : ℕ} {a : LweArgs} {α α' : ℚ} {K K' ξ f : ℝ}

/-! ## `ℓ_α`, `N_*` and `ϑ` -/

section
variable {α : ℝ}

@[sign] theorem lgInv_pos (h₀ : 0 < α) (h₁ : α < 1) : 0 < lgInv α := logb_pos one_lt_two (one_lt_one_div h₀ h₁)

@[sign] theorem rankStar_nonneg (hα : 0 ≤ lgInv α) : 0 ≤ rankStar k q α :=
  div_nonneg (mul_nonneg (by positivity) (logb_natCast_nonneg _)) hα

@[sign] theorem slope_nonneg (k q : ℕ) (α : ℝ) : 0 ≤ slope k q α :=
  div_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (logb_natCast_nonneg q))

theorem slope_eq_div (k q : ℕ) (α : ℝ) : slope k q α = slope 1 q α / k := by
  unfold slope
  push_cast
  ring

variable (hα : 0 < lgInv α) (hq : lgInv α ≤ logb 2 q)
include hα hq

theorem two_mul_le_rankStar : 2 * k ≤ rankStar k q α := (le_div_iff₀ hα).2 (by gcongr)

variable (hk : 1 ≤ k)
include hk

theorem slope_pos : 0 < slope k q α := div_pos (pow_pos hα 2) (mul_pos (by positivity) (hα.trans_le hq))

/-- `ϑ N_* = ℓ_α/2` -/
theorem slope_mul_rankStar : slope k q α * rankStar k q α = lgInv α / 2 := by logs [slope, rankStar]

/-- `ϑ ≤ ℓ_α/(4 k)` -/
theorem slope_le : slope k q α ≤ lgInv α / (4 * k) := by logs [slope]

end

/-- Multiples of `N_*` are compared with integers by comparing rational numbers. -/
theorem logb_pow_mul_pow (hq : 0 < q) (hα : 0 < α) (hα' : α < 1) (t j : ℕ) :
    logb 2 (q ^ (2 * k * t) * α ^ j : ℚ) = (t * rankStar k q α - j) * lgInv α := by
  have lg_pos := lgInv_pos (α := α) (mod_cast hα) (mod_cast hα')
  rw [rankStar, sub_mul, mul_assoc (t : ℝ), div_mul_cancel₀ _ lg_pos.ne', lgInv]
  logs

theorem ceilStar_eq (hq : 0 < q) (hα : 0 < α) (hα' : α < 1) (le : ⌈rankStar k q α⌉₊ ≤ m) :
    ceilStar k m q α = ⌈rankStar k q α⌉₊ := by
  have counted (j : ℕ) : 1 < (q ^ (2 * k) * α ^ j : ℚ) ↔ j < ⌈rankStar k q α⌉₊ := by
    have lg := logb_pow_mul_pow (k := k) hq hα hα' 1 j
    rw [mul_one, Nat.cast_one, one_mul] at lg
    rw [Nat.lt_ceil, ← Rat.cast_lt (K := ℝ), Rat.cast_one, ← logb_pos_iff one_lt_two (by positivity), lg,
      mul_pos_iff_of_pos_right (lgInv_pos (mod_cast hα) (mod_cast hα')), sub_pos]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  simp [ceilStar, counted, List.range_add, List.countP_eq_length.2, List.countP_eq_zero.2]

/-- The check of the hypotheses of Theorem C that is common to parts (b) and (c). -/
theorem invertRange_of_star (hk : 1 ≤ k) (hq : 2 ≤ q) (hα : 0 < α ∧ α < 1) (eN : N = ⌈rankStar k q α⌉₊) (hN : 256 ≤ N)
    (lg : lgInv α ≤ logb 2 q ∧ logb 2 q ≤ 2 ^ N) (big : 3 * logb 2 (2 ^ 8 * √N) ≤ lgInv α) (hf : 0 ≤ f)
    (noise : f + lgInv α / 2 + lgNoise N ≤ lgInv α) (hp : logb 2 (2 ^ 8 * N / α) ≤ p) :
    InvertRange (2 ^ 8) N k q p α (2 ^ f) (1 / 4) := by
  have α_pos : (0 : ℝ) < α := mod_cast hα.1
  have lg_pos : 0 < lgInv α := lgInv_pos α_pos (mod_cast hα.2)
  have le_star : 2 * k ≤ rankStar k q α := two_mul_le_rankStar lg_pos lg.1
  have star_le : rankStar k q α ≤ N := eN ▸ Nat.le_ceil _
  have N_le : N ≤ rankStar k q α + 1 := eN ▸ (Nat.ceil_lt_add_one (by num)).le
  have star_mul : rankStar k q α * lgInv α = 2 * k * logb 2 q := div_mul_cancel₀ _ lg_pos.ne'
  have dim_le : 2 * k ≤ (N : ℝ) := le_star.trans star_le
  have exp_le : k * logb 2 q / N ≤ lgInv α / 2 := by logs
  have le_exp : lgInv α / 3 ≤ k * logb 2 q / N := by logs
  have root_le : 2 ^ 8 * √N ≤ (q : ℝ) ^ (k / N : ℝ) :=
    calc 2 ^ 8 * √N ≤ 2 ^ (lgInv α / 3) := by logs
      _ ≤ _ := by logs
  have sum_le : f + k * logb 2 q / N + lgNoise N ≤ lgInv α := by linarith
  refine ⟨by num, ⟨hk, by linarith⟩, ⟨hq, root_le, lg.2⟩,
    ⟨α_pos, one_le_rpow one_le_two hf, by norm_num, by norm_num⟩, ?_, hp⟩
  rw [mul_right_comm (2 ^ 8 : ℝ), ← two_rpow_lgNoise (by omega)]
  logs [lgInv]

namespace LweArgs.Valid

variable {C η θ : ℝ} {l : ℕ} (h : a.Valid)
include h

theorem lgInv_pos : 0 < lgInv a.α := P03.lgInv_pos h.α_mem.1 h.α_mem.2

theorem rankStar_nonneg : 0 ≤ rankStar a.k a.q a.α := P03.rankStar_nonneg h.lgInv_pos.le

theorem half_rankStar (hq : a.q = 2 ^ l) : rankStar a.k a.q a.α / 2 * lgInv a.α = a.k * l := by
  logs [rankStar, hq, h.lgInv_pos]

variable (hn : 2 ≤ n) (hC : 1 ≤ C)
include hn hC

theorem lg_bigQ_div : logb 2 (a.bigQ C n / a.α) = logb 2 (a.bigQ C n) + lgInv a.α := by
  rw [div_eq_mul_one_div, logb_mul (one_pos.trans_le (h.one_le_bigQ hn hC)).ne' (one_div_pos.2 h.α_mem.1).ne', lgInv]

/-- The estimate in the proof of part (a): Theorem B applies if `lg Q` is small compared with `ℓ_α` and `√n` is small
compared with `N_*`. -/
theorem inRange_of_small (hq : a.q = 2 ^ l) (_ : 0 ≤ η) (hθ : 0 ≤ θ ∧ θ ≤ (1 - η) / 2) (hξ : 2 - η ≤ ξ)
    (modulus : a.bigQ C n ≤ a.α * a.q) (noise : logb 2 (a.bigQ C n) ≤ η * lgInv a.α)
    (error : cSlack * √n ≤ θ * rankStar a.k a.q a.α)
    (rank : n ≤ (2 - η) * ((1 - η) / 2 - θ) * rankStar a.k a.q a.α) : a.InRange ξ C n := by
  obtain ⟨θ_nonneg, θ_le⟩ := hθ
  have lg_nonneg := logb_nonneg one_lt_two (h.one_le_bigQ hn hC)
  have lg_pos := h.lgInv_pos
  have le_main : (1 - η) * (rankStar a.k a.q a.α / 2) ≤ a.k * l / logb 2 (a.bigQ C n / a.α) := by
    rw [h.lg_bigQ_div hn hC, le_div_iff₀ (by linarith), ← h.half_rankStar hq]
    calc _ ≤ (1 - η) * (rankStar a.k a.q a.α / 2) * (η * lgInv a.α + lgInv a.α) := by
          gcongr
          exact mul_nonneg (by linarith) (by positivity)
      _ = (1 - η ^ 2) * (rankStar a.k a.q a.α / 2 * lgInv a.α) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (sub_le_self _ (sq_nonneg _))
  refine ⟨h, hn, l, hq, modulus, rank.trans ?_⟩
  calc (2 - η) * ((1 - η) / 2 - θ) * rankStar a.k a.q a.α ≤ ξ * ((1 - η) / 2 - θ) * rankStar a.k a.q a.α := by gcongr
    _ = ξ * ((1 - η) * (rankStar a.k a.q a.α / 2) - θ * rankStar a.k a.q a.α) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub le_main error) (by linarith)

end LweArgs.Valid

theorem LweArgs.Target.mono {ε ε' : ℝ} (h : a.Target K ε k' q' α') (le : ε' ≤ ε) : a.Target K ε' k' q' α' :=
  { h with slope := le_trans (by gcongr) h.slope }

@[sign] theorem LweArgs.Target.lgInv_pos {ε : ℝ} (h : a.Target K ε k' q' α') : 0 < lgInv α' :=
  P03.lgInv_pos (mod_cast h.rate.1) (mod_cast h.rate.2)

theorem le_lweDim : k' ≤ lweDim κ a k' q' α' := le_max_left ..

namespace LweArgs.Target

variable {ε : ℝ} (T : a.Target K ε k' q' α')
include T

private theorem lweDim_pos : (0 : ℝ) < lweDim κ a k' q' α' := mod_cast T.dim.trans le_lweDim

private theorem slope_mul :
    P03.slope (lweDim κ a k' q' α') q' α' * rankStar (lweDim κ a k' q' α') q' α' = lgInv α' / 2 :=
  slope_mul_rankStar T.lgInv_pos T.lg.1 (T.dim.trans le_lweDim)

private theorem rankStar_nonneg : 0 ≤ rankStar k q' α' := P03.rankStar_nonneg T.lgInv_pos.le

private theorem lgInv_le (hK : 1 ≤ K ∧ K ≤ κ) : lgInv a.α ≤ κ * lgInv α' := by logs [T.ratio.1]

end LweArgs.Target

theorem LweArgs.InRanks.mono (H : a.InRanks K C n) (hK : 1 ≤ K) (le : K ≤ K') (le' : C' ≤ C) : a.InRanks K' C' n :=
  have dim := H.dim
  have star_nonneg := H.valid.rankStar_nonneg
  { H with
    samples := by logs [H.samples]
    success := by logs [H.success]
    noise := by logs [H.noise]
    le_modulus := le_trans (by gcongr) H.le_modulus
    modulus_le := by logs [H.modulus_le]
    le_rank := le_trans (by gcongr) H.le_rank
    rank_le := H.rank_le.trans (by gcongr) }

/-! ## The dimension and the constant are large -/

/-- `C lg k ≤ k^K`; so «we may assume that `k` exceeds any given number». -/
theorem LweArgs.InRanks.le_dim_of_pow {T : ℕ} (H : a.InRanks κ C n) (hκ : 1 ≤ κ) (le : T ^ κ ≤ C) : T ≤ a.k := by
  have lg_le : lgInv a.α ≤ logb 2 a.q := (le_add_of_nonneg_right (RoundRange.lg_nonneg ..)).trans H.le_modulus
  have mul_le : C * logb 2 a.k ≤ (a.k : ℝ) ^ (κ : ℝ) := H.noise.trans (lg_le.trans H.modulus_le)
  have pow_le : C ≤ a.k ^ κ := by logs [one_le_logb_natCast H.dim, H.dim]
  exact (Nat.pow_le_pow_iff_left (by omega)).1 (le.trans pow_le)

/-- The hypotheses of Theorem 20.1 for `K = κ`, with `C` and `k` large; `B` is the constant of Theorem B. -/
@[sign] structure RanksBig (κ B e M : ℕ) (a : LweArgs) (n : ℕ) : Prop extends a.InRanks κ (ranksT κ e M) n where
  two : 2 ≤ κ
  one_le : 1 ≤ B
  const_le : B ≤ 256 ^ 12
  ranksT_le : ranksT κ e M ≤ a.k

namespace RanksBig

local notation "ε" => (1 / κ : ℝ)
local notation "ℓα" => lgInv a.α
local notation "ℓq" => logb 2 a.q
local notation "N⋆" => rankStar a.k a.q a.α
local notation "ϑ" => slope a.k a.q a.α
local notation "N₀" => redRank κ a
local notation "f₀" => redFactor κ a

variable (H : RanksBig κ B e M a n)
include H

@[sign] private theorem two_le : (2 : ℝ) ≤ κ := mod_cast H.two

private theorem eps_pos : 0 < ε := one_div_pos.2 (by linarith [H.two_le])

private theorem eps_le : ε ≤ 1 / 2 := one_div_le_one_div_of_le two_pos H.two_le

private theorem α_pos : (0 : ℝ) < a.α := H.valid.α_mem.1

private theorem one_le_lg : 1 ≤ logb 2 a.k := one_le_logb_natCast H.dim

theorem lg_modulus_le : ℓq ≤ (a.k : ℝ) ^ κ := rpow_natCast _ κ ▸ H.modulus_le

theorem lgInv_le : ℓα ≤ ℓq := (le_add_of_nonneg_right (RoundRange.lg_nonneg ..)).trans H.le_modulus

private theorem le_ranksT (j x : ℕ) (hj : j ≤ 4 := by norm_num) (hx : x ≤ cSlack ^ 2 + e + M + 1 := by omega) :
    10 ^ 4 * κ ^ j * x ≤ ranksT κ e M := by
  unfold ranksT
  gcongr

private theorem le_dim (j x : ℕ) (hj : j ≤ 4 := by norm_num) (hx : x ≤ cSlack ^ 2 + e + M + 1 := by omega) :
    10 ^ 4 * κ ^ j * x ≤ a.k := (H.le_ranksT j x hj hx).trans H.ranksT_le

private theorem pow_le_dim (j : ℕ) (hj : j ≤ 4 := by norm_num) : 10 ^ 4 * κ ^ j ≤ (a.k : ℝ) :=
  mod_cast (mul_one _).ge.trans (H.le_dim j 1 hj)

private theorem mul_le_dim : 10 ^ 4 * κ ≤ (a.k : ℝ) := by simpa using H.pow_le_dim 1

/-- Terms `O(lg k)` are small compared with `ℓ_α`. -/
private theorem mul_lg_le {t : ℝ} (j x : ℕ) (ht : t ≤ 10 ^ 4 * κ ^ j * x) (hj : j ≤ 4 := by norm_num)
    (hx : x ≤ cSlack ^ 2 + e + M + 1 := by omega) : t * logb 2 a.k ≤ ℓα := by
  have le_C : t ≤ ranksT κ e M := ht.trans (mod_cast H.le_ranksT j x hj hx)
  exact (mul_le_mul_of_nonneg_right le_C (logb_natCast_nonneg _)).trans H.noise

private theorem mul_lg_le_eps {t : ℝ} (ht : t ≤ 10 ^ 4 * κ) : t * logb 2 a.k ≤ ε * ℓα := by
  logs [H.mul_lg_le (t := 10 ^ 4 * κ ^ 2) 2 1 (by simp), H.one_le_lg]

theorem one_le_lgInv : 1 ≤ ℓα := by linarith [H.mul_lg_le (t := 1) 0 1 (by norm_num), H.one_le_lg]

theorem lower : 1 ≤ a.k ∧ 2 ≤ a.q ∧ 1 ≤ ℓα := ⟨H.valid.1, H.valid.two_le_q, H.one_le_lgInv⟩

private theorem lgInv_pos : 0 < ℓα := H.valid.lgInv_pos

/-- `2 k ≤ N_*` -/
theorem le_rankStar : 2 * a.k ≤ N⋆ := two_mul_le_rankStar H.lgInv_pos H.lgInv_le

@[sign] theorem rankStar_nonneg : 0 ≤ N⋆ := H.valid.rankStar_nonneg

/-- `N_* ≤ 2 k^(K + 1)` -/
theorem rankStar_le : N⋆ ≤ 2 * a.k ^ (κ + 1) := by logs [rankStar, H.one_le_lgInv, H.lg_modulus_le]

@[sign] private theorem slope_pos : 0 < ϑ := P03.slope_pos H.lgInv_pos H.lgInv_le H.valid.1

private theorem slope_mul : ϑ * N⋆ = ℓα / 2 := slope_mul_rankStar H.lgInv_pos H.lgInv_le H.valid.1

private theorem slope_le : ϑ ≤ ℓα / (4 * a.k) := P03.slope_le H.lgInv_pos H.lgInv_le H.valid.1

private theorem rankStar_le_mul : N⋆ ≤ n * κ := (div_le_iff₀ (by linarith [H.two_le])).1 H.le_rank

theorem samples_le : a.m ≤ a.k ^ κ := mod_cast H.samples

private theorem inv_success_le : (1 / a.δ : ℝ) ≤ a.k ^ κ := by logs [H.success, H.valid.δ_pos, H.dim]

theorem ceil_inv_success_le : ⌈1 / a.δ⌉₊ ≤ a.k ^ κ := Nat.ceil_le.2 (mod_cast H.inv_success_le)

@[sign] theorem two_le_rank : 2 ≤ n := by logs [H.rankStar_le_mul, H.le_rankStar, H.mul_le_dim]

theorem rank_le_pow : n ≤ a.k ^ (κ + 3) := by logs [H.rank_le, H.rankStar_le, H.mul_le_dim, H.dim]

/-- `k^K ≤ 2^N` -/
private theorem pow_le_two_pow (h : a.k ≤ 5 * κ * (N : ℝ)) : (a.k : ℝ) ^ κ ≤ 2 ^ N := by
  have le_root : 100 * κ ^ 2 ≤ √a.k := by logs [H.pow_le_dim 4]
  have lg_le : logb 2 a.k ≤ 4 * √a.k := by logs [H.dim, log √a.k ≤ √a.k]
  logs [κ * logb 2 a.k ≤ N]

/-! ## Part (a) -/

omit H in
theorem le_redRank : (1 - ε / 8) * N⋆ - 1 ≤ N₀ := (Nat.sub_one_lt_floor _).le

theorem redRank_le : N₀ ≤ (1 - ε / 8) * N⋆ := Nat.floor_le (mul_nonneg (by linarith [H.eps_le]) H.rankStar_nonneg)

/-- `N₀` is the least `j` with `q^(2 k (8 κ - 1)) α^(8 κ (j + 1)) < 1`. -/
theorem redRank_le_iff {j : ℕ} : N₀ ≤ j ↔ (a.q ^ (2 * a.k * (8 * κ - 1)) * a.α ^ (8 * κ * (j + 1)) : ℚ) < 1 := by
  have q_pos : 0 < a.q := two_pos.trans_le H.valid.two_le_q
  have α_pos : 0 < a.α := mod_cast H.α_pos
  have α_lt : a.α < 1 := mod_cast H.valid.α_mem.2
  rw [← Rat.cast_lt (K := ℝ), Rat.cast_one, ← logb_neg_iff one_lt_two (by positivity),
    logb_pow_mul_pow q_pos α_pos α_lt, ← not_le, mul_nonneg_iff_of_pos_right H.lgInv_pos, not_le, sub_neg,
    ← Nat.lt_succ_iff, redRank,
    Nat.floor_lt (mul_nonneg (by linarith [H.eps_le]) H.rankStar_nonneg), Nat.cast_sub (by linarith [H.two]),
    show (1 - ε / 8) * N⋆ = (8 * κ - 1) * N⋆ / (8 * κ) by field_simp, div_lt_iff₀' (by positivity)]
  push_cast
  rfl

private theorem redRank_le_rankStar : N₀ ≤ N⋆ :=
  H.redRank_le.trans (mul_le_of_le_one_left H.rankStar_nonneg (by linarith [H.eps_pos]))

private theorem mul_le_redRank : 15 / 16 * N⋆ - 1 ≤ N₀ :=
  le_trans (by gcongr; linarith [H.eps_le]) le_redRank

private theorem dim_le_redRank : (a.k : ℝ) ≤ N₀ := by linarith [H.mul_le_redRank, H.le_rankStar, H.mul_le_dim, H.two_le]

private theorem cast_redRank_le_pow : (N₀ : ℝ) ≤ a.k ^ (κ + 2) := by logs [H.redRank_le_rankStar, H.rankStar_le, H.dim]

theorem redRank_le_pow : N₀ ≤ a.k ^ (κ + 2) := mod_cast H.cast_redRank_le_pow

private theorem clog_mem : ℓα ≤ ceilLog (1 / a.α) ∧ ceilLog (1 / a.α) < ℓα + 1 := by
  obtain ⟨-, -, -, pos, lt, -⟩ := H.valid
  simpa [lgInv] using ceilLog_rat_bounds (one_le_one_div pos lt.le)

theorem le_redFactor : ℓα / 2 + (5 * κ + 12) * logb 2 a.k ≤ f₀ := by logs [redFactor, H.clog_mem.1]

/-- `f₀ = ℓ_α/2 + O(lg k) ≤ (1 + ε/16) ℓ_α/2` -/
theorem redFactor_le : f₀ ≤ (1 + ε / 16) * (ℓα / 2) :=
  calc (f₀ : ℝ) ≤ ℓα / 2 + (10 * κ + 26) * logb 2 a.k := by logs [redFactor, H.clog_mem.2, H.one_le_lg]
    _ ≤ _ := by linarith [H.mul_lg_le_eps (t := 32 * (10 * κ + 26)) (by logs)]

private theorem const_le_pow : (B : ℝ) ≤ a.k ^ 6 := by logs [H.const_le, H.pow_le_dim 4]

theorem two_le_redRank : 2 ≤ N₀ := H.dim.trans (mod_cast H.dim_le_redRank)

section
variable {r : ℕ} (hr : 2 ≤ r ∧ r ≤ redRank κ a)
include hr

private theorem rank_le_redRank_pow : (r : ℝ) ≤ a.k ^ (κ + 2) := mod_cast hr.2.trans H.redRank_le_pow

private theorem ell_le : a.ell r ≤ a.k ^ (3 * κ + 2) := by
  obtain ⟨-, -, -, -, -, δ_pos, -⟩ := H.valid
  refine (log_le_self (by positivity)).trans ?_
  logs [H.rank_le_redRank_pow hr, H.samples_le, H.inv_success_le, H.dim, hr.1]

private theorem one_le_bigQ : 1 ≤ a.bigQ B r := H.valid.one_le_bigQ hr.1 (mod_cast H.one_le)

/-- `lg Q = O(lg k)` -/
private theorem lg_bigQ_le : logb 2 (a.bigQ B r) ≤ (5 * κ + 14) * logb 2 a.k := by
  have log_mem : 0.5 ≤ log r ∧ log r ≤ r := ⟨by logs [hr.1], log_le_self r.cast_nonneg⟩
  have Q_le : a.bigQ B r ≤ a.k ^ (5 * κ + 14) := by
    logs [LweArgs.bigQ, H.ell_le hr, H.rank_le_redRank_pow hr, H.const_le_pow, H.valid.log_le_ell hr.1]
  logs [H.one_le_bigQ hr, H.dim]

/-- `lg Q ≤ (ε/16) ℓ_α` -/
private theorem lg_bigQ_le_eps : logb 2 (a.bigQ B r) ≤ ε / 16 * ℓα := by
  linarith [H.lg_bigQ_le hr, H.mul_lg_le_eps (t := 16 * (5 * κ + 14)) (by linarith [H.two_le])]

/-- `α q ≥ Q` -/
private theorem bigQ_le : a.bigQ B r ≤ a.α * a.q := by
  have lg_le : (5 * κ + 14) * logb 2 a.k ≤ ranksT κ e M * logb 2 a.k := by logs [H.le_ranksT 1 1, H.one_le_lg]
  logs [H.lg_bigQ_le hr, H.le_modulus, lgInv, H.α_pos, H.one_le_bigQ hr, H.valid.two_le_q]

private theorem error_term_le : cSlack * √r ≤ ε / 64 * N⋆ := by
  logs [H.le_dim 2 (cSlack ^ 2), H.le_rankStar, H.redRank_le_rankStar, hr.1, hr.2]

/-- Theorem B applies in all ranks from `2` up to `N₀`. -/
theorem red_inRange (hξ : 2 - ξ ≤ ε / 16) : a.InRange ξ B r := by
  obtain ⟨l, hq⟩ := H.power
  have eps_pos := H.eps_pos
  have eps_le := H.eps_le
  have coef_le : 1 - ε / 8 ≤ (2 - ε / 16) * ((1 - ε / 16) / 2 - ε / 64) := by nlinarith
  exact H.valid.inRange_of_small hr.1 (mod_cast H.one_le) hq (by positivity) ⟨by positivity, by linarith⟩
    (by linarith) (H.bigQ_le hr) (H.lg_bigQ_le_eps hr) (H.error_term_le hr)
    ((Nat.cast_le.2 hr.2).trans (H.redRank_le.trans (by gcongr)))

/-- In these ranks its factor is at most `2^f₀`. -/
theorem red_factor : a.factor B r ≤ 2 ^ (f₀ : ℝ) :=
  calc a.factor B r ≤ a.k ^ (5 * κ + 12) * 2 ^ (ℓα / 2) := by
        logs [LweArgs.factor, lgInv, H.ell_le hr, H.rank_le_redRank_pow hr, H.const_le_pow, H.α_pos, hr.1]
    _ ≤ 2 ^ (f₀ : ℝ) := by logs [H.le_redFactor, H.dim]

end

theorem le_redRank_of_const : M ≤ N₀ := by logs [H.le_dim 0 M, H.dim_le_redRank]

theorem lg_redRank_le : M * logb 2 N₀ ≤ f₀ := by
  logs [H.cast_redRank_le_pow, H.mul_lg_le (t := 2 * (M * (κ + 2))) 1 M (by logs), H.le_redFactor, H.two_le_redRank]

theorem redRank_le_mul : N₀ ≤ 2 * κ * n := by logs [H.redRank_le_rankStar, H.rankStar_le_mul]

theorem rank_le_mul_redRank : n ≤ 2 * κ * N₀ := by
  have star_le : N⋆ ≤ 2 * N₀ := by linarith [H.mul_le_redRank, H.le_rankStar, H.mul_le_dim, H.two_le]
  logs [H.rank_le]

/-- `f₀/N₀ ≤ (1 + ε/4) ϑ` -/
private theorem redFactor_div_le : f₀ / N₀ ≤ (1 + ε / 4) * ϑ := by
  have large : 10 ^ 4 ≤ ε * N⋆ := by logs [H.mul_le_dim, H.le_rankStar]
  have star_le : (1 + ε / 16) * N⋆ ≤ (1 + ε / 4) * N₀ :=
    calc (1 + ε / 16) * N⋆ ≤ (1 + ε / 4) * ((1 - ε / 8) * N⋆ - 1) := by nlinarith [H.eps_pos, H.eps_le]
      _ ≤ (1 + ε / 4) * N₀ := by gcongr; exact le_redRank
  logs [H.redFactor_le, H.slope_mul, H.two_le_redRank]

/-- `f ≤ (1 + ε/2) (1 + ε/4) ϑ n ≤ (1 + ε) ϑ n` -/
theorem red_result : (1 + 1 / (2 * κ : ℕ)) * (n / N₀) * f₀ ≤ (1 + ε) * ϑ * n :=
  calc _ ≤ (1 + ε / 2) * (1 + ε / 4) * ϑ * n := by logs [H.redFactor_div_le, H.two_le_redRank]
    _ ≤ (1 + ε) * ϑ * n := by gcongr; nlinarith [H.eps_le, H.eps_pos]

/-- The number of calls is `k^O(1)`, as `m` and `1/δ` are at most `k^K`. -/
theorem red_count : N₀ ^ M * a.count N₀ e ≤ a.k ^ ranksT κ e M := by
  have exp_le : (κ + 2) * M + (3 * κ + 2) * e ≤ ranksT κ e M := by logs [H.le_ranksT 1 (e + M + 1)]
  logs [LweArgs.count, H.redRank_le_pow, H.samples_le, H.ceil_inv_success_le, H.dim]

/-! ## Part (b) -/

private theorem att_nonneg : 0 ≤ (1 - ε) * ϑ * n := by logs [H.eps_le]

theorem attFactor_mem :
    (1 - ε) * ϑ * n ≤ attFactor κ n a.k a.q a.α ∧ attFactor κ n a.k a.q a.α ≤ (1 - ε) * ϑ * n + 2 := by
  have upper := natCeil_appUp_le (x := (1 - 1 / κ : ℚ) * ϑ * n) (by simpa using H.att_nonneg) 1
  exact ⟨by simpa [attFactor] using le_natCeil_appUp ((1 - 1 / κ : ℚ) * ϑ * n) 1,
    by simpa [attFactor, add_assoc, one_add_one_eq_two] using upper⟩

theorem le_rank_of_const : M ≤ n := by logs [H.le_dim 1 M, H.le_rankStar, H.rankStar_le_mul]

/-- `f₀ ≥ (1 - ε) ℓ_α/(2 K)` is large. -/
theorem lg_rank_le : M * logb 2 n ≤ (1 - ε) * ϑ * n := by
  have small : 4 * (M * (κ + 3) * κ) * logb 2 a.k ≤ ℓα := H.mul_lg_le 2 M (by logs)
  have lg_le : logb 2 n ≤ (κ + 3) * logb 2 a.k := by logs [H.rank_le_pow, H.dim]
  have half_le : 1 / 2 ≤ 1 - ε := by linarith [H.eps_le]
  calc M * logb 2 n ≤ (1 - ε) * ℓα / (2 * κ) := by logs [H.one_le_lg, H.lgInv_pos]
    _ ≤ (1 - ε) * ϑ * n := by logs [H.slope_mul, H.rankStar_le_mul, H.slope_pos, H.lgInv_pos]

theorem rank_le_mul_ceil : n ≤ 2 * κ * ⌈N⋆⌉₊ := by logs [H.rank_le]

theorem ceil_le_mul_rank : ⌈N⋆⌉₊ ≤ 2 * κ * n := by logs [H.rankStar_le_mul]

theorem ceil_le_pow : ⌈N⋆⌉₊ ≤ a.k ^ (κ + 1) * 2 := by logs [H.rankStar_le]

/-- The hypotheses of Lemma 19.3 hold in rank `N = ⌈N_*⌉`. -/
theorem att_invertRange (eN : N = ⌈N⋆⌉₊) (hp : logb 2 (2 ^ 8 * N / a.α) ≤ p) :
    InvertRange (2 ^ 8) N a.k a.q p a.α (2 ^ ((1 + 1 / (2 * κ : ℕ)) * (N / n) * ((1 - ε) * ϑ * n))) (1 / 4) := by
  obtain ⟨one_le_k, -, two_le_q, α_pos, α_lt, -⟩ := H.valid
  have eps_pos := H.eps_pos
  have eps_le := H.eps_le
  have slope_pos := H.slope_pos
  have lg_pos := H.lgInv_pos
  have le_N : 2 * a.k ≤ (N : ℝ) := H.le_rankStar.trans (eN ▸ Nat.le_ceil _)
  have N_le : N ≤ N⋆ + 1 := eN ▸ (Nat.ceil_lt_add_one H.rankStar_nonneg).le
  have hN : 256 ≤ N := by logs [H.mul_le_dim]
  have N_le_pow : N ≤ a.k ^ (κ + 2) := (eN ▸ H.ceil_le_pow).trans (Nat.mul_le_mul_left _ H.dim)
  have lg_small : 24 * logb 2 N ≤ ε * ℓα := by
    logs [H.mul_lg_le_eps (t := 24 * (κ + 2)) (by logs), logb 2 N ≤ (κ + 2) * logb 2 a.k]
  have slope_small : ϑ ≤ ε * ℓα / 8 :=
    calc ϑ ≤ ℓα / (4 * a.k) := H.slope_le
      _ ≤ ε * ℓα / 8 := by logs [H.mul_le_dim]
  have factor_le : (1 + ε / 2) * (1 - ε) * (ϑ * N) ≤ (1 - ε / 2) * (ℓα / 2 + ϑ) :=
    calc (1 + ε / 2) * (1 - ε) * (ϑ * N) ≤ (1 - ε / 2) * (ϑ * (N⋆ + 1)) := by gcongr <;> nlinarith
      _ = (1 - ε / 2) * (ℓα / 2 + ϑ) := by rw [← H.slope_mul]; ring
  have factor_eq : (1 + 1 / (2 * κ : ℕ)) * (N / n) * ((1 - ε) * ϑ * n) = (1 + ε / 2) * (1 - ε) * (ϑ * N) := by
    push_cast
    field_simp
  rw [factor_eq]
  refine invertRange_of_star one_le_k two_le_q ⟨α_pos, α_lt⟩ eN hN ⟨H.lgInv_le, ?_⟩ ?_ (by logs) ?_ hp
  · exact H.lg_modulus_le.trans (H.pow_le_two_pow (by logs))
  · linarith [lg_root_le hN, mul_le_mul_of_nonneg_right eps_le lg_pos.le]
  · linarith [lgNoise_le hN, mul_pos eps_pos slope_pos]

theorem att_count : 3 * n ^ M ≤ a.k ^ ranksT κ e M := by logs [H.le_ranksT 1 (M + 1), H.le_dim 0 1, H.rank_le_pow]

/-! ## Part (c) -/

local notation "ε'" => (3 / (5 * κ) : ℝ)
local notation "ℓα'" => lgInv α'
local notation "k''" => lweDim κ a k' q' α'
local notation "ϑ'" => slope k'' q' α'
local notation "N⋆'" => rankStar k'' q' α'

omit H in
/-- «We may decrease `ε`»: part (a) is applied with `ε'/3 = 1/(5 κ)`. -/
theorem lweEps_le : ε' ≤ ε := by num

private theorem eps'_pos : 0 < ε' := div_pos three_pos (by linarith [H.two_le])

private theorem eps'_le : ε' ≤ 1 / 2 := lweEps_le.trans H.eps_le

variable (T : a.Target K (1 / κ) k' q' α')
include T

/-- The real number `y` with `ϑ'(y) = (1 + ε') ϑ` lies between `k''` and `5/2 k''`. -/
private theorem lweDim_mem : k'' ≤ slope 1 q' α' / ((1 + ε') * ϑ) ∧ slope 1 q' α' / ((1 + ε') * ϑ) ≤ 5 / 2 * k'' := by
  have pos : 0 < (1 + ε') * ϑ := mul_pos (by linarith [H.eps'_pos]) H.slope_pos
  have one_le_dim : (1 : ℝ) ≤ k' := mod_cast T.dim
  have dim_le : k' ≤ slope 1 q' α' / ((1 + ε') * ϑ) := by
    rw [le_div_iff₀' pos, ← le_div_iff₀ (by linarith), ← slope_eq_div]
    exact (T.mono lweEps_le).slope
  have le_floor := sub_le_floor_app (slope 1 q' α' / ((1 + 3 / (5 * κ) : ℚ) * ϑ)) 4 (1 / 16)
  have le_max : (⌊app (slope 1 q' α' / ((1 + 3 / (5 * κ) : ℚ) * ϑ)) 4 - 1 / 16⌋₊ : ℝ) ≤ k'' := mod_cast le_max_right ..
  have dim_le_max : (k' : ℝ) ≤ k'' := mod_cast le_lweDim
  constructor
  · rw [lweDim, Nat.cast_max]
    exact max_le dim_le (floor_app_le (by linarith) (by push_cast; linarith))
  · have sub_le := le_floor.trans le_max
    push_cast at sub_le
    linarith

/-- `(1 + ε') ϑ ≤ ϑ'` -/
theorem le_slope_lweDim : (1 + ε') * ϑ ≤ ϑ' := by
  have pos : 0 < (1 + ε') * ϑ := mul_pos (by linarith [H.eps'_pos]) H.slope_pos
  rw [slope_eq_div k'', le_div_iff₀ T.lweDim_pos, ← le_div_iff₀' pos]
  exact (H.lweDim_mem T).1

/-- `ϑ' ≤ 5/2 (1 + ε') ϑ` -/
theorem slope_lweDim_le : ϑ' ≤ 5 / 2 * ((1 + ε') * ϑ) := by
  logs [slope_eq_div k'' q' α', (H.lweDim_mem T).2, T.lweDim_pos (κ := κ), H.eps'_pos]

private theorem slope_lweDim_pos : 0 < ϑ' :=
  (mul_pos (by linarith [H.eps'_pos]) H.slope_pos).trans_le (H.le_slope_lweDim T)

/-- `2 k' ℓ_q'/ℓ_α' = ℓ_α'/(2 ϑ')` -/
private theorem rankStar_lweDim : N⋆' = ℓα' / (2 * ϑ') := by
  have := H.slope_lweDim_pos T
  rw [← div_div, ← T.slope_mul (κ := κ)]
  field

omit T in
/-- `N_* = ℓ_α/(2 ϑ)` -/
private theorem rankStar_eq : N⋆ = ℓα / (2 * ϑ) := by
  rw [← div_div, ← H.slope_mul]
  field

variable (hK : 1 ≤ K ∧ K ≤ κ) (eN : N = ⌈rankStar (lweDim κ a k' q' α') q' α'⌉₊)
include hK eN

/-- The display in the proof of part (c). -/
private theorem lwe_factor_le : (1 + ε' / 3) * ϑ * N ≤ (1 - ε' / 3) * (ℓα' / 2) + κ * ℓα' / (2 * a.k) := by
  have eps_pos := H.eps'_pos
  have eps_le := H.eps'_le
  have lg_pos := T.lgInv_pos
  have N_le : N ≤ N⋆' + 1 := eN ▸ (Nat.ceil_lt_add_one T.rankStar_nonneg).le
  have main_le : ϑ * N⋆' ≤ ℓα' / 2 / (1 + ε') := by logs [H.rankStar_lweDim T, H.le_slope_lweDim T]
  have coef_le : (1 + ε' / 3) / (1 + ε') ≤ 1 - ε' / 3 := (div_le_iff₀ (by linarith)).2 (by nlinarith)
  have slope_le : 2 * ϑ ≤ κ * ℓα' / (2 * a.k) := by logs [H.slope_le, T.lgInv_le hK, H.lgInv_pos, H.dim]
  calc (1 + ε' / 3) * ϑ * N ≤ (1 + ε' / 3) * ϑ * (N⋆' + 1) := by gcongr
    _ = (1 + ε' / 3) * (ϑ * N⋆') + (1 + ε' / 3) * ϑ := by ring
    _ ≤ (1 + ε' / 3) * (ℓα' / 2 / (1 + ε')) + 2 * ϑ := by gcongr; linarith
    _ = (1 + ε' / 3) / (1 + ε') * (ℓα' / 2) + 2 * ϑ := by ring
    _ ≤ _ := by gcongr

/-- `m' ≥ N_*/(5 K)` -/
theorem le_lwe_rank : N⋆ / (5 * K) ≤ N := by
  have star_le : N⋆' ≤ N := eN ▸ Nat.le_ceil _
  have slope_le : ϑ' ≤ 5 * ϑ := by nlinarith [H.slope_lweDim_le T, H.eps'_le, H.slope_pos]
  logs [H.rankStar_eq, H.rankStar_lweDim T, H.slope_lweDim_pos T, T.ratio.1, hK.1, H.lgInv_pos, T.lgInv_pos]

/-- `m' ≤ 5 K N_*` -/
theorem lwe_rank_le : N ≤ 5 * K * N⋆ := by
  have N_le : N ≤ N⋆' + 1 := eN ▸ (Nat.ceil_lt_add_one T.rankStar_nonneg).le
  have slope_le : ϑ ≤ ϑ' := by logs [H.le_slope_lweDim T, H.eps'_pos]
  have star_le : N⋆' ≤ K * N⋆ := by logs [H.rankStar_eq, H.rankStar_lweDim T, T.ratio.2, T.lgInv_pos, H.lgInv_pos]
  logs [H.le_rankStar, H.dim]

theorem lwe_rank_le_pow : N ≤ a.k ^ (κ + 1) * (10 * κ) := by logs [H.lwe_rank_le T hK eN, H.rankStar_le]

private theorem dim_le_lwe_rank : 2 * a.k ≤ 5 * κ * (N : ℝ) := by logs [H.le_rankStar, H.le_lwe_rank T hK eN]

private theorem le_lwe_rank_const : 256 ≤ N := by logs [H.dim_le_lwe_rank T hK eN, H.mul_le_dim]

private theorem lg_lwe_rank_le : 36 * logb 2 N ≤ ε' * ℓα' := by
  have N_le : N ≤ a.k ^ (κ + 2) := by logs [H.lwe_rank_le_pow T hK eN, H.mul_le_dim]
  have small : 60 * (κ + 2) * κ * κ * logb 2 a.k ≤ ℓα := H.mul_lg_le 3 1 (by logs)
  logs [T.lgInv_le hK, H.le_lwe_rank_const T hK eN, logb 2 N ≤ (κ + 2) * logb 2 a.k]

/-- `ε ℓ_α'/6` exceeds `K ℓ_α'/(2 k) + lg (C √(m' ln (4 m')))`. -/
private theorem lwe_error_le : κ * ℓα' / (2 * a.k) + lgNoise N ≤ 1 / 6 * ε' * ℓα' := by
  have first_le : κ * ℓα' / (2 * a.k) ≤ ε' * ℓα' / 12 := by logs [H.pow_le_dim 2, T.lgInv_pos]
  linarith [lgNoise_le (H.le_lwe_rank_const T hK eN), H.lg_lwe_rank_le T hK eN]

/-- The hypotheses of Lemma 19.3 hold in rank `m'`. -/
theorem lwe_invertRange (hp : logb 2 (2 ^ 8 * N / α') ≤ p) :
    InvertRange (2 ^ 8) N k'' q' p α' (2 ^ ((1 + ε' / 3) * ϑ * N)) (1 / 4) := by
  have hN := H.le_lwe_rank_const T hK eN
  have lg_small := H.lg_lwe_rank_le T hK eN
  have one_le_k : (1 : ℝ) ≤ a.k := mod_cast H.valid.1
  refine invertRange_of_star (T.dim.trans le_lweDim) T.modulus T.rate eN hN ⟨T.lg.1, ?_⟩ ?_ (by positivity) ?_ hp
  · calc logb 2 q' ≤ a.k ^ K := T.lg.2
      _ ≤ a.k ^ κ := rpow_le_pow one_le_k hK.2
      _ ≤ 2 ^ N := H.pow_le_two_pow (by linarith [H.dim_le_lwe_rank T hK eN])
  · linarith [lg_root_le hN, mul_le_mul_of_nonneg_right H.eps'_le T.lgInv_pos.le, T.lgInv_pos]
  · linarith [H.lwe_factor_le T hK eN, H.lwe_error_le T hK eN]

end RanksBig

end QL.P03

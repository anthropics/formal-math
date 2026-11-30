/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Side.PartTwo
import QL.P03.Limits.Equivalence
import QL.P03.Sivp.FromSis
import QL.Analysis.Asymp.Tactic.Rules
import QL.Num.Logs.Basic

/-! # Paper 3, overview and Section 14: the ranks and factors of Theorems B and C agree; further sentences -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open Real

namespace LweArgs

variable {a : LweArgs} {ξ C c η : ℝ} {l n N : ℕ}

/-! ## The numbers `ℓ_δ`, `Q` and `γ` of Theorem B -/

section
variable (h : a.Valid)
include h

private theorem ell_mono (hn : 2 ≤ n) (le : n ≤ N) : a.ell n ≤ a.ell N := by
  simp only [ell, mul_div_assoc]
  gcongr

private theorem bigQ_mono (hC : 1 ≤ C) (hn : 2 ≤ n) (le : n ≤ N) : a.bigQ C n ≤ a.bigQ C N := by
  have ell_le : a.ell n ≤ a.ell N := ell_mono h hn le
  logs [bigQ, h.ell_pos hn, 0 < log n, log n ≤ log N]

/-- The factor of Theorem B is at least `α^(-1/2)`. -/
private theorem le_factor (hC : 1 ≤ C) (hn : 2 ≤ n) : (a.α : ℝ) ^ (-1 / 2 : ℝ) ≤ a.factor C n := by
  logs [factor, h.log_le_ell hn, h.α_mem.1, 1 / 2 ≤ a.ell n]

end

section
variable (h : a.Valid) (hc : 0 ≤ c) (poly : a.PolyBounded c N) (hn : 2 ≤ n) (le : n ≤ N)
include h hc poly hn le

omit hc in
private theorem ell_le_log : a.ell n ≤ (2 * c + 1) * log N :=
  (ell_mono h hn le).trans (by logs [ell, poly.samples, poly.success, h.one_le_div])

private theorem ell_le : a.ell n ≤ (2 * c + 1) * N := by logs [ell_le_log h poly hn le]

/-- The factor of Theorem B is at most a polynomial times `α^(-1/2)`. -/
private theorem factor_le (hC : 1 ≤ C) : a.factor C n ≤ C * (2 * c + 1) * N ^ 3 * (a.α : ℝ) ^ (-1 / 2 : ℝ) := by
  logs [factor, ell_le h hc poly hn le, h.ell_pos hn, h.α_mem.1]

end

private theorem bigQ_le (h : a.Valid) (hc : 0 ≤ c) (poly : a.PolyBounded c n) (hn : 2 ≤ n) (hC : 1 ≤ C)
    (large : C * (2 * c + 1) ≤ n) : a.bigQ C n ≤ n ^ 6 := by
  logs [bigQ, ell_le h hc poly hn le_rfl, h.ell_pos hn, log n ≤ n]

/-! ## The forms with `Õ`: abstract, overview and Table 14.1 -/

/-- PAPER. P03 Table 14.1, fifth row: the factor of Theorem B is `Õ(n^(5/4)) α^(-1/2)`. -/
theorem factor_le_log (h : a.Valid) (hC : 1 ≤ C) (poly : a.PolyBounded c n) (hn : 2 ≤ n) :
    a.factor C n ≤ C * √((2 * c + 1) * log n) * n ^ (5 / 4 : ℝ) * (a.α : ℝ) ^ (-1 / 2 : ℝ) := by
  have α_pos := h.α_mem.1
  rw [factor, mul_right_comm C]
  gcongr
  exact ell_le_log h poly hn le_rfl

/-- PAPER. P03 Table 14.1, fifth row: `Q = Õ(n^(5/2))`. -/
theorem bigQ_le_log (h : a.Valid) (hC : 1 ≤ C) (poly : a.PolyBounded c n) (hn : 2 ≤ n) :
    a.bigQ C n ≤ C * √(2 * c + 1) * log n * n ^ (5 / 2 : ℝ) :=
  calc a.bigQ C n ≤ C * n ^ (5 / 2 : ℝ) * √((2 * c + 1) * log n * log n) := by
        unfold bigQ
        gcongr
        exact ell_le_log h poly hn le_rfl
    _ = _ := by
      rw [mul_assoc _ (log n), sqrt_mul' _ (mul_self_nonneg _), sqrt_mul_self (log_natCast_nonneg n)]
      ring

/-- `lg (Q/α) = ℓ_α + (5/2) lg n + O(lg lg n)` -/
theorem lg_bigQ_div_mem (h : a.Valid) (hC : 1 ≤ C) (poly : a.PolyBounded c n) (hn : 2 ≤ n) :
    logb 2 (a.bigQ C n / a.α) ∈ Set.Icc (lgInv a.α + 5 / 2 * logb 2 n - 1)
      (lgInv a.α + 5 / 2 * logb 2 n + logb 2 (C * √(2 * c + 1) * log n)) := by
  have lower : n ^ (5 / 2 : ℝ) / 2 ≤ a.bigQ C n := by logs [bigQ, h.log_le_ell hn, 1 / 2 ≤ log n]
  have upper := bigQ_le_log h hC poly hn
  have pos := h.one_le_bigQ hn hC
  rw [h.lg_bigQ_div hn hC]
  constructor <;> logs

/-- PAPER. P03 Table 14.1, fifth row, with the terms that the table omits. -/
theorem inRange_of_le_table (h : a.Valid) (hC : 1 ≤ C) (poly : a.PolyBounded c n) (hn : 2 ≤ n)
    (hq : a.q = 2 ^ l) (hξ : 0 ≤ ξ) (modulus : a.bigQ C n ≤ a.α * a.q)
    (rank : n ≤ ξ * (a.k * l / (lgInv a.α + 5 / 2 * logb 2 n + logb 2 (C * √(2 * c + 1) * log n)) - cSlack * √n)) :
    a.InRange ξ C n := by
  have lg_pos : 0 < logb 2 (a.bigQ C n / a.α) := by
    rw [h.lg_bigQ_div hn hC]
    exact add_pos_of_nonneg_of_pos (logb_nonneg one_lt_two (h.one_le_bigQ hn hC)) h.lgInv_pos
  refine ⟨h, hn, l, hq, modulus, rank.trans ?_⟩
  gcongr
  exact (lg_bigQ_div_mem h hC poly hn).2

/-- PAPER. P03, the converse: Theorem B applies to no rank above about `2 k ℓ_q/(ℓ_α + (5/2) lg n)`. -/
theorem InRange.le_table (range : a.InRange ξ C n) (hC : 1 ≤ C) (poly : a.PolyBounded c n) (hξ : ξ ∈ Set.Icc 0 2) :
    n * (lgInv a.α + 5 / 2 * logb 2 n - 1) ≤ 2 * (a.k * logb 2 a.q) := by
  obtain ⟨h, hn, l, hq, -, rank⟩ := range
  have lower := (lg_bigQ_div_mem h hC poly hn).1
  have pos : 0 < lgInv a.α + 5 / 2 * logb 2 n - 1 := by linarith [h.lgInv_pos, one_le_logb_natCast hn]
  rw [← le_div_iff₀ pos, hq, logb_cast_two_pow, mul_div_assoc]
  calc (n : ℝ) ≤ ξ * (a.k * l / logb 2 (a.bigQ C n / a.α)) :=
        rank.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hξ.1)
    _ ≤ 2 * (a.k * l / (lgInv a.α + 5 / 2 * logb 2 n - 1)) := mul_le_mul hξ.2 (by gcongr)
        (div_nonneg (by positivity) (pos.le.trans lower)) zero_le_two

/-- PAPER. P03 Table 14.1, fourth row, with the terms that the table omits: the hypotheses and the factor of Proposition
16.5 for `α q ≥ Õ(n)` and the ranks up to about `k ℓ_q/(ℓ_α + lg n)`. -/
theorem minima_of_le_table (h : a.Valid) (hC : 1 ≤ C) (poly : a.PolyBounded c n) (hn : 2 ≤ n)
    (modulus : C * √((2 * c + 1) * log n) * n ≤ a.α * a.q)
    (rank : n * (lgInv a.α + logb 2 n + logb 2 (C * √((2 * c + 1) * log n))) ≤ a.k * l) :
    C * n * √(a.ell n) ≤ a.α * a.q ∧ n * logb 2 (C * n * √(a.ell n) / a.α) ≤ a.k * l ∧
      C * n ^ (3 / 2 : ℝ) * a.ell n / a.α ≤ C * (2 * c + 1) * log n * n ^ (3 / 2 : ℝ) / a.α := by
  have α_pos := h.α_mem.1
  have ell_pos := h.ell_pos hn
  have ell_le := ell_le_log h poly hn le_rfl
  have noise : C * n * √(a.ell n) ≤ C * √((2 * c + 1) * log n) * n := by
    rw [mul_right_comm]
    gcongr
  refine ⟨noise.trans modulus, le_trans ?_ rank, ?_⟩
  · gcongr
    logs [lgInv]
  · rw [mul_right_comm C, mul_assoc C (2 * c + 1)]
    gcongr

/-- PAPER. P03 Section 14: at `α ≈ n^(-1/2)` the factor of Theorem B is `Õ(n^(3/2))`, and `α q ≥ Q` requires a modulus
of at least about `n³`. -/
theorem factor_mem_at_root (h : a.Valid) (hC : 1 ≤ C) (poly : a.PolyBounded c n) (hn : 2 ≤ n)
    (low : 1 / (2 * √n) ≤ a.α) (high : a.α ≤ 1 / √n) :
    a.factor C n ∈ Set.Icc ((n : ℝ) ^ (3 / 2 : ℝ) / 2) (2 * C * √((2 * c + 1) * log n) * n ^ (3 / 2 : ℝ)) ∧
      (a.bigQ C n ≤ a.α * a.q → (n : ℝ) ^ 3 / 2 ≤ a.q) := by
  have α_pos := h.α_mem.1
  have root_le : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (a.α : ℝ) ^ (-1 / 2 : ℝ) := by logs
  have le_root : (a.α : ℝ) ^ (-1 / 2 : ℝ) ≤ 2 * n ^ (1 / 4 : ℝ) := by logs
  refine ⟨⟨?_, (factor_le_log h hC poly hn).trans ?_⟩, fun modulus => ?_⟩
  · logs [factor, h.log_le_ell hn, 1 / 4 ≤ a.ell n]
  · grw [le_root]
    logs
  · logs [bigQ, h.log_le_ell hn, 1 / 2 ≤ log n]

/-- PAPER. P03 Table 14.1, fifth row: for `ε ∈ (0, 1]`, large `n` and `ξ` close to `2`, Theorem B applies to the ranks
up to `(2 - ε) k ℓ_q/(ℓ_α + (5/2) lg n)`. -/
theorem eventually_inRange (hC : 1 ≤ C) (hc : 0 ≤ c) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (a : LweArgs) (l : ℕ) (ξ : ℝ), a.Valid → a.q = 2 ^ l → a.PolyBounded c n →
      2 - ε / 8 ≤ ξ → a.bigQ C n ≤ a.α * a.q → n ≤ (2 - ε) * (a.k * l / (lgInv a.α + 5 / 2 * logb 2 n)) →
        a.InRange ξ C n := by
  have small : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n ∧ logb 2 (C * √(2 * c + 1) * log n) ≤ ε / 8 * logb 2 n ∧
      cSlack * √n ≤ ε / 8 * n := by asymp
  filter_upwards [small] with n ⟨hn, lg_le, root_le⟩ a l ξ h hq poly hξ modulus rank
  refine inRange_of_le_table h hC poly hn hq (by linarith) modulus ?_
  have lg := one_le_logb_natCast hn
  have lg_pos := h.lgInv_pos
  have lower := (lg_bigQ_div_mem h hC poly hn).1.trans (lg_bigQ_div_mem h hC poly hn).2
  have denominator_pos := (lg_pos.trans_le (by linarith)).trans_le lower
  have lg_le_L : logb 2 n ≤ lgInv a.α + 5 / 2 * logb 2 n := by linarith
  set L := lgInv a.α + 5 / 2 * logb 2 n
  have L_pos : 0 < L := by positivity
  set X := a.k * l / L
  have X_nonneg : 0 ≤ X := by positivity
  have main : (1 - ε / 8) * X ≤ a.k * l / (L + logb 2 (C * √(2 * c + 1) * log n)) := by
    have longer : L + logb 2 (C * √(2 * c + 1) * log n) ≤ (1 + ε / 8) * L := by
      grw [lg_le, lg_le_L, add_mul, one_mul]
    rw [le_div_iff₀ denominator_pos]
    calc (1 - ε / 8) * X * (L + logb 2 (C * √(2 * c + 1) * log n)) ≤ (1 - ε / 8) * X * ((1 + ε / 8) * L) := by
          gcongr
          linarith
      _ = (1 - (ε / 8) ^ 2) * (a.k * l) := by rw [← div_mul_cancel₀ (a.k * l : ℝ) L_pos.ne']; ring
      _ ≤ a.k * l := mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))
  have error : cSlack * √n ≤ ε / 4 * X := by
    grw [root_le, rank]
    nlinarith [mul_nonneg (sq_nonneg ε) X_nonneg]
  calc (n : ℝ) ≤ (2 - ε) * X := rank
    _ ≤ (2 - ε / 8) * ((1 - ε / 8) * X - ε / 4 * X) := by nlinarith [mul_nonneg hε.le X_nonneg]
    _ ≤ ξ * ((1 - ε / 8) * X - ε / 4 * X) := mul_le_mul_of_nonneg_right hξ (by nlinarith)
    _ ≤ _ := by gcongr; linarith

/-- PAPER. P03: for `α = n^(-b)`, Theorem B applies to the ranks up to about `b/(b + 5/2) · 2 k ℓ_q/ℓ_α`. -/
theorem eventually_inRange_of_pow (hC : 1 ≤ C) (hc : 0 ≤ c) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (a : LweArgs) (l : ℕ) (ξ : ℝ), a.Valid → a.q = 2 ^ l → a.PolyBounded c n →
      2 - ε / 8 ≤ ξ → a.bigQ C n ≤ a.α * a.q → a.α = (n : ℝ) ^ (-b) →
        n ≤ (1 - ε / 2) * (b / (b + 5 / 2) * rankStar a.k a.q a.α) → a.InRange ξ C n := by
  filter_upwards [eventually_inRange hC hc hε hε', Filter.eventually_ge_atTop 2]
    with n applies hn a l ξ h hq poly hξ modulus rate rank
  have lg := one_le_logb_natCast hn
  have noise : lgInv a.α = b * logb 2 n := by logs [lgInv, rate]
  refine applies a l ξ h hq poly hξ modulus (rank.trans_eq ?_)
  rw [← h.half_rankStar hq, noise]
  field

/-! ## The ranks to which Theorem B applies -/

/-- No rank exceeds `N_*`. -/
theorem InRange.le_rankStar (H : a.InRange ξ C n) (hC : 1 ≤ C) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 2) :
    n ≤ rankStar a.k a.q a.α := by
  obtain ⟨h, hn, l, hq, -, le⟩ := H
  have lg_nonneg := logb_nonneg one_lt_two (h.one_le_bigQ hn hC)
  have lg_pos := h.lgInv_pos
  have star_nonneg := h.rankStar_nonneg
  have main_le : a.k * l / logb 2 (a.bigQ C n / a.α) ≤ rankStar a.k a.q a.α / 2 := by
    rw [h.lg_bigQ_div hn hC, div_le_iff₀ (by linarith), ← h.half_rankStar hq]
    gcongr
    exact le_add_of_nonneg_left lg_nonneg
  calc (n : ℝ) ≤ ξ * (rankStar a.k a.q a.α / 2 - 0) := le.trans (by gcongr; positivity)
    _ ≤ 2 * (rankStar a.k a.q a.α / 2 - 0) := by gcongr; linarith
    _ = rankStar a.k a.q a.α := by ring

/-- The case of ranks `n ≤ (1 - 4 η) N_*`. -/
private theorem inRange_of_small (h : a.Valid) (hq : a.q = 2 ^ l) (hn : 2 ≤ n) (hC : 1 ≤ C) (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 4) (hξ : 2 - η ≤ ξ) (modulus : a.bigQ C n ≤ a.α * a.q) (noise : logb 2 (a.bigQ C n) ≤ η * lgInv a.α)
    (error : cSlack * √n ≤ η * rankStar a.k a.q a.α) (rank : n ≤ (1 - 4 * η) * rankStar a.k a.q a.α) :
    a.InRange ξ C n :=
  h.inRange_of_small hn hC hq hη ⟨hη, by linarith⟩ hξ modulus noise error
    (rank.trans (mul_le_mul_of_nonneg_right (by nlinarith) h.rankStar_nonneg))

/-- PAPER. P03 Overview, «Main results», Section 14: the largest rank to which Theorem B applies is `N = ⌈N_*⌉` up to a
factor close to `1`. Here `ξ ≥ 2 - η/8`, `lg Q ≤ (η/8) ℓ_α`, and `N` exceeds a number that depends on `η` only. -/
theorem exists_isGreatest_inRange (h : a.Valid) (hq : a.q = 2 ^ l) (hC : 1 ≤ C) (hη : 0 < η) (hη' : η ≤ 1 / 2)
    (hξ : 2 - η / 8 ≤ ξ) (hξ' : ξ ≤ 2) (hN : N = ⌈rankStar a.k a.q a.α⌉₊) (large : (16 * cSlack / η) ^ 2 ≤ N)
    (modulus : a.bigQ C N ≤ a.α * a.q) (noise : logb 2 (a.bigQ C N) ≤ η / 8 * lgInv a.α) :
    ∃ n : ℕ, IsGreatest {n | a.InRange ξ C n} n ∧ (1 - η) * N ≤ n ∧ n ≤ N := by
  have le_N : rankStar a.k a.q a.α ≤ N := hN ▸ Nat.le_ceil _
  have N_le : N ≤ rankStar a.k a.q a.α + 1 := hN ▸ (Nat.ceil_lt_add_one h.rankStar_nonneg).le
  have slack : (1 : ℝ) ≤ cSlack := by norm_num [cSlack]
  have root_le : 16 * cSlack * √N ≤ η * N := by logs
  have mul_large : 16 * 1 * 32 ≤ η * N := by logs
  have half_le : η * N ≤ 1 / 2 * N := by gcongr
  have star_le : η * N ≤ η * rankStar a.k a.q a.α + 1 / 2 := by nlinarith
  have le_mul : η * rankStar a.k a.q a.α ≤ η * N := by gcongr
  have bounded n (H : a.InRange ξ C n) : n ≤ N := mod_cast (H.le_rankStar hC (by linarith) hξ').trans le_N
  let n₀ := ⌈(1 - η) * N⌉₊
  have le_n₀ : (1 - η) * N ≤ n₀ := Nat.le_ceil _
  have n₀_lt : n₀ < (1 - η) * N + 1 := Nat.ceil_lt_add_one (by linarith)
  have two_le : 2 ≤ n₀ := mod_cast (by linarith : (2 : ℝ) ≤ n₀)
  have n₀_le : n₀ ≤ N := mod_cast (by linarith : (n₀ : ℝ) ≤ N)
  have Q_le := bigQ_mono h hC two_le n₀_le
  have mem : a.InRange ξ C n₀ := by
    refine inRange_of_small h hq two_le hC (by positivity) (by linarith) hξ (Q_le.trans modulus)
      (le_trans ?_ noise) ?_ (by linarith)
    · logs [h.one_le_bigQ two_le hC]
    · linarith [show cSlack * √n₀ ≤ cSlack * √N by gcongr]
  classical
  exact ⟨N.findGreatest (a.InRange ξ C),
    ⟨Nat.findGreatest_spec n₀_le mem, fun n H => Nat.le_findGreatest (bounded n H) H⟩,
    le_n₀.trans (mod_cast Nat.le_findGreatest n₀_le mem), Nat.findGreatest_le N⟩

/-- Not vacuous: the hypotheses on the parameters can be satisfied in every rank and dimension. -/
theorem exists_largeLogs (hc : 0 ≤ c) (hn : 1 ≤ n) (η : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (a : LweArgs) (l : ℕ), a.k = k ∧ a.Valid ∧ a.q = 2 ^ l ∧ a.PolyBounded c n ∧ a.LargeLogs η n := by
  obtain ⟨s, hs⟩ := exists_nat_ge (48 / η * logb 2 n)
  obtain ⟨t, ht⟩ := exists_nat_ge (6 * logb 2 n)
  have one_le : (1 : ℝ) ≤ n ^ c := one_le_rpow (mod_cast hn) hc
  refine ⟨⟨k, 1, 2 ^ (s + 1 + t), 0, 1 / 2 ^ (s + 1), 1, false⟩, _, rfl,
    ⟨hk, le_rfl, Nat.le_self_pow (by omega) 2, by positivity, ?_, one_pos, le_rfl⟩, rfl,
    ⟨by simpa using one_le, by simpa using one_le⟩, ?_, ?_⟩
  · exact (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two s.succ_ne_zero)
  · logs [lgInv]
  · logs

private theorem LargeLogs.bigQ_le (H : a.LargeLogs η n) (h : a.Valid) (hc : 0 ≤ c) (poly : a.PolyBounded c n)
    (hn : 2 ≤ n) (hC : 1 ≤ C) (hη : 0 < η) (large : C * (2 * c + 1) ≤ n) :
    a.bigQ C n ≤ a.α * a.q ∧ logb 2 (a.bigQ C n) ≤ η / 8 * lgInv a.α := by
  have one_le := h.one_le_bigQ hn hC
  have lg_le : logb 2 (a.bigQ C n) ≤ 6 * logb 2 n := by logs [LweArgs.bigQ_le h hc poly hn hC large]
  have modulus : a.bigQ C n ≤ a.α * a.q := by logs [H.modulus, h.α_mem.1, h.2.2.1]
  have noise : 6 * logb 2 n ≤ η / 8 * lgInv a.α := by logs [H.noise]
  exact ⟨modulus, lg_le.trans noise⟩

/-- PAPER. P03 Overview, Section 14, first half: for large `n` Theorem B applies to the ranks `n ≤ (1 - η) N_*`, and its
factor is `α^(-1/2)` up to a polynomial. -/
theorem inRange_of_largeLogs (h : a.Valid) (hq : a.q = 2 ^ l) (hC : 1 ≤ C) (hc : 0 ≤ c) (hη : 0 < η) (hη' : η ≤ 1)
    (hξ : 2 - η / 8 ≤ ξ) (hn : 2 ≤ n) (large : max (C * (2 * c + 1)) ((8 * cSlack / η) ^ 2) ≤ n)
    (poly : a.PolyBounded c n) (logs : a.LargeLogs η n) (rank : n ≤ (1 - η) * rankStar a.k a.q a.α) :
    a.InRange ξ C n ∧ (a.α : ℝ) ^ (-1 / 2 : ℝ) ≤ a.factor C n ∧
      a.factor C n ≤ C * (2 * c + 1) * n ^ 3 * (a.α : ℝ) ^ (-1 / 2 : ℝ) := by
  obtain ⟨modulus, noise⟩ := logs.bigQ_le h hc poly hn hC hη (le_of_max_le_left large)
  have slack : 0 ≤ η * rankStar a.k a.q a.α := mul_nonneg hη.le h.rankStar_nonneg
  have root_le : 8 * cSlack * √n ≤ η * n := by logs [le_of_max_le_right large]
  have mul_le : η * n ≤ η * rankStar a.k a.q a.α := by gcongr; linarith
  exact ⟨inRange_of_small h hq hn hC (by positivity) (by linarith) hξ modulus noise (by linarith) (by linarith),
    le_factor h hC hn, factor_le h hc poly hn le_rfl hC⟩

/-! ## The comparison with Corollary 19.4 -/

/-- The factors of Theorem B in a rank `n ≤ N` and of Corollary 19.4 in the rank `N` agree up to a polynomial. -/
theorem factor_mem {C₃ : ℝ} (h : a.Valid) (hC : 1 ≤ C) (hC₃ : 1 ≤ C₃) (hc : 0 ≤ c) (hn : 2 ≤ n) (le : n ≤ N)
    (poly : a.PolyBounded c N) : let γ := (a.α : ℝ) ^ (-1 / 2 : ℝ) / (C₃ * √(N * log N))
    γ ≤ a.factor C n ∧ a.factor C n ≤ C * C₃ * (2 * c + 1) * N ^ 4 * γ := by
  have α_pos := h.α_mem.1
  have loss : C₃ * √(N * log N) ∈ Set.Icc 1 (C₃ * N) := by constructor <;> logs [1 / 2 ≤ log N, log N ≤ N]
  refine ⟨(div_le_self (by positivity) loss.1).trans (le_factor h hC hn), (factor_le h hc poly hn le hC).trans ?_⟩
  logs [loss.1, loss.2]

/-- PAPER. P03 Overview, Section 14, second half: the largest rank `n` of Theorem B and its factor agree with the rank
`N` and the factor `γ` of Corollary 19.4, up to a factor close to `1` and a polynomial factor. -/
theorem exists_isGreatest_of_largeLogs {C₃ : ℝ} (h : a.Valid) (hq : a.q = 2 ^ l) (hC : 1 ≤ C) (hC₃ : 1 ≤ C₃)
    (hc : 0 ≤ c) (hη : 0 < η) (hη' : η ≤ 1 / 2) (hξ : 2 - η / 8 ≤ ξ) (hξ' : ξ ≤ 2) (hN : N = ⌈rankStar a.k a.q a.α⌉₊)
    (large : max (C * (2 * c + 1)) ((16 * cSlack / η) ^ 2) ≤ N) (poly : a.PolyBounded c N) (logs : a.LargeLogs η N) :
    let γ := (a.α : ℝ) ^ (-1 / 2 : ℝ) / (C₃ * √(N * log N))
    ∃ n : ℕ, IsGreatest {n | a.InRange ξ C n} n ∧ ((1 - η) * N ≤ n ∧ n ≤ N) ∧
      γ ≤ a.factor C n ∧ a.factor C n ≤ C * C₃ * (2 * c + 1) * N ^ 4 * γ := by
  have two_le : 2 ≤ N := by logs [le_of_max_le_right large, cSlack]
  obtain ⟨modulus, noise⟩ := logs.bigQ_le h hc poly two_le hC hη (le_of_max_le_left large)
  obtain ⟨n, greatest, near⟩ :=
    exists_isGreatest_inRange h hq hC hη hη' hξ hξ' hN (le_of_max_le_right large) modulus noise
  exact ⟨n, greatest, near, factor_mem h hC hC₃ hc greatest.1.2.1 near.2 poly⟩

/-- PAPER. P03 Overview, «Main results», Section 14: in the rank `N = ⌈N_*⌉` and under the hypotheses of Corollary 19.4,
Theorem C applies with a factor `γ` that agrees with that of Theorem B up to a polynomial. -/
theorem invertRange_atRank (hC : 1 ≤ C) (hc : 0 ≤ c) : AtRank (2 ^ 8) 18 (2 ^ 9) (2 ^ 8) fun N k q p α γ =>
    InvertRange (2 ^ 8) N k q p α γ (1 / 4) ∧ ∀ a : LweArgs, a.Valid → a.α = α → a.PolyBounded c N →
      γ ≤ a.factor C N ∧ a.factor C N ≤ C * 2 ^ 9 * (2 * c + 1) * N ^ 4 * γ := by
  intro k q p α hk hq hα hα' lq lα N large le_lα lα_le lq_le sq_le hp
  refine ⟨P03.InRange.atRank (fun _ _ _ _ _ _ => id) k q p α hk hq hα hα' large le_lα lα_le lq_le sq_le hp, ?_⟩
  rintro a h rfl poly
  exact factor_mem h hC (by norm_num) hc (mod_cast (by linarith : (2 : ℝ) ≤ N)) le_rfl poly

end LweArgs

/-- PAPER. P03 Overview, «Further results», Section 14: Theorem B applies to the distinguisher of Corollary 18.10 if `q`
is a power of two, `q ≥ 5 Q β` and the rank satisfies the bound of that theorem. -/
theorem SolvesSIS.inRange {G : Type} [Gates G] [Gates.Matrices G] {V : QL.Common.QuantumCircuit G} {C₀ k m q l n : ℕ}
    {β ξ C : ℝ} {α δ : ℚ} (h : SolvesSIS k m q β α δ V) (hC₀ : 1 ≤ C₀) (hn : 2 ≤ n) (hq : q = 2 ^ l) :
    let Q := (sisArgs C₀ k m q α δ).bigQ C n
    5 * Q * β ≤ q → n ≤ ξ * (k * l / logb 2 (Q / α) - cSlack * √n) → (sisArgs C₀ k m q α δ).InRange ξ C n := by
  intro Q modulus rank
  obtain ⟨hk, hm, two_le, α_pos, α_lt, δ_pos, δ_le⟩ := h.valid (p := 0) (s := false)
  have one_le : (1 : ℚ) ≤ C₀ := mod_cast hC₀
  refine ⟨⟨hk, hm, two_le, α_pos, α_lt, div_pos δ_pos (one_pos.trans_le one_le),
    (div_le_self δ_pos.le one_le).trans δ_le⟩, hn, l, hq, ?_, rank⟩
  have β_pos : 0 < β := one_pos.trans_le h.2.2.2.1
  calc Q = 1 / (5 * β) * (5 * Q * β) := by field
    _ ≤ 1 / (5 * β) * q := by gcongr
    _ ≤ α * q := by grw [h.le_α]

/-! ## Further sentences of Section 14 -/

open QL.Common

variable {n : ℕ}

/-- P03 Section 14; the program is that of Theorem C. -/
theorem Inverts.atRank [Invert.Methods] {P : PolyOracleProgram} (h : Inverts (2 ^ 8) P) :
    InvertsAtRank (2 ^ 8) 18 (2 ^ 9) (2 ^ 8) P := by
  obtain ⟨f, inverts⟩ := h
  refine ⟨f, InRange.atRank fun N k q p α γ range _ => ?_⟩
  obtain ⟨maps, finds⟩ := inverts N k q p
  have one_le : 1 ≤ N := Nat.one_le_cast.1 (show (1 : ℝ) ≤ N by linarith [range.rank])
  refine ⟨fun x => (maps one_le range.dim.1 x).1, fun s Z hZ => le_trans ?_ (finds α γ _ range s Z hZ)⟩
  linarith [show (2 : ℝ) ^ (-N / 8 : ℝ) ≤ 1 / 4 by logs [range.rank]]

/-- PAPER. P03 Section 16.1: for `j = n` the algorithm of Proposition 16.1 is an algorithm as in Definition 15.2 in rank
`n` with `g = C n γ`, `g' = 1` and `A = H = ∞`. -/
theorem TransferFromSVP.transfers {G : Type} [Gates G] [Gates.Matrices G] [Enc G] {C : ℕ} {A : Both}
    (h : TransferFromSVP G C A) [Form] {γ : ℚ} {V : QuantumCircuit G} (hn : 16 ≤ n) (hγ : 1 ≤ γ) (x : RatMatrix n n × ℚ)
    (hx : (Transfer (C * n * γ) 1 ⊤ ⊤ n).IsInstance x) : let b := bitSize (x.1, x.2, γ) ^ C
    SolvesUpTo V (SVP (n + 1) γ) b → A.UsesUpTo (γ, x.1, x.2, n) V b (C * b ^ 3) (C * n) fun μ =>
      1 / 2 ≤ (Transfer (C * n * γ) 1 ⊤ ⊤ n).wins x μ := by
  obtain ⟨_, _, _, -, forms⟩ := h
  obtain ⟨_, transfers⟩ := forms inferInstance
  intro b solves
  obtain ⟨μ, found, uses⟩ := (transfers n n γ x.2 x.1 V hn hγ hx.1 hx.2.1 (by omega) le_rfl solves).2
  refine ⟨μ, found.trans (PMF.pr_mono _ ?_), uses⟩
  rintro _ ⟨v | y, rfl, sol⟩
  · exact ⟨_, rfl, ⟨fun k => (sol.2 k).1, sol.1⟩, fun k => (sol.2 k).2⟩
  · exact ⟨_, rfl, sol⟩

/-- PAPER. P03 Section 14, on Corollary 18.9: the factor `C n √γ` is smaller than `√(n + 3) γ/2` only if `γ` is at least
of the order of `n`. -/
theorem lt_of_factor_lt_folklore {C γ : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ C) (hγ : 0 ≤ γ)
    (h : C * n * √γ < 1 / 2 * √(n + 3) * γ) : C ^ 2 * n < γ := by
  have folklore : 1 / 2 * √(n + 3) * γ ≤ √n * √γ * √γ := by
    rw [mul_assoc √n, mul_self_sqrt hγ]
    logs [√(n + 3) ≤ 2 * √n]
  have cancelled : C * √n * √n < √n * √γ := by
    rw [mul_assoc, mul_self_sqrt n.cast_nonneg]
    exact lt_of_mul_lt_mul_right (h.trans_le folklore) (sqrt_nonneg γ)
  have root_lt : C * √n < √γ := lt_of_mul_lt_mul_right (cancelled.trans_eq (mul_comm ..)) (sqrt_nonneg _)
  calc C ^ 2 * n = (C * √n) ^ 2 := by rw [mul_pow, sq_sqrt n.cast_nonneg]
    _ < √γ ^ 2 := by gcongr
    _ = γ := sq_sqrt hγ

/-- PAPER. P03, after Corollary 18.10: the factor `C n^(5/4) √(ℓ β)` is smaller than `D √n β` only if `β` is at least
about `n^(3/2)`. -/
theorem lt_of_factor_lt_classical {C D ℓ β : ℝ} (hn : 1 ≤ n) (hC : 0 < C) (hD : 0 < D) (hℓ : 0 < ℓ) (hβ : 0 < β)
    (h : C * n ^ (5 / 4 : ℝ) * √(ℓ * β) < D * √n * β) : (C / D) ^ 2 * ℓ * n ^ (3 / 2 : ℝ) < β := by
  have cancelled : C / D * √ℓ * n ^ (3 / 4 : ℝ) < √β := by logs
  logs

/-- PAPER. P03, after Proposition 16.5: its factor is `√n` times `n/α`, the factor of P02 Theorem C, up to the
logarithmic factor `C ℓ_δ`. -/
theorem minimaFactor_eq (a : LweArgs) (C : ℝ) (hn : 1 ≤ n) :
    C * n ^ (3 / 2 : ℝ) * a.ell n / a.α = √n * (n / a.α) * (C * a.ell n) := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, rpow_add_one (by positivity), ← sqrt_eq_rpow]
  ring

/-- PAPER. P03 Section 14: the condition on the two sets of parameters is the condition `ϑ' ≥ (1 + ε) ϑ` of Theorem 20.1
(c). -/
theorem slope_le_iff {k q k' q' : ℕ} {α α' ε : ℝ} (hk : 1 ≤ k) (hq : 2 ≤ q) (hk' : 1 ≤ k') (hq' : 2 ≤ q')
    (hα : 0 < lgInv α) (hα' : 0 < lgInv α') (hε : 0 < ε) : (1 + ε) * slope k q α ≤ slope k' q' α' ↔
      k' * logb 2 q' / lgInv α' ^ 2 ≤ k * logb 2 q / ((1 + ε) * lgInv α ^ 2) := by
  have lg := one_le_logb_natCast hq
  have lg' := one_le_logb_natCast hq'
  rw [slope, slope, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro <;> linarith

/-- PAPER. P03 Overview, «Informal description of the method»: the conditions on the basis are the bounds `H = ℓ_q` and
`A = k ℓ_q - n` of Theorem 16.3 for `2^t = ϱ`. -/
theorem bounds_iff {k q : ℕ} {b : Fin n → RatVector n} {ϱ : ℝ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hb : LinearIndependent ℝ fun i => toSpace (b i)) (hϱ : 0 < ϱ) :
    (height (fun i => toSpace (b i)) (logb 2 ϱ) ≤ logb 2 q ↔
      ∀ i, ‖gramSchmidt ℝ (fun i => toSpace (b i)) i‖ ≤ q * ϱ) ∧
    (area (fun i => toSpace (b i)) (logb 2 ϱ) ≤ k * logb 2 q - n ↔
      ∏ i, max 1 (‖gramSchmidt ℝ (fun i => toSpace (b i)) i‖ / ϱ) ≤ 2⁻¹ ^ n * q ^ k) := by
  have pos := (norm_gs_pos hb ⟨0, hn⟩).trans_le (Euclid.norm_gramSchmidtVector_le_maxGramSchmidtNorm _ _)
  refine ⟨?_, ?_⟩
  · rw [height_le_logb pos hϱ (by positivity), div_le_iff₀ hϱ]
    exact ⟨fun le i => (Euclid.norm_gramSchmidtVector_le_maxGramSchmidtNorm _ i).trans le,
      Euclid.maxGramSchmidtNorm_le (by positivity)⟩
  · rw [← area_le_logb hb hϱ (by positivity), show logb 2 (2⁻¹ ^ n * q ^ k) = k * logb 2 q - n by logs]

/-- PAPER. P03 Section 14: if numbers `pᵢ` with mean `0` are only known to be at most `ℓ/2`, then `A` may be close to
the rank times `ℓ`, namely `n ℓ` in rank `n + 1`. -/
theorem exists_defect_eq {l : ℝ} (hn : 1 ≤ n) (hl : 0 ≤ l) : ∃ p : Fin (n + 1) → ℝ,
    ∑ i, p i = 0 ∧ (∀ i, p i ≤ l / 2) ∧ ∑ i, max 0 (p i + l / 2) = n * l := by
  have last : -(n * (l / 2)) + l / 2 ≤ 0 := by nlinarith [Nat.one_le_cast (α := ℝ).2 hn]
  refine ⟨Fin.snoc (fun _ => l / 2) (-(n * (l / 2))), by simp [Fin.sum_univ_castSucc], fun i => ?_, ?_⟩
  · cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc] <;> linarith
  · simp [Fin.sum_univ_castSucc, hl, last]

/-- PAPER. P03 Section 14: if numbers `pᵢ` with mean `0` lie in `[-ℓ_α/2, ℓ_α/2]`, then `2^A ≤ q^k` in all ranks
`n ≤ 2 k ℓ_q/ℓ_α`. -/
theorem two_rpow_defect_le {k q : ℕ} {α : ℝ} {p : Fin n → ℝ} (hq : 1 ≤ q) (hα : 0 < α) (hα' : α < 1)
    (mean : ∑ i, p i = 0) (mem : ∀ i, p i ∈ Set.Icc (-lgInv α / 2) (lgInv α / 2)) (rank : n ≤ rankStar k q α) :
    (2 : ℝ) ^ ∑ i, max 0 (p i + lgInv α / 2) ≤ q ^ k := by
  calc (2 : ℝ) ^ ∑ i, max 0 (p i + lgInv α / 2) = 2 ^ (n * lgInv α / 2) := by
        rw [Prelim.defect_eq mean fun i => (mem i).1]
    _ ≤ 2 ^ (k * logb 2 q) := by gcongr; exacts [one_le_two, by logs [rankStar, lgInv_pos hα hα']]
    _ = q ^ k := by logs

end QL.P03

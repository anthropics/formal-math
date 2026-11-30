/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Peel.Algorithm
import QL.P03.Peel.Peeling
import QL.Num.Logs.Basic

/-! # Paper 3, Lemma 17.10: the normalized log-profile of the output of Peel

The argument is first carried out for the numbers that a run yields, with the rounding errors of Appendix B.3: `δ` in
the threshold for a primal step (`ε' = 2^(-n)` in the printed proof) and `κ` in the numbers `c`. -/

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open Euclid Real Finset

/-! ## The numbers of a run -/

/-- A run with `j` iterations of step 1, `m + 1` iterations of step 2 and `r_* = q + 1`: the values `U i` of the blocks
and the entries `p i` of the normalized log-profile. -/
structure Run : Type where
  (j m q : ℕ)
  (w t c δ κ : ℝ)
  (U p : ℕ → ℝ)

/-- The function `φ(y) = min {1, e^(-y)}`. -/
noncomputable def phi (y : ℝ) : ℝ := min 1 (exp (-y))

theorem phi_nonneg (y : ℝ) : 0 ≤ phi y := le_min zero_le_one (exp_pos _).le

theorem phi_le_one (y : ℝ) : phi y ≤ 1 := min_le_left ..

/-- Because `φ' ≥ -1`. -/
theorem phi_le_add {y d : ℝ} (hd : 0 ≤ d) : phi y ≤ exp (-(y + d)) + d := by
  obtain neg | pos := le_total y 0
  · linarith [phi_le_one y, add_one_le_exp (-(y + d))]
  calc phi y ≤ exp (-y) * (-d + 1) + exp (-y) * d := (min_le_right ..).trans_eq (by ring)
    _ ≤ exp (-y) * exp (-d) + 1 * d := by gcongr; exacts [add_one_le_exp _, by logs]
    _ = exp (-(y + d)) + d := by rw [neg_add, exp_add, one_mul]

/-- «`w/(r - 1) ≤ w ln((r - 1)/(r - 2))`», for `s = r - 1`. -/
theorem one_div_le_log_sub {s : ℝ} (hs : 1 < s) : 1 / s ≤ log s - log (s - 1) := by
  logs [one_sub_inv_le_log_of_pos (show 0 < s / (s - 1) by positivity)]

namespace Run

variable (R : Run)

/-- The number of vectors that are drawn. -/
def steps : ℕ := R.j + R.m + 1

/-- The rank of the block after `i` steps. -/
noncomputable def rank (i : ℕ) : ℝ := R.j + R.m + R.q + 1 - i

/-- The number `ε = w/(r_* - 1)`. -/
noncomputable def eps : ℝ := R.w / R.q

/-- The threshold `U₀ = t₊ - w'`. -/
noncomputable def U₀ : ℝ := R.t - R.w - R.eps

/-- The sum `z` of the entries of step 1. -/
noncomputable def z : ℝ := ∑ l ∈ range R.j, R.p l

/-- The contribution of an entry to `area(t₊ - H)`. -/
noncomputable def part (H : ℝ) (l : ℕ) : ℝ := max (R.p l - (R.t - H)) 0

/-- The step `i` is a primal step. -/
structure Primal (i : ℕ) : Prop where
  high : R.U₀ - R.δ < R.U i
  step : ∃ c ∈ Set.Icc 0 (R.c + R.κ), R.p i = R.U i + R.w - c ∧ R.U (i + 1) = R.U i - (R.w - c) / R.rank (i + 1)

/-- The step `i` is a dual step. -/
structure Dual (i : ℕ) : Prop where
  low : R.U i < R.U₀
  step : ∃ c ∈ Set.Icc 0 (R.c + R.κ), R.p i = R.U i - R.w + c ∧ R.U (i + 1) = R.U i + (R.w - c) / R.rank (i + 1)

/-- What the proof of Lemma 17.10 uses of the run. -/
@[sign] structure Valid : Prop where
  seven_le : 7 ≤ R.w
  w_le : R.w ≤ R.t
  one_le_c : 1 ≤ R.c
  c_le : R.c ≤ 3
  κ_nonneg : 0 ≤ R.κ
  κ_le : R.κ ≤ R.δ
  δ_small : R.rank 0 * R.δ ≤ 1 / 8
  one_le_q : 1 ≤ R.q
  rank_le_sq : R.rank 0 ≤ (R.q + 1) ^ 2
  sum : ∀ i ≤ R.steps, R.rank i * R.U i = -∑ l ∈ range i, R.p l
  first : ∀ i < R.j, R.p i ∈ Set.Icc (R.t - (R.c + R.κ)) R.t
  loop : ∀ i, R.j ≤ i → i < R.steps → R.Primal i ∨ R.Dual i

/-- Before the step `i`, all blocks of step 2 have `U ≤ U₀ - δ`. -/
def Initial (i : ℕ) : Prop := ∀ l, R.j ≤ l → l < i → R.U l ≤ R.U₀ - R.δ

theorem U₀_add : R.U₀ + R.eps + R.w = R.t := by
  rw [U₀]
  ring

theorem j_lt_steps : R.j < R.steps := Nat.lt_succ_of_le (Nat.le_add_right ..)

theorem rank_succ (i : ℕ) : R.rank (i + 1) = R.rank i - 1 := by
  simp only [rank, Nat.cast_succ]
  ring

theorem rank_steps : R.rank R.steps = R.q := by
  simp only [rank, steps, Nat.cast_succ, Nat.cast_add]
  ring

variable {R} {i : ℕ} {H : ℝ}

theorem rank_anti {l : ℕ} (h : l ≤ i) : R.rank i ≤ R.rank l := sub_le_sub_left (Nat.cast_le.2 h) _

theorem q_le_rank (h : i ≤ R.steps) : R.q ≤ R.rank i := R.rank_steps ▸ rank_anti h

theorem Primal.mem (step : R.Primal i) : R.p i ∈ Set.Icc (R.U i + R.w - (R.c + R.κ)) (R.U i + R.w) := by
  obtain ⟨c, ⟨nonneg, le⟩, entry, -⟩ := step.step
  exact ⟨by linarith, by linarith⟩

theorem Dual.mem (step : R.Dual i) : R.p i ∈ Set.Icc (R.U i - R.w) (R.U i - R.w + (R.c + R.κ)) := by
  obtain ⟨c, ⟨nonneg, le⟩, entry, -⟩ := step.step
  exact ⟨by linarith, by linarith⟩

namespace Valid

variable (hR : R.Valid)
include hR

@[sign] theorem one_le_rank (h : i ≤ R.steps) : 1 ≤ R.rank i := (Nat.one_le_cast.2 hR.one_le_q).trans (q_le_rank h)

theorem w_pos : 0 < R.w := by linarith [hR.seven_le]

theorem eps_mul : R.eps * R.q = R.w := div_mul_cancel₀ _ (Nat.cast_pos.2 hR.one_le_q).ne'

theorem δ_nonneg : 0 ≤ R.δ := hR.κ_nonneg.trans hR.κ_le

theorem δ_le : R.δ ≤ 1 / 8 :=
  (le_mul_of_one_le_left hR.δ_nonneg (hR.one_le_rank (Nat.zero_le _))).trans hR.δ_small

theorem δ_le_eps : R.δ ≤ R.eps := by
  logs [eps, hR.δ_small, hR.seven_le, hR.one_le_q, q_le_rank (R := R) (Nat.zero_le _), hR.δ_nonneg]

theorem c_add_le : R.c + R.κ ≤ R.w := by linarith [hR.κ_le, hR.δ_le, hR.c_le, hR.seven_le]

/-- Each iteration of step 2 changes `U` by at most `ε`. -/
theorem change_le (h : i < R.steps) : R.w / R.rank (i + 1) ≤ R.eps :=
  div_le_div_of_nonneg_left hR.w_pos.le (Nat.cast_pos.2 hR.one_le_q) (q_le_rank h)

theorem change_mem (h : i < R.steps) {c : ℝ} (hc : c ∈ Set.Icc 0 (R.c + R.κ)) :
    (R.w - c) / R.rank (i + 1) ∈ Set.Icc 0 (R.w / R.rank (i + 1)) := by
  have pos : 0 < R.rank (i + 1) := one_pos.trans_le (hR.one_le_rank h)
  exact ⟨div_nonneg (sub_nonneg.2 (hc.2.trans hR.c_add_le)) pos.le, by gcongr; exact sub_le_self _ hc.1⟩

theorem primal_step (h : i < R.steps) (step : R.Primal i) :
    R.U (i + 1) ∈ Set.Icc (R.U i - R.w / R.rank (i + 1)) (R.U i) := by
  obtain ⟨c, hc, -, next⟩ := step.step
  obtain ⟨nonneg, le⟩ := hR.change_mem h hc
  exact ⟨by linarith, by linarith⟩

theorem dual_step (h : i < R.steps) (step : R.Dual i) :
    R.U (i + 1) ∈ Set.Icc (R.U i) (R.U i + R.w / R.rank (i + 1)) := by
  obtain ⟨c, hc, -, next⟩ := step.step
  obtain ⟨nonneg, le⟩ := hR.change_mem h hc
  exact ⟨by linarith, by linarith⟩

/-- The first `j₁` entries are at least `t₊ - c₀ ≥ 0`. -/
theorem z_nonneg : 0 ≤ R.z :=
  sum_nonneg fun l hl => (sub_nonneg.2 (hR.c_add_le.trans hR.w_le)).trans (hR.first l (mem_range.1 hl)).1

/-- «`z ≤ j₁ t₊`» -/
theorem z_le : R.z ≤ R.j * R.t :=
  (sum_le_card_nsmul _ _ R.t fun l hl => (hR.first l (mem_range.1 hl)).2).trans_eq (by simp)

/-- Step 2 begins with `U = U₁ = -z/r₁`. -/
theorem U_start : R.U R.j = -R.z / R.rank R.j := by
  rw [eq_div_iff (one_pos.trans_le (hR.one_le_rank R.j_lt_steps.le)).ne', mul_comm, hR.sum _ R.j_lt_steps.le, z]

/-- «`U₁ = -z/r₁ ≤ 0 ≤ U₀ + ε`», and the choice in step 2 keeps `U ≤ U₀ + ε`. -/
theorem U_le (start : R.j ≤ i) (h : i ≤ R.steps) : R.U i ≤ R.U₀ + R.eps := by
  induction i, start using Nat.le_induction with
  | base =>
    calc R.U R.j = -R.z / R.rank R.j := hR.U_start
      _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hR.z_nonneg) (zero_le_one.trans (hR.one_le_rank h))
      _ ≤ R.U₀ + R.eps := by linarith [R.U₀_add, hR.w_le]
  | succ i start ih =>
    obtain primal | dual := hR.loop i start h
    · exact (hR.primal_step h primal).2.trans (ih (Nat.le_of_succ_le h))
    · linarith [(hR.dual_step h dual).2, hR.change_le h, dual.low]

theorem p_le (h : i < R.steps) : R.p i ≤ R.t := by
  obtain first | start := lt_or_ge i R.j
  · exact (hR.first i first).2
  obtain primal | dual := hR.loop i start h
  · linarith [primal.mem.2, hR.U_le start h.le, R.U₀_add]
  · linarith [dual.mem.2, hR.U_le start h.le, R.U₀_add, hR.c_add_le, hR.w_pos]

/-! ### The initial dual steps -/

/-- As long as `U ≤ U₀ - ε'`, the iterations of step 2 are dual steps. -/
theorem dual_of_initial {l : ℕ} (init : R.Initial i) (h : i ≤ R.steps) (start : R.j ≤ l) (lt : l < i) :
    R.Dual l :=
  (hR.loop l start (lt.trans_le h)).resolve_left fun primal => primal.high.not_ge (init l start lt)

/-- Their entries are at most `U₀ - w + c₀ = t₊ - w - w' + c₀ ≤ t`; their contribution is `0`. -/
theorem sum_initial (hH : H ≤ 2 * R.w - R.c) (h : i ≤ R.steps) (init : R.Initial i) :
    ∑ l ∈ Ico R.j i, R.part H l = 0 := by
  refine sum_eq_zero fun l hl => max_eq_right (sub_nonpos.2 ?_)
  obtain ⟨start, lt⟩ := mem_Ico.1 hl
  calc R.p l ≤ R.U l - R.w + (R.c + R.κ) := (hR.dual_of_initial init h start lt).mem.2
    _ ≤ R.U₀ - R.w + R.c := by linarith [init l start lt, hR.κ_le]
    _ = R.t - R.w - (R.w + R.eps) + R.c := by linarith [R.U₀_add]
    _ ≤ R.t - H := by linarith [hR.δ_le_eps, hR.δ_nonneg]

/-- «`U₂ ≤ U₁ + w ln((r₁ - 1)/(r₂ - 1))`» -/
theorem U_le_log (start : R.j ≤ i) (h : i < R.steps) (init : R.Initial i) :
    R.U i ≤ R.U R.j + R.w * (log (R.rank R.j - 1) - log (R.rank i - 1)) := by
  induction i, start using Nat.le_induction with
  | base => simp
  | succ i start ih =>
    have lt : i < R.steps := Nat.lt_of_succ_lt h
    have before := ih lt fun l start lt => init l start (lt.trans i.lt_succ_self)
    have step := (hR.dual_step lt (hR.dual_of_initial init h.le start i.lt_succ_self)).2
    have large : 1 < R.rank (i + 1) := by linarith [hR.one_le_rank (i := i + 2) h, R.rank_succ (i + 1)]
    have change : R.w / R.rank (i + 1) ≤ R.w * (log (R.rank i - 1) - log (R.rank (i + 1) - 1)) := by
      rw [← R.rank_succ, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (one_div_le_log_sub large) hR.w_pos.le
    linarith

/-- «`r₂ - 1 ≤ e^(ε'/w) (r₁ - 1) φ((U₀ - U₁)/w)`» -/
theorem rank_le_phi (start : R.j ≤ i) (h : i < R.steps) (init : R.Initial i) (high : R.U₀ - R.δ < R.U i) :
    R.rank i - 1 ≤ exp (R.δ / R.w) * (R.rank R.j - 1) * phi ((R.U₀ - R.U R.j) / R.w) := by
  have w_pos := hR.w_pos
  have pos : 0 < R.rank i - 1 := by linarith [hR.one_le_rank (i := i + 1) h, R.rank_succ i]
  have anti : R.rank i - 1 ≤ R.rank R.j - 1 := sub_le_sub_right (rank_anti start) 1
  rw [phi, mul_min_of_nonneg _ _ (by num), mul_one]
  refine le_min (by logs [hR.δ_nonneg]) ?_
  have between : R.U₀ - R.δ < R.U R.j + R.w * (log (R.rank R.j - 1) - log (R.rank i - 1)) :=
    high.trans_le (hR.U_le_log start h init)
  have log_le : log (R.rank i - 1) ≤ R.δ / R.w + log (R.rank R.j - 1) + -((R.U₀ - R.U R.j) / R.w) := by
    logs [between.le]
  logs

/-! ### The remaining iterations -/

/-- From the rank `r₂` on, the choice in step 2 keeps `U ≥ U₀ - ε - ε'`. -/
theorem le_U {i₂ : ℕ} (start : R.j ≤ i₂) (high : R.U₀ - R.δ < R.U i₂) (le : i₂ ≤ i) (h : i ≤ R.steps) :
    R.U₀ - R.eps - R.δ ≤ R.U i := by
  induction i, le using Nat.le_induction with
  | base => linarith [hR.δ_le_eps, hR.δ_nonneg]
  | succ i le ih =>
    obtain primal | dual := hR.loop i (start.trans le) h
    · linarith [primal.high, (hR.primal_step h primal).1, hR.change_le h]
    · exact (ih (Nat.le_of_succ_le h)).trans (hR.dual_step h dual).1

/-- The sum `∑ (p - t₋)` over the remaining iterations. -/
theorem sum_sub_eq (h : i ≤ R.steps) (a : ℝ) :
    ∑ l ∈ Ico i R.steps, (R.p l - a) = R.rank i * (R.U i - a) - R.q * (R.U R.steps - a) := by
  have card : ((R.steps - i : ℕ) : ℝ) = R.rank i - R.q := by
    rw [Nat.cast_sub h, ← R.rank_steps, rank, rank]
    ring
  have last := hR.sum _ le_rfl
  rw [R.rank_steps] at last
  rw [sum_sub_distrib, sum_Ico_eq_sub R.p h, sum_const, Nat.card_Ico, nsmul_eq_mul, card]
  linarith [hR.sum i h]

/-- As «`ε/w' = 1/r_*`» and because `r₂ ≤ n ≤ r_*²`. -/
theorem rank_mul_le : R.rank i * (R.w + 2 * R.eps + R.δ) ≤
    (R.rank i / 2 + (R.q + 1) / 2 + R.rank 0 * R.δ) * (2 * (R.w + R.eps)) := by
  have δ_nonneg := hR.δ_nonneg
  have eps_nonneg : 0 ≤ R.eps := δ_nonneg.trans hR.δ_le_eps
  have le : R.rank i ≤ R.rank 0 := rank_anti (Nat.zero_le i)
  have ratio : (R.q + 1) * R.eps = R.w + R.eps := by linarith [hR.eps_mul]
  have eps_part : R.rank i * R.eps ≤ (R.q + 1) * (R.w + R.eps) :=
    calc R.rank i * R.eps ≤ (R.q + 1) ^ 2 * R.eps := by gcongr; exact le.trans hR.rank_le_sq
      _ = _ := by rw [sq, mul_assoc, ratio]
  have δ_part : R.rank i * R.δ ≤ R.rank 0 * R.δ * (2 * (R.w + R.eps)) := by
    logs [R.rank i * R.δ ≤ R.rank 0 * R.δ]
  linarith

/-- The entries lie in `[t₋, t₊]`, `∑ (p - t₋) ≤ r₂ (w' + ε + ε')`, and (17.1) bounds their contribution. -/
theorem sum_remaining (hH : R.c ≤ H ∧ H ≤ 2 * R.w - R.c) (start : R.j ≤ i) (h : i < R.steps)
    (high : R.U₀ - R.δ < R.U i) :
    ∑ l ∈ Ico i R.steps, R.part H l ≤ H * (R.rank i / 2 + (R.q + 1) / 2 + R.rank 0 * R.δ) := by
  have δ_nonneg := hR.δ_nonneg
  have δ_le := hR.δ_le_eps
  have one_le := hR.one_le_c
  have top := R.U₀_add
  have H_nonneg : 0 ≤ H := by linarith [hH.1]
  have rank_nonneg : 0 ≤ R.rank i := zero_le_one.trans (hR.one_le_rank h.le)
  set low := R.U₀ - R.eps - R.δ - R.w with low_eq
  have entries (l : Ico i R.steps) : low ≤ R.p l ∧ R.p l ≤ R.t := by
    obtain ⟨le, lt⟩ := mem_Ico.1 l.2
    refine ⟨?_, hR.p_le lt⟩
    obtain primal | dual := hR.loop l (start.trans le) lt
    · linarith [primal.mem.1, hR.le_U start high le lt.le, hR.c_add_le]
    · linarith [dual.mem.1, hR.le_U start high le lt.le]
  have sum_le : ∑ l ∈ Ico i R.steps, (R.p l - low) ≤ R.rank i * (R.w + 2 * R.eps + R.δ) :=
    calc _ = R.rank i * (R.U i - low) - R.q * (R.U R.steps - low) := hR.sum_sub_eq h.le low
      _ ≤ R.rank i * (R.U i - low) :=
        sub_le_self _ (mul_nonneg R.q.cast_nonneg (by linarith [hR.le_U start high h.le le_rfl]))
      _ ≤ _ := by gcongr; linarith [hR.U_le start h.le]
  have chord := areaBar_le entries (t := R.t - H) (by linarith) ⟨by linarith [hH.2], by linarith⟩
  rw [areaBar, sum_coe_sort _ fun l => max (R.p l - (R.t - H)) 0, sum_coe_sort _ fun l => R.p l - low,
    sub_sub_cancel] at chord
  calc _ ≤ H / (R.t - low) * ∑ l ∈ Ico i R.steps, (R.p l - low) := chord
    _ ≤ H / (R.t - low) * (R.rank i * (R.w + 2 * R.eps + R.δ)) := by gcongr; exact div_nonneg H_nonneg (by linarith)
    _ ≤ H / (2 * (R.w + R.eps)) * (R.rank i * (R.w + 2 * R.eps + R.δ)) := by
        logs [2 * (R.w + R.eps) ≤ R.t - low, 0 ≤ R.eps]
    _ ≤ _ := by logs [hR.rank_mul_le (i := i), 0 ≤ R.eps]

/-! ### The sum of the contributions -/

/-- The first `j₁` entries are at least `t₊ - c₀ ≥ t`; they contribute `z - j₁ t`. -/
theorem sum_first (hH : R.c ≤ H) : ∑ l ∈ range R.j, R.part H l ≤ R.z - R.j * (R.t - H) + R.j * R.κ :=
  calc _ ≤ ∑ l ∈ range R.j, (R.p l - (R.t - H) + R.κ) := sum_le_sum fun l hl =>
        max_le (by linarith [hR.κ_nonneg]) (by linarith [(hR.first l (mem_range.1 hl)).1])
    _ = _ := by simp [z, sum_add_distrib, mul_sub]

theorem exp_le : exp (R.δ / R.w) ≤ 1 + R.δ := by
  have small : R.δ / R.w ≤ R.δ / 2 := by logs [hR.δ_nonneg]
  linarith [exp_le_one_add_two_mul (div_nonneg hR.δ_nonneg hR.w_pos.le) (by linarith [hR.δ_le])]

/-- The contribution of step 2. -/
theorem sum_loop (hH : R.c ≤ H ∧ H ≤ 2 * R.w - R.c) : ∑ l ∈ Ico R.j R.steps, R.part H l ≤
    H * (R.rank R.j / 2 * phi ((R.U₀ - R.U R.j) / R.w) + 1 / 2 + (R.q + 1) / 2 + 2 * (R.rank 0 * R.δ)) := by
  have δ_nonneg := hR.δ_nonneg
  have H_nonneg : 0 ≤ H := by linarith [hH.1, hR.one_le_c]
  have one_le : 1 ≤ R.rank R.j := hR.one_le_rank R.j_lt_steps.le
  have le : R.rank R.j ≤ R.rank 0 := rank_anti (Nat.zero_le _)
  have φ_nonneg := phi_nonneg ((R.U₀ - R.U R.j) / R.w)
  have φ_le := phi_le_one ((R.U₀ - R.U R.j) / R.w)
  by_cases some : ∃ i, R.j ≤ i ∧ i < R.steps ∧ R.U₀ - R.δ < R.U i
  · obtain ⟨start, lt, high⟩ := Nat.find_spec some
    have init : R.Initial (Nat.find some) := fun l start' lt' =>
      not_lt.1 fun high' => Nat.find_min some lt' ⟨start', lt'.trans lt, high'⟩
    rw [← sum_Ico_consecutive _ start lt.le, hR.sum_initial hH.2 lt.le init, zero_add]
    refine (hR.sum_remaining hH start lt high).trans (mul_le_mul_of_nonneg_left ?_ H_nonneg)
    have rank_le := hR.rank_le_phi start lt init high
    generalize phi _ = φ at φ_nonneg φ_le rank_le ⊢
    have rank_sub_le : R.rank (Nat.find some) - 1 ≤ R.rank R.j * φ + R.rank 0 * R.δ :=
      calc _ ≤ exp (R.δ / R.w) * (R.rank R.j - 1) * φ := rank_le
        _ ≤ (1 + R.δ) * R.rank R.j * φ := by gcongr; exacts [hR.exp_le, by linarith]
        _ ≤ _ := by logs [R.rank R.j * R.δ * φ ≤ R.rank 0 * R.δ]
    have half : R.rank (Nat.find some) / 2 + R.rank 0 * R.δ ≤ R.rank R.j / 2 * φ + 1 / 2 + 2 * (R.rank 0 * R.δ) := by
      linarith [mul_nonneg (show 0 ≤ R.rank 0 by linarith) δ_nonneg]
    linarith
  · rw [hR.sum_initial hH.2 le_rfl fun l start lt => not_lt.1 fun high => some ⟨l, start, lt, high⟩]
    positivity

/-- This bound is nondecreasing in `z`, because `φ' ≥ -1` and `H₁ ≤ 2 w`. -/
theorem phi_le (hH : 0 ≤ H ∧ H ≤ 2 * R.w) : H * (R.rank R.j / 2 * phi ((R.U₀ - R.U R.j) / R.w)) ≤
    H * (R.rank R.j / 2 * exp (-((R.rank 0 / R.rank R.j * R.t - (R.w + R.eps)) / R.w))) + (R.j * R.t - R.z) := by
  have H_nonneg := hH.1
  have rank_pos : 0 < R.rank R.j := one_pos.trans_le (hR.one_le_rank R.j_lt_steps.le)
  have gap_nonneg : 0 ≤ R.j * R.t - R.z := sub_nonneg.2 hR.z_le
  have argument : (R.U₀ - R.U R.j) / R.w + (R.j * R.t - R.z) / (R.rank R.j * R.w) =
      (R.rank 0 / R.rank R.j * R.t - (R.w + R.eps)) / R.w := by
    rw [hR.U_start, U₀, show R.rank 0 = R.rank R.j + R.j by simp [rank]]
    field
  have error : H * (R.rank R.j / 2 * ((R.j * R.t - R.z) / (R.rank R.j * R.w))) ≤ R.j * R.t - R.z :=
    calc _ = H / (2 * R.w) * (R.j * R.t - R.z) := by field_simp
      _ ≤ _ := mul_le_of_le_one_left gap_nonneg ((div_le_one (by positivity)).2 hH.2)
  grw [phi_le_add (d := (R.j * R.t - R.z) / (R.rank R.j * R.w)) (by positivity), argument, mul_add, mul_add, error]

/-- The sum of the contributions of steps 1 and 2 and of the last block, with the slack of Appendix B.3. -/
theorem total (hH : R.c ≤ H ∧ H ≤ 2 * R.w - R.c) : ∑ l ∈ range R.steps, R.part H l + R.q * H ≤ H *
    (R.j + R.rank R.j / 2 * exp (-((R.rank 0 / R.rank R.j * R.t - (R.w + R.eps)) / R.w)) + 3 / 2 * (R.q + 1)) -
      (1 / 2 - 2 * R.rank 0 * R.δ) * H + R.j * R.κ := by
  have nonneg : 0 ≤ H := zero_le_one.trans (hR.one_le_c.trans hH.1)
  have at_z : ∑ l ∈ range R.steps, R.part H l + R.q * H ≤ R.z - R.j * (R.t - H) +
      H * (R.rank R.j / 2 * phi ((R.U₀ - R.U R.j) / R.w) + 3 / 2 * (R.q + 1)) -
        (1 / 2 - 2 * R.rank 0 * R.δ) * H + R.j * R.κ := by
    rw [← sum_range_add_sum_Ico _ R.j_lt_steps.le]
    linarith [hR.sum_first hH.1, hR.sum_loop hH]
  linarith [hR.phi_le ⟨nonneg, by linarith [hH.2, hR.one_le_c]⟩]

end Valid

end Run

/-! ## The run of Peel -/

variable {F V K : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n k : ℕ} {S : Interface}
  {P : PeelPar n} {X : Submodule ℤ F} {h : Hist F} {t ε η γ H₁ : ℝ} {ς : Bool} {x : F}

theorem mul_half_pow_le (hn : 7 ≤ n) : n * (2⁻¹ : ℝ) ^ n ≤ 1 / 10 := by logs

/-- P03 Appendix B.3: under the rules, a primal step is performed only if `U > U₀ - 1.01 · 2^(-n)` (see
`Possible.threshold`). -/
public theorem Tol.threshold_le (tol : Tol P ε η γ) (hP : P.Valid) : η + 2⁻¹ ^ n ≤ 1.01 * 2⁻¹ ^ n := by
  have ranks := hP.ranks
  have small : η ≤ 1 / 100 * 2⁻¹ ^ n := by logs [tol.eta.2]
  linarith

theorem drop_eq_cons {α : Type} {l : List α} {a : α} {i N : ℕ} (len : l.length = N + 1) (hi : i < N + 1) :
    l.drop (N + 1 - (i + 1)) = l.getD (N - i) a :: l.drop (N + 1 - i) := by
  rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem _ _ (by omega)]
  congr 2 <;> omega

/-- The sum over the last `i` entries of a list. -/
theorem sum_getD {α : Type} {l : List α} {a : α} {i N : ℕ} (len : l.length = N + 1) (G : α → ℝ) (hi : i ≤ N + 1) :
    ∑ k ∈ Finset.range i, G (l.getD (N - k) a) = ((l.drop (N + 1 - i)).map G).sum := by
  induction i with
  | zero => simp [List.drop_eq_nil_of_le len.le]
  | succ i ih => rw [Finset.sum_range_succ, drop_eq_cons len hi, ih (by omega), List.map_cons, List.sum_cons, add_comm]

omit [FiniteDimensional ℝ F] in
theorem sum_outNorms (G : ℝ → ℝ) (g : List ℝ) : ∀ h : Hist F,
    ((outNorms h g).map fun a => G (logb 2 (a / normalizedDet X))).sum =
      (h.map fun p => G (drawnEntry X p)).sum + (g.map fun a => G (logb 2 (a / normalizedDet X))).sum
  | [] => by simp [outNorms]
  | (ς, x) :: h => by
    rw [List.map_cons, List.sum_cons, add_assoc, ← sum_outNorms G g h]
    cases ς <;> simp [outNorms, drawnEntry] <;> ring

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
/-- (Norm concentration) at a width `a/√r` that is rounded down. -/
theorem logb_norm_mem {a s : ℝ} {r : ℕ} (ha : 0 < a) (hr : 1 ≤ r) (hε : 0 ≤ ε)
    (hs : s ∈ Set.Icc ((exp (-ε) * (a / √r)) ^ 2) ((a / √r) ^ 2)) (hc : Conc s r x) :
    ∃ c ∈ Set.Icc 0 (cZero + 2 * ε), logb 2 ‖x‖ = logb 2 a - c := by
  obtain ⟨lower, upper⟩ := hs
  have s_pos : 0 < s := lt_of_lt_of_le (by positivity) lower
  have long : exp (-ε) * a / √(8 * π) ≤ ‖x‖ := le_of_sq_le_sq (le_trans (by logs) hc.1) (norm_nonneg x)
  have short : ‖x‖ ≤ a := le_of_sq_le_sq (hc.2.trans (by logs)) ha.le
  have norm_pos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) long
  refine ⟨_, ⟨sub_nonneg.2 (logb_le_logb_of_le one_lt_two norm_pos short), ?_⟩, (sub_sub_cancel ..).symm⟩
  logs [cZero, long]

theorem PeelPar.w'_eq {q : ℕ} (hq : rstar P.nb = q + 1) : P.w' = P.w + P.w / q := by
  rw [PeelPar.w', hq]
  push_cast
  ring

section
variable (hX : IsDiscreteLattice X) (hn : latticeRank X = n)
include hX hn

theorem rank_mul_relU (hh : Defined X h) :
    (n - h.length) * relU X (block X h) = logb 2 (vol (covolume X) h) - (n - h.length) * logb 2 (normalizedDet X) := by
  obtain ⟨isLat, rank, -, det⟩ := hh.block_spec hX
  have rank_eq : (latticeRank (block X h) : ℝ) = n - h.length :=
    eq_sub_of_add_eq (by exact_mod_cast rank.trans hn)
  rw [relU, logb_div isLat.nd_pos.ne' hX.nd_pos.ne', ← det, ← isLat.nd_pow, logb_pow, mul_sub, rank_eq]

omit hX hn in
/-- PAPER. P03 Section 17.2: a step changes `(r, r U)` to `(r - 1, r U - p)`. -/
public theorem relU_step {p} (hX : IsDiscreteLattice X) (hn : latticeRank X = n) (hh : Defined X (p :: h)) :
    latticeRank (block X (p :: h)) + 1 = latticeRank (block X h) ∧
      (n - h.length - 1) * relU X (block X (p :: h)) = (n - h.length) * relU X (block X h) - drawnEntry X p := by
  have norm_pos : 0 < ‖p.2‖ := norm_pos_iff.2 hh.2.1
  obtain ⟨isLat, rank, -, det⟩ := Defined.block_spec hX hh.1
  have rank' : _ + (h.length + 1) = _ := (hh.block_spec hX).2.1
  have vol_pos : 0 < vol (covolume X) h := isLat.covol_pos.trans_eq det
  have after := rank_mul_relU hX hn hh
  rw [List.length_cons, Nat.cast_succ, ← sub_sub] at after
  refine ⟨by omega, ?_⟩
  rw [after, rank_mul_relU hX hn hh.1, drawnEntry, vol]
  cases p.1 <;> simp only [Bool.cond_false, Bool.cond_true] <;> logs [hX.nd_pos]

/-- The sum over the steps; `U(X) = 0`. -/
theorem relU_eq (hh : Defined X h) : (n - h.length) * relU X (block X h) = -(h.map (drawnEntry X)).sum := by
  induction h with
  | nil => simp [relU, block, hX.nd_pos.ne']
  | cons p h ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, ← sub_sub, (relU_step hX hn hh).2, ih hh.1]
    ring

theorem relU_cons {p} (hh : Defined X (p :: h)) (lt : h.length + 1 < n) : relU X (block X (p :: h)) =
    relU X (block X h) + (relU X (block X h) - drawnEntry X p) / (n - h.length - 1) := by
  have pos : (0 : ℝ) < n - h.length - 1 := by num
  rw [add_div' _ _ _ pos.ne', eq_div_iff pos.ne', mul_comm, (relU_step hX hn hh).2]
  ring

section
omit hX hn

/-- PAPER. P03 Section 17.2: a vector drawn in step 1 yields the entry `t₊ - c`. Here and in the next two statements
`ε = 0` is Algorithm 17.9, with `c ∈ [0, c₀]`, and `2 ε = 6 · 2^(-5n)` under the rules of Appendix B.3. -/
public theorem entry_first (hX : IsDiscreteLattice X) (hn : latticeRank X = n) (hε : 0 ≤ ε)
    (hh : Defined X ((ς, x) :: h)) (conc : ConcAt P t ε X h ς x) (plus : ς = true) (first : P.r₁ < n - h.length) :
    ∃ c ∈ Set.Icc 0 (cZero + 2 * ε), drawnEntry X (ς, x) = t - c := by
  subst plus
  obtain ⟨s, hs, conc⟩ := conc
  rw [strategy_s hX hn hh.1, ite_eq_left first] at hs
  obtain ⟨c, hc, norm_eq⟩ := logb_norm_mem (by positivity) (by omega) hε hs conc
  rw [drawnEntry, Bool.cond_true]
  exact ⟨c, hc, by logs [norm_pos_iff.2 hh.2.1]⟩

private theorem logb_norm_loop (hX : IsDiscreteLattice X) (hn : latticeRank X = n) (hε : 0 ≤ ε)
    (hh : Defined X ((ς, x) :: h)) (conc : ConcAt P t ε X h ς x) (loop : ¬P.r₁ < n - h.length) (lt : h.length + 1 < n) :
    ∃ c ∈ Set.Icc 0 (cZero + 2 * ε),
      logb 2 ‖x‖ = P.w + logb 2 (bif ς then normalizedDet (block X h) else (normalizedDet (block X h))⁻¹) - c := by
  obtain ⟨s, hs, conc⟩ := conc
  have hM : IsDiscreteLattice (block X h) := (Defined.block_spec hX hh.1).1
  have side_pos := (isLat_side hM ς).nd_pos
  rw [strategy_s hX hn hh.1, ite_eq_right loop] at hs
  have norm_eq := logb_norm_mem (by positivity) (by omega) hε hs conc
  rwa [logb_mul (by positivity) side_pos.ne', logb_rpow two_pos (by norm_num), nd_side hM] at norm_eq

/-- PAPER. P03 Section 17.2: a primal step yields the entry `U + w - c` and decreases `U` by `(w - c)/(r - 1)`. -/
public theorem entry_primal (hX : IsDiscreteLattice X) (hn : latticeRank X = n) (hε : 0 ≤ ε)
    (hh : Defined X ((ς, x) :: h)) (conc : ConcAt P t ε X h ς x) (loop : ¬P.r₁ < n - h.length) (lt : h.length + 1 < n)
    (plus : ς = true) :
    ∃ c ∈ Set.Icc 0 (cZero + 2 * ε), drawnEntry X (ς, x) = relU X (block X h) + P.w - c ∧
      relU X (block X ((ς, x) :: h)) = relU X (block X h) - (P.w - c) / (n - h.length - 1) := by
  obtain ⟨c, hc, norm_eq⟩ := logb_norm_loop hX hn hε hh conc loop lt
  subst plus
  have entry : drawnEntry X (true, x) = relU X (block X h) + P.w - c := by
    simp only [drawnEntry, relU, Bool.cond_true] at norm_eq ⊢
    logs [(Defined.block_spec hX hh.1).1.nd_pos, hX.nd_pos, norm_pos_iff.2 hh.2.1]
  exact ⟨c, hc, entry, by rw [relU_cons hX hn hh lt, entry]; ring⟩

/-- PAPER. P03 Section 17.2: a dual step yields the entry `U - w + c` and increases `U` by `(w - c)/(r - 1)`. -/
public theorem entry_dual (hX : IsDiscreteLattice X) (hn : latticeRank X = n) (hε : 0 ≤ ε)
    (hh : Defined X ((ς, x) :: h)) (conc : ConcAt P t ε X h ς x) (loop : ¬P.r₁ < n - h.length) (lt : h.length + 1 < n)
    (minus : ς = false) :
    ∃ c ∈ Set.Icc 0 (cZero + 2 * ε), drawnEntry X (ς, x) = relU X (block X h) - P.w + c ∧
      relU X (block X ((ς, x) :: h)) = relU X (block X h) + (P.w - c) / (n - h.length - 1) := by
  obtain ⟨c, hc, norm_eq⟩ := logb_norm_loop hX hn hε hh conc loop lt
  subst minus
  have entry : drawnEntry X (false, x) = relU X (block X h) - P.w + c := by
    simp only [drawnEntry, relU, Bool.cond_false] at norm_eq ⊢
    logs [(Defined.block_spec hX hh.1).1.nd_pos, hX.nd_pos, norm_pos_iff.2 hh.2.1]
  exact ⟨c, hc, entry, by rw [relU_cons hX hn hh lt, entry]; ring⟩

end

theorem Possible.plus (hh : Defined X h) (possible : Possible P t η X h ς) (first : P.r₁ < n - h.length) :
    ς = true := by
  obtain ⟨a, ha, possible⟩ := possible
  simp only [strategy_p hX hn hh, ite_eq_left first] at ha
  cases ς
  · simp [ha.2.antisymm ha.1, sign] at possible
  · rfl

omit hX hn in
/-- PAPER. P03 Section 17.2: a dual step is performed only if `U < U₀`, and a primal step only if `U > U₀ - 2^(-n)`
(`η = 0`). -/
public theorem Possible.threshold (hX : IsDiscreteLattice X) (hn : latticeRank X = n) (hh : Defined X h)
    (possible : Possible P t η X h ς) (loop : ¬P.r₁ < n - h.length) :
    bif ς then t - P.w' - (η + 2⁻¹ ^ n) < relU X (block X h) else relU X (block X h) < t - P.w' := by
  obtain ⟨a, ha, possible⟩ := possible
  simp only [strategy_p hX hn hh, ite_eq_right loop] at ha
  cases ς
  · have prob_pos : 0 < a := by simpa [sign] using possible
    simpa using (mul_pos_iff_of_pos_left (by positivity)).1 (prob_pos.trans_le (ha.2.trans (min_le_right ..)))
  · have prob_lt : a < 1 := by simpa [sign, tsub_eq_zero_iff_le] using possible
    have gap_lt := (min_lt_iff.1 (ha.1.trans_lt prob_lt)).resolve_left (lt_irrefl _)
    rw [← lt_div_iff₀' (by positivity), one_div, ← inv_pow] at gap_lt
    rw [Bool.cond_true]
    linarith [(le_max_left ..).trans_lt gap_lt]

/-- The numbers `U` and the entries of a history, in the order of the steps. -/
noncomputable def runOf (P : PeelPar n) (t ε η : ℝ) (X : Submodule ℤ F) (h : Hist F) (j m q : ℕ) : Run where
  j := j
  m := m
  q := q
  w := P.w
  t := t
  c := cZero
  δ := η + 2⁻¹ ^ n
  κ := 2 * ε
  U i := relU X (block X (h.drop (j + m + 1 - i)))
  p i := drawnEntry X (h.getD (j + m - i) (true, 0))

variable {j m q : ℕ} (hP : P.Valid) (tol : Tol P ε η γ) (ht : P.w ≤ t) (hh : Defined X h)
  (conc : h.All (ConcAt P t ε X)) (possible : h.All fun h ς _ => Possible P t η X h ς)
include hP tol ht hh conc possible

theorem valid_runOf (hq : rstar P.nb = q + 1) (hm : P.r₁ = m + q + 1) (hj : n = j + m + q + 1)
    (len : h.length = j + m + 1) : (runOf P t ε η X h j m q).Valid := by
  have ranks := hP.ranks
  have rank (i : ℕ) : (runOf P t ε η X h j m q).rank i = n - i := by simp [Run.rank, runOf, hj]
  have length (i) (hi : i ≤ j + m + 1) : (h.drop (j + m + 1 - i)).length = i := by rw [List.length_drop]; omega
  have suffix (i) (hi : i < j + m + 1) : h.getD (j + m - i) (true, 0) :: h.drop (j + m + 1 - i) <:+ h :=
    drop_eq_cons len hi ▸ List.drop_suffix ..
  refine ⟨hP.seven, ht, one_le_cZero, cZero_lt.le.trans (by norm_num), mul_nonneg two_pos.le tol.eps.1, ?κ_le, ?δ_small,
    show 1 ≤ q by omega, ?rank_le_sq, fun i hi => ?sum, fun i (hi : i < j) => ?first,
    fun i (start : j ≤ i) (lt : i < j + m + 1) => ?loop⟩
  case κ_le =>
    dsimp only [runOf]
    logs [tol.eps.2, tol.eta.1, epsB, 40 ≤ n]
  case δ_small =>
    rw [rank, Nat.cast_zero, sub_zero]
    calc n * (η + 2⁻¹ ^ n) ≤ n * (1.01 * 2⁻¹ ^ n) := by gcongr; exact tol.threshold_le hP
      _ ≤ 1 / 8 := by linarith [mul_half_pow_le (n := n) (by omega)]
  case rank_le_sq =>
    rw [rank, Nat.cast_zero, sub_zero]
    exact_mod_cast show n ≤ (q + 1) ^ 2 from hq ▸ hP.le.trans (le_rstar_sq _)
  case sum =>
    have sum := relU_eq hX hn (hh.suffix (List.drop_suffix (j + m + 1 - i) h))
    rwa [length i hi, ← sum_getD len (drawnEntry X) hi, ← rank] at sum
  case first =>
    have step := suffix i (by omega)
    have first : P.r₁ < n - (h.drop (j + m + 1 - i)).length := by rw [length i (by omega)]; omega
    obtain ⟨c, ⟨nonneg, le⟩, entry⟩ := entry_first hX hn tol.eps.1 (hh.suffix step) (conc.suffix step).2
      (Possible.plus hX hn (hh.suffix step).1 (possible.suffix step).2 first) first
    exact ⟨(sub_le_sub_left le t).trans entry.ge, entry.le.trans (sub_le_self t nonneg)⟩
  case loop =>
    obtain ⟨⟨ς, x⟩, drawn⟩ : ∃ p, h.getD (j + m - i) (true, 0) = p := ⟨_, rfl⟩
    have step := drawn ▸ suffix i lt
    have next : h.drop (j + m + 1 - (i + 1)) = (ς, x) :: h.drop (j + m + 1 - i) := drawn ▸ drop_eq_cons len lt
    have loop : ¬P.r₁ < n - (h.drop (j + m + 1 - i)).length := by rw [length i lt.le]; omega
    have short : (h.drop (j + m + 1 - i)).length + 1 < n := by rw [length i lt.le]; omega
    have threshold := Possible.threshold hX hn (hh.suffix step).1 (possible.suffix step).2 loop
    have primal := entry_primal hX hn tol.eps.1 (hh.suffix step) (conc.suffix step).2 loop short
    have dual := entry_dual hX hn tol.eps.1 (hh.suffix step) (conc.suffix step).2 loop short
    rw [← next, ← drawn, length i lt.le, sub_sub, ← Nat.cast_succ, ← rank] at primal dual
    rw [PeelPar.w'_eq hq, ← sub_sub t P.w] at threshold
    cases ς
    exacts [.inr ⟨threshold, dual rfl⟩, .inl ⟨threshold, primal rfl⟩]

/-- Lemma 17.10 with its slack, for a history, the basis `C` of the last block and the output `A`. -/
theorem profile_of_conc {q' : ℕ} {C : Fin q' → F} {A : Fin k → F}
    (hH : cZero ≤ H₁ ∧ H₁ ≤ 2 * P.w - cZero) (len : h.length + rstar P.nb = n + 1) (hC : IsBasis C (block X h))
    (last : maxGramSchmidtNorm C ≤ 2 ^ P.w * normalizedDet (block X h)) (hA : IsBasis A X)
    (gsA : List.ofFn (fun i => ‖gramSchmidt ℝ A i‖) = outNorms h (List.ofFn fun i => ‖gramSchmidt ℝ C i‖)) :
    (∀ i, normProfile A i ≤ t) ∧ areaBar (normProfile A) (t - H₁) ≤
      H₁ * P.bound t - (1 / 2 - 2 * n * 2⁻¹ ^ n) * H₁ + (2 * n * η * H₁ + P.j₁ * (2 * ε)) := by
  have ranks := hP.ranks
  obtain ⟨q, hq⟩ : ∃ q, rstar P.nb = q + 1 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  obtain ⟨m, hm⟩ : ∃ m, P.r₁ = m + q + 1 := ⟨P.r₁ - (q + 1), by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, n = j + m + q + 1 := ⟨n - P.r₁, by omega⟩
  have steps : h.length = j + m + 1 := by omega
  have hR := valid_runOf hX hn hP tol ht hh conc possible hq hm hj steps
  set R := runOf P t ε η X h j m q
  have area (t') : areaBar (normProfile A) t' =
      ∑ l ∈ range R.steps, max (R.p l - t') 0 + ∑ i,
        max (logb 2 (‖gramSchmidt ℝ C i‖ / normalizedDet X) - t') 0 := by
    have split := sum_outNorms (X := X) (fun x => max (x - t') 0) (List.ofFn fun i => ‖gramSchmidt ℝ C i‖) h
    have drawn : ∑ l ∈ range R.steps, max (R.p l - t') 0 = (h.map fun p => max (drawnEntry X p - t') 0).sum :=
      (sum_getD steps (fun p => max (drawnEntry X p - t') 0) le_rfl).trans (by rw [Nat.sub_self, List.drop_zero])
    rw [← gsA, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn] at split
    simpa only [areaBar, normProfile, hA.spannedLattice_eq, Function.comp, ← drawn] using split
  have rank_last : q' = q := by
    have rank : latticeRank (block X h) = n - h.length := hh.rk_side hX hn true
    rw [hC.latticeRank_eq] at rank
    omega
  have last_le (i) : logb 2 (‖gramSchmidt ℝ C i‖ / normalizedDet X) ≤ t := by
    have U_le : relU X (block X (h.drop (j + m + 1 - (j + m + 1)))) ≤ R.U₀ + R.eps := hR.U_le R.j_lt_steps.le le_rfl
    have top : R.U₀ + R.eps + P.w = t := R.U₀_add
    have block_pos := (hh.block_spec hX).1.nd_pos
    have gs_pos : 0 < ‖gramSchmidt ℝ C i‖ := norm_pos_iff.2 (InnerProductSpace.gramSchmidt_ne_zero i hC.indep)
    rw [Nat.sub_self, List.drop_zero] at U_le
    calc _ ≤ relU X (block X h) + P.w := by logs [relU, (norm_gramSchmidtVector_le_maxGramSchmidtNorm _ i).trans last]
      _ ≤ t := by linarith
  refine ⟨fun i => ?_, ?_⟩
  · have drawn_le (l) (hl : l ∈ range R.steps) : R.p l ≤ t := hR.p_le (mem_range.1 hl)
    have zero : areaBar (normProfile A) t = 0 := by
      rw [area, sum_eq_zero fun l hl => max_eq_right (sub_nonpos.2 (drawn_le l hl)),
        sum_eq_zero fun i _ => max_eq_right (sub_nonpos.2 (last_le i)), add_zero]
    have term_zero := (sum_eq_zero_iff_of_nonneg fun _ _ => le_max_right ..).1 zero i (mem_univ i)
    exact sub_nonpos.1 ((le_max_left ..).trans_eq term_zero)
  · have last_part : ∑ i, max (logb 2 (‖gramSchmidt ℝ C i‖ / normalizedDet X) - (t - H₁)) 0 ≤ q * H₁ := by
      refine (sum_le_card_nsmul univ _ H₁ fun i _ => ?_).trans_eq (by simp [rank_last])
      exact max_le (by linarith [last_le i]) (by linarith [hH.1, one_le_cZero])
    have first : P.j₁ = j := by rw [PeelPar.j₁]; omega
    have full : R.rank 0 = n := by simp [R, Run.rank, runOf, hj]
    have bound : P.bound t = R.j + R.rank R.j / 2 *
        exp (-((R.rank 0 / R.rank R.j * R.t - (R.w + R.eps)) / R.w)) + 3 / 2 * (R.q + 1) := by
      have start : R.rank R.j = P.r₁ := by simp [R, Run.rank, runOf, hm, add_assoc]
      rw [PeelPar.bound, first, start, full, PeelPar.w'_eq hq, hq, Nat.cast_succ, one_div_mul_eq_div]
      rfl
    rw [area]
    refine ((add_le_add_right last_part _).trans (hR.total hH)).trans_eq ?_
    rw [← bound, full, first]
    dsimp only [R, runOf]
    ring

end

variable {d : Desk F V K} {u : Subs S V K} {g : ℝ} {ans : AllowedAnswers S}

public theorem Desk.Near.concAt (hρ : d.Near P t ε η X) : ∀ {h : Hist V}, Held d.φ X h → h.length ≤ n →
    d.Flat P h → (d.hist h).All (ConcAt P t ε X)
  | [], _, _, _ => trivial
  | _ :: h, hh, le, flat => ⟨hρ.concAt hh.1 (Nat.le_of_succ_le le) flat.1,
      _, hρ.width h _ hh.1 le, (Hist.length_vectors d.φ h).symm ▸ flat.2⟩

theorem Desk.Near.possible (hρ : d.Near P t ε η X) : ∀ {h : Hist V}, Held d.φ X h → h.length ≤ n →
    (h.All fun h ς _ => P03.sign (d.p P h) ς ≠ 0) → (d.hist h).All fun h ς _ => Possible P t η X h ς
  | [], _, _, _ => trivial
  | _ :: h, hh, le, signs => ⟨hρ.possible hh.1 (Nat.le_of_succ_le le) signs.1, _, hρ.prob h hh.1 le, signs.2⟩

/-- P03 Appendix B.3: the bound of Lemma 17.10 exceeds the sum of the contributions by at least `(1/2 - 2n 2^(-n)) H₁`
(`ε = η = 0`); the last summand is the increase that the rules of Appendix B.3 cause. -/
public theorem Desk.Sound.profile_slack [Enc V] [Enc K] (hd : d.Sound n X g) (hP : P.Valid) (hρ : d.Near P t ε η X)
    (tol : Tol P ε η γ) (ht : P.w ≤ t) (hH : cZero ≤ H₁ ∧ H₁ ≤ 2 * P.w - cZero)
    (hf : ∀ h, (u.flip (d.probAt h)).Sure ans (P03.sign (d.val (d.probAt h)) · ≠ 0)) :
    (d.runFrom u P []).Sure ans fun o => ∀ p ∈ o, d.Flat P p.1 → (∀ i, normProfile (d.fam (d.lifts p.1 p.2)) i ≤ t) ∧
      areaBar (normProfile (d.fam (d.lifts p.1 p.2))) (t - H₁) ≤
        H₁ * P.bound t - (1 / 2 - 2 * n * 2⁻¹ ^ n) * H₁ + (2 * n * η * H₁ + P.j₁ * (2 * ε)) := by
  have possible (h ς C x) (_ : d.Inv P X h) (o : d.Draws u P ans h ς C x) : P03.sign (d.p P h) ς ≠ 0 := by
    have out := o.sign
    unfold Desk.sign at out
    unfold Desk.p
    split_ifs at out ⊢
    · cases out
      simp [P03.sign]
    · exact hf h ς out
  refine (hd.run_sure (R := fun h ς _ => P03.sign (d.p P h) ς ≠ 0) hP possible).mono ?_
  rintro o ho ⟨h, C⟩ mem flat
  obtain ⟨⟨⟨hh, -⟩, -, len, basis, last⟩, signs⟩ := ho _ mem
  dsimp only at hh len basis last
  have ranks := hP.ranks
  obtain ⟨hA, gsA⟩ := hd.lifts hh basis
  have last_le : maxGramSchmidtNorm (d.fam C) ≤ 2 ^ P.w * normalizedDet (block X (d.hist h)) :=
    le_of_sq_le_sq (last.trans (hρ.last h hh (by omega)).2) (by positivity)
  exact profile_of_conc hd.isLat hd.rk hP tol ht hh.defined (hρ.concAt hh (by omega) flat)
    (hρ.possible hh (by omega) signs) hH (by simpa) basis last_le hA gsA

/-- P03 Appendix B.3: the slack exceeds the increase. -/
public theorem Tol.increase_lt (tol : Tol P ε η γ) (hP : P.Valid) (hH : cZero ≤ H₁) :
    2 * n * η * H₁ + P.j₁ * (2 * ε) < (1 / 2 - 2 * n * 2⁻¹ ^ n) * H₁ := by
  have ranks := hP.ranks
  have one_le : 1 ≤ H₁ := one_le_cZero.trans hH
  have small := mul_half_pow_le (n := n) (by omega)
  have threshold : n * η ≤ 1 / 1000 := by logs [tol.eta.2]
  have numbers : P.j₁ * ε ≤ 3 / 1000 := by logs [tol.eps.2, epsB, show P.j₁ ≤ n from Nat.sub_le ..]
  calc _ ≤ (2 * n * η + 6 / 1000) * H₁ := by linarith
    _ < _ := by gcongr; linarith

/-- P03 Lemma 17.10, also under the rules of Appendix B.3 («Validity of the lemmas»). -/
public theorem Desk.Sound.profile [Enc V] [Enc K] (hd : d.Sound n X g) (hP : P.Valid) (hρ : d.Near P t ε η X)
    (tol : Tol P ε η γ) (ht : P.w ≤ t) (hH : cZero ≤ H₁ ∧ H₁ ≤ 2 * P.w - cZero)
    (hf : ∀ h, (u.flip (d.probAt h)).Sure ans (P03.sign (d.val (d.probAt h)) · ≠ 0)) :
    (d.runFrom u P []).Sure ans fun o => ∀ p ∈ o, d.Flat P p.1 → (∀ i, normProfile (d.fam (d.lifts p.1 p.2)) i ≤ t) ∧
      areaBar (normProfile (d.fam (d.lifts p.1 p.2))) (t - H₁) ≤ H₁ * P.bound t :=
  (hd.profile_slack hP hρ tol ht hH hf).mono fun _ ho p mem flat =>
    (ho p mem flat).imp_right fun le => by linarith [tol.increase_lt hP hH.1]

/-! ## Step 1 -/

variable {B : Fin n → F}

/-- The condition on the input of Peel forces `t₊ > c₀`. -/
private theorem cZero_lt_of_input (hP : P.Valid) (hB : IsBasis B X)
    (short : maxGramSchmidtNorm B ≤ 2 ^ t * normalizedDet X / (omega P.nb * √n)) : cZero < t := by
  have ranks := hP.ranks
  have nd_pos := hB.isLat.nd_pos
  have nd_le : normalizedDet X ≤ maxGramSchmidtNorm B :=
    le_of_pow_le_pow_left₀
      (by omega) (maxGramSchmidtNorm_nonneg B) (hB.latticeRank_eq ▸ hB.isLat.nd_pow.trans_le hB.covol_le :)
  exact cZero_lt.trans_le (by logs [nd_le.trans short, hP.one_le_omega, 32 ≤ n])

/-- PAPER. P03 Section 17.2: step 1, which goes on until `j₁` vectors are drawn, yields entries in `[t₊ - c₀, t₊]`, and
each of its iterations decreases `U`. -/
public theorem step_one (hP : P.Valid) (hB : IsBasis B X)
    (short : maxGramSchmidtNorm B ≤ 2 ^ t * normalizedDet X / (omega P.nb * √n)) :
    (∀ l, P.r₁ < n - l ↔ l < P.j₁) ∧ ∀ {h : Hist F}, Defined X h → h.length ≤ P.j₁ →
    (∀ p ∈ h, p.1 = true) → h.All (ConcAt P t 0 X) → (∀ p ∈ h, drawnEntry X p ∈ Set.Icc (t - cZero) t) ∧
      h.All fun h ς x => relU X (block X ((ς, x) :: h)) < relU X (block X h) := by
  have ranks := hP.ranks
  have first (l) : P.r₁ < n - l ↔ l < P.j₁ := by rw [PeelPar.j₁]; omega
  refine ⟨first, fun {h} hh len plus conc => ?_⟩
  induction h with
  | nil => exact ⟨nofun, trivial⟩
  | cons p h ih =>
    obtain ⟨plus_p, plus_h⟩ := List.forall_mem_cons.1 plus
    obtain ⟨entries, decreasing⟩ := ih hh.1 (Nat.le_of_succ_le len) plus_h conc.1
    have long : P.r₁ < n - h.length := (first _).2 len
    have rank : (1 : ℝ) < n - h.length := by num [show h.length + 2 ≤ n by omega]
    have large := cZero_lt_of_input hP hB short
    obtain ⟨c, ⟨nonneg, le⟩, entry⟩ := entry_first hB.isLat hB.latticeRank_eq le_rfl hh conc.2 plus_p long
    have sum_nonneg : 0 ≤ (h.map (drawnEntry X)).sum :=
      List.sum_nonneg (List.forall_mem_map.2 fun q hq => by linarith [(entries q hq).1])
    have nonpos : relU X (block X h) ≤ 0 :=
      nonpos_of_mul_nonpos_right ((relU_eq hB.isLat hB.latticeRank_eq hh.1).trans_le (neg_nonpos.2 sum_nonneg))
        (by linarith)
    refine ⟨List.forall_mem_cons.2 ⟨⟨by linarith, by linarith⟩, entries⟩, decreasing, ?_⟩
    exact (relU_cons hB.isLat hB.latticeRank_eq hh (by omega)).trans_lt
      (add_lt_of_neg_right _ (div_neg_of_neg_of_pos (by linarith) (by linarith)))

end QL.P03

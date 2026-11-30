/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Square
import QL.P01.Shape.Dominance
public import QL.P01.Numbers.Near
import QL.P01.Shape.Basic
import QL.Num.Logs.Basic

/-! # The shapes `ν(α)` and the numbers attached to the partitions `α` -/

public section

/-! ## The shapes ν(α) (Definition 16.3) and the inequalities (16.5) for coefficients w_α.
A partition α with at most min{g, δ - g} parts is a shape whose further rows vanish. -/

open Finset

namespace QL

open Shape

variable {δ g m j : ℕ}

/-- The partition (2) lies in 𝒫_j. -/
theorem Pset_nonempty (h0 : 0 < g) (hg : g < δ) (hj : 0 < j) : (Pset δ g j).Nonempty := by
  have h1 : 1 ≤ δ := by omega
  refine ⟨2 • ω δ 1, mem_Pset.2 ⟨mem_Aset.2 ⟨?_, ?_⟩, smul_ω_ne_zero two_pos one_pos h1, ?_⟩⟩
  · simp [cols_ω one_pos h1]; omega
  · simp [row_ω h1]; omega
  · simp [size_ω h1]

/-- |α| ≤ δ₀ α_1 (proof of Lemma 16.7). -/
theorem size_le_of_mem {α : Shape δ} (hα : α ∈ Aset δ g m) : α.size ≤ delta0 δ * α.cols := by
  rw [α.size_eq_sum_colLen le_rfl, mul_comm]
  simpa using sum_le_card_nsmul (range α.cols) α.colLen _
    fun k _ => (colLen_le_of_mem hα k).trans min_le_delta0

theorem cols_lamMinus_le (α : Shape δ) : (lamMinus g α).cols ≤ α.cols := by
  rw [lamMinus, cols_sum]
  simpa using sum_le_card_nsmul (range α.cols) _ 1 fun k _ => cols_ω_le (δ := δ) (g - α.colLen k)

theorem cols_lamPlus {α : Shape δ} (h0 : 0 < g) (hg : g < δ) (hα : α ∈ Aset δ g m) :
    (lamPlus g α).cols = α.cols := by
  rw [lamPlus, cols_sum, sum_congr rfl fun k _ => cols_ω (by omega)
    (by have := colLen_le_of_mem hα k; omega)]
  simp

theorem isReduced_lamMinus (hg : g < δ) (α : Shape δ) : (lamMinus g α).IsReduced := by
  rw [Shape.IsReduced, lamMinus, mult_sum]
  exact sum_eq_zero fun k _ => isReduced_ω (by omega)

theorem nuOf_zero : nuOf g m (0 : Shape δ) = (2 * m) • ω δ g := by simp [nuOf, lamMinus, lamPlus]

theorem cols_nuOf_le {α : Shape δ} (h0 : 0 < g) (hg : g < δ) (hα : α ∈ Aset δ g m) :
    (nuOf g m α).cols ≤ 2 * m := by
  simp [cols, row_nuOf hg hα, h0]

theorem size_eq_sum_row_of_mem {α : Shape δ} (hα : α ∈ Aset δ g m) {r : ℕ} (hr : min g (δ - g) ≤ r) :
    α.size = ∑ a ∈ range r, α.row a := by
  have e {r : ℕ} (hr : min g (δ - g) ≤ r) :
      ∑ a ∈ range (min g (δ - g)), α.row a = ∑ a ∈ range r, α.row a :=
    sum_subset (range_subset_range.2 hr) fun a _ ha => by
      have := α.row_antitone (not_lt.1 (mem_range.not.1 ha))
      rw [(mem_Aset.1 hα).2] at this
      omega
  rw [size_eq_sum_row, ← e hr, ← e (by omega)]

/-- The first g rows of ν(α) have 2 g m - |α| boxes. -/
theorem psum_nuOf {α : Shape δ} (hg : g < δ) (hα : α ∈ Aset δ g m) :
    psum (nuOf g m α) g + α.size = 2 * g * m := by
  rw [psum_eq_sum_range, size_eq_sum_row_of_mem hα (min_le_left _ _), ← sum_range_reflect α.row,
    ← sum_add_distrib, sum_congr rfl (g := fun _ => 2 * m)]
  · simp; ring
  · intro a ha
    have := α.row_le_cols (g - 1 - a); have := (mem_Aset.1 hα).1
    rw [← row, row_nuOf hg hα]
    simp [mem_range.1 ha]
    omega

theorem size_nuOf {α : Shape δ} (hg : g < δ) (hα : α ∈ Aset δ g m) : (nuOf g m α).size = 2 * g * m := by
  have hc := colLen_le_of_mem hα
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (mem_Aset.1 hα).1
  rw [nuOf, size_add, size_add, add_assoc, lamMinus, lamPlus, size_sum, size_sum, ← sum_add_distrib,
    sum_congr rfl (g := fun _ => 2 * g), size_smul, size_ω hg.le, hk]
  · simp; ring
  · intro k _; have := hc k
    rw [size_ω (by omega), size_ω (by omega)]; omega

/-- p(λ⁻ + λ⁺) ≤ 2 a p(g), as p is concave (proof of Lemma 16.8). -/
theorem eval_lam_le {p : ℕ → ℝ} (hp : ConcaveUpTo δ p) (hp0 : p 0 = 0) {α : Shape δ} (hg : g < δ)
    (hα : α ∈ Aset δ g m) : (lamMinus g α).eval p + (lamPlus g α).eval p ≤ 2 * α.cols * p g := by
  rw [lamMinus, lamPlus, eval_sum, eval_sum, ← sum_add_distrib]
  refine (sum_le_card_nsmul _ _ (2 * p g) fun k _ => ?_).trans_eq (by simp; ring)
  have := colLen_le_of_mem hα k
  rw [eval_ω hp0 (by omega), eval_ω hp0 (by omega)]
  exact hp.pair_le (by omega) (by omega)

/-- f(λ⁻ + λ⁺) = 2 a t_g - 2 Σ_k c_k² (proof of Lemma 16.8). -/
theorem f_lam {α : Shape δ} (hg : g < δ) (hα : α ∈ Aset δ g m) :
    (lamMinus g α).f + (lamPlus g α).f =
      2 * α.cols * tg δ g - 2 * ∑ k ∈ range α.cols, (α.colLen k : ℝ) ^ 2 := by
  rw [lamMinus, lamPlus, f_sum, f_sum, ← sum_add_distrib,
    sum_congr rfl (g := fun k => 2 * tg δ g - 2 * (α.colLen k : ℝ) ^ 2)]
  · simp [mul_sum]; ring
  · intro k _; have := colLen_le_of_mem hα k
    have h := tg_pair (δ := δ) (g := g) (c := α.colLen k) (by omega) (by omega)
    rw [f_ω (by omega), f_ω (by omega), eq_sub_iff_add_eq]; exact_mod_cast h

/-- PAPER. P01 (after Definition 16.3): ν(α) arises from 2m ω_g by replacing pairs of columns of lengths g, g by pairs
of columns of lengths g - c_k, g + c_k. -/
theorem nuOf_add {α : Shape δ} (hα : α ∈ Aset δ g m) : nuOf g m α + ∑ _k ∈ range α.cols, (ω δ g + ω δ g) =
    (2 * m) • ω δ g + ∑ k ∈ range α.cols, (ω δ (g - α.colLen k) + ω δ (g + α.colLen k)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (mem_Aset.1 hα).1
  rw [nuOf, lamMinus, lamPlus, Nat.add_sub_cancel_left, sum_const, card_range, sum_add_distrib]
  module

/-- PAPER. P01 (after Definition 16.3): f(ν(α)) = 2 m t_g - 2 Σ_k c_k². -/
theorem f_nuOf {α : Shape δ} (hg : g < δ) (hα : α ∈ Aset δ g m) :
    (nuOf g m α).f = 2 * m * tg δ g - 2 * ∑ k ∈ range α.cols, (α.colLen k : ℝ) ^ 2 := by
  have := f_lam hg hα
  rw [nuOf, f_add, f_add, f_smul, f_ω hg.le, Nat.cast_mul, Nat.cast_sub (mem_Aset.1 hα).1]
  push_cast; linarith

/-! ## The numbers 𝖻_e, ε_α and w_α (Section 21.4: Definition 21.10, Lemma 21.11). -/

theorem epsBound_pos (hδ : 2 ≤ δ) {m : ℕ} (hm : 0 < m) (α : Shape δ) : 0 < epsBound δ g m α := by
  have hb : (0 : ℝ) < bE (tg δ g) α.size := by exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
  refine mul_pos (by positivity) (lt_min one_pos ?_)
  rcases α.size.eq_zero_or_pos with h | h
  · simp [h]
  · positivity

/-- Numbers `ε_α` as in (21.2) exist. -/
theorem exists_isEps (hδ : 2 ≤ δ) {m : ℕ} (hm : 0 < m) : ∃ ε, IsEps δ g m ε := by
  choose ε hε using fun α : Shape δ => exists_near (epsBound_pos (g := g) hδ hm α)
  exact ⟨ε, fun α _ => hε α⟩

/-- (Improvement) of Proposition 17.9: the weights `w_α` are positive. -/
theorem IsEps.wOf_pos {ε : Shape δ → ℝ} (h : IsEps δ g (2 * j) ε) (hj : 0 < j) {α : Shape δ}
    (hα : α ∈ Pset δ g j) : 0 < wOf δ g j ε α := by
  have := (h α (mem_Pset.1 hα).1).pos
  unfold wOf; split <;> positivity

/-- Proof of Lemma 21.11: a partition of e in 𝒫_j is determined by its parts other than the first. -/
private theorem card_size_le (h0 : 0 < g) (hg : g < δ) (e : ℕ) :
    #{α ∈ Pset δ g j | α.size = e} ≤ (1 + e) ^ (tg δ g - 1) := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_one_of_ne_zero (tg_pos h0 hg).ne'
  have hr : min g (δ - g) ≤ s + 1 := hs ▸ min_le_tg hg
  rw [hs, Nat.add_sub_cancel, add_comm 1 e]
  refine (card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin s => range (e + 1))
    (fun α i => α.row (i + 1)) (fun α hα => ?_) fun α hα β hβ h => ?_).trans_eq (by simp)
  · have cols_le := α.cols_le_size
    rw [(mem_filter.1 hα).2] at cols_le
    exact Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le ((α.row_le_cols _).trans cols_le))
  · obtain ⟨hα, hα'⟩ := mem_filter.1 hα
    obtain ⟨hβ, hβ'⟩ := mem_filter.1 hβ
    replace hα := (mem_Pset.1 hα).1
    replace hβ := (mem_Pset.1 hβ).1
    have same_rows (a) (ha : a < s) : α.row (a + 1) = β.row (a + 1) := congrFun h ⟨a, ha⟩
    rw [size_eq_sum_row_of_mem hα hr, sum_range_succ'] at hα'
    rw [size_eq_sum_row_of_mem hβ hr, sum_range_succ',
      ← sum_congr rfl fun a ha => same_rows a (mem_range.1 ha)] at hβ'
    refine Shape.ext_row fun a _ => ?_
    have tail_α := α.row_antitone (a := min g (δ - g)) (b := a)
    have tail_β := β.row_antitone (a := min g (δ - g)) (b := a)
    rw [(mem_Aset.1 hα).2] at tail_α
    rw [(mem_Aset.1 hβ).2] at tail_β
    rcases a with _ | a
    · omega
    · have same := same_rows a
      omega

/-- Proof of Lemma 21.11: 𝖻_e ≤ (1 + e)^t. -/
private theorem bE_le_pow (t e : ℕ) : bE t e ≤ (1 + e) ^ t := by
  rw [bE, add_comm, add_comm 1]
  exact Nat.choose_add_le_add_one_pow e _

/-- Proof of Lemma 21.11: the sum of the ε_α with |α| = e is at most x_e min{1, (δ₀ e / m)^{e/2}}. -/
private theorem IsEps.sum_le (h0 : 0 < g) (hg : g < δ) {ε : Shape δ → ℝ} (h : IsEps δ g (2 * j) ε) (e : ℕ) :
    ∑ α ∈ Pset δ g j with α.size = e, ε α ≤ 2 ^ (tg δ g + 2) * (1 + e : ℝ) ^ (3 * tg δ g - 1) *
      min 1 (((delta0 δ : ℝ) * e / (2 * j)) ^ ((e : ℝ) / 2)) := by
  set μ : ℝ := min 1 (((delta0 δ : ℝ) * e / (2 * j)) ^ ((e : ℝ) / 2)) with hμ
  have bE_le : (bE (tg δ g) e : ℝ) ≤ (1 + e) ^ tg δ g := mod_cast bE_le_pow _ e
  have card_le : (#{α ∈ Pset δ g j | α.size = e} : ℝ) ≤ (1 + e) ^ (tg δ g - 1) := mod_cast card_size_le h0 hg e
  refine (sum_le_card_nsmul _ _ (4 * (2 ^ tg δ g * ((1 + e) ^ tg δ g) ^ 2 * μ)) fun α hα => ?_).trans ?_
  · obtain ⟨hα, he⟩ := mem_filter.1 hα
    have near := (h α (mem_Pset.1 hα).1).le_four
    rw [epsBound, he, Nat.cast_mul 2, Nat.cast_ofNat, ← hμ] at near
    exact near.trans (by gcongr)
  · rw [nsmul_eq_mul, show 3 * tg δ g - 1 = tg δ g - 1 + tg δ g * 2 by have := tg_pos h0 hg; omega]
    exact (mul_le_mul_of_nonneg_right card_le (by positivity)).trans_eq (by ring)

/-- The w_α with |α| = e arise from the ε_α by the factor 1 or (3j)^t. -/
private theorem sum_wOf_eq (ε : Shape δ → ℝ) (e : ℕ) : ∑ α ∈ Pset δ g j with α.size = e, wOf δ g j ε α =
    (if e < eStar (tg δ g) then 1 else (3 * j : ℝ) ^ tg δ g) * ∑ α ∈ Pset δ g j with α.size = e, ε α := by
  rw [mul_sum]
  refine sum_congr rfl fun α hα => ?_
  rw [wOf, (mem_filter.1 hα).2]
  split <;> simp

/-- Proof of Lemma 21.11: log x_e ≤ 0.35 e (t + 2) + 0.55 e (3t - 1), as log 2 ≤ 0.35 e and log (1 + e) ≤ 0.55 e. -/
private theorem log_xe_le {t e : ℕ} (ht : 0 < t) (he : 2 ≤ e) :
    Real.log (2 ^ (t + 2) * (1 + e : ℝ) ^ (3 * t - 1)) ≤ 0.35 * e * (t + 2) + 0.55 * e * (3 * t - 1) := by
  have two : Real.log 2 ≤ 0.35 * e := by logs
  have rest : Real.log (1 + e) ≤ 0.55 * e := by logs [(3 : ℝ) ≤ 1 + e]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_sub (by omega),
    mul_comm (0.35 * e : ℝ), mul_comm (0.55 * e : ℝ)]
  push_cast
  gcongr
  num

/-- Proof of Lemma 21.11: 1/5 + (1/2) log δ₀ ≤ δ²/2. -/
private theorem log_delta0_le (hδ : 2 ≤ δ) : 1 / 5 + 1 / 2 * Real.log (delta0 δ) ≤ 1 / 2 * δ ^ 2 := by
  logs [delta0_pos hδ, two_mul_delta0_le (δ := δ)]

/-- Proof of Lemma 21.11: x_e δ₀^{e/2} ≤ exp(δ² e). -/
private theorem xe_le {t e : ℕ} (hδ : 2 ≤ δ) (ht : 0 < t) (h4 : 4 * t ≤ δ ^ 2) (he : 2 ≤ e) :
    2 ^ (t + 2) * (1 + e : ℝ) ^ (3 * t - 1) * (delta0 δ : ℝ) ^ ((e : ℝ) / 2) ≤ Real.exp (δ ^ 2 * e) := by
  have two_t_le : (2 * t : ℝ) ≤ 1 / 2 * δ ^ 2 := by num
  have log_le : Real.log (2 ^ (t + 2) * (1 + e : ℝ) ^ (3 * t - 1)) ≤ (2 * t + 1 / 5) * e :=
    (log_xe_le ht he).trans (by linarith [e.cast_nonneg (α := ℝ)])
  have pos := delta0_pos hδ
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity)]
  linarith only [log_le, mul_le_mul_of_nonneg_right two_t_le e.cast_nonneg,
    mul_le_mul_of_nonneg_right (log_delta0_le hδ) e.cast_nonneg]

/-- Proof of Lemma 21.11: (3j)^t = (3/2)^t m^t ≤ m^{t+1} ≤ m^{e/4} for e ≥ e_*. -/
private theorem three_mul_pow_le_rpow {t e : ℕ} (hm : (2 : ℝ) ^ (4 * t) ≤ 2 * j) (he : eStar t ≤ e) :
    (3 * j : ℝ) ^ t ≤ (2 * j : ℝ) ^ ((e : ℝ) / 4) := by
  have ratio_le : (3 / 2 : ℝ) ^ t ≤ 2 ^ (4 * t) := by
    rw [pow_mul]
    gcongr
    norm_num
  have exponent_le : ((t + 1 : ℕ) : ℝ) ≤ (e : ℝ) / 4 := by
    have cast_le : ((4 * t + 8 : ℕ) : ℝ) ≤ e := Nat.cast_le.2 he
    push_cast at cast_le ⊢
    linarith
  calc (3 * j : ℝ) ^ t = (3 / 2) ^ t * (2 * j) ^ t := by rw [← mul_pow]; congr 1; ring
    _ ≤ 2 * j * (2 * j) ^ t := by gcongr; exact ratio_le.trans hm
    _ = (2 * j : ℝ) ^ ((t + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast, pow_succ']
    _ ≤ (2 * j : ℝ) ^ ((e : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le ((one_le_pow₀ one_le_two).trans hm) exponent_le

/-- Proof of Lemma 21.11: (3j)^t x_e ≤ 4 · 3^t m^{7t-2} ≤ m^{7t-1} for 1 + e ≤ m². -/
private theorem three_mul_pow_mul_xe_le {t e : ℕ} (ht : 0 < t) (hm : (2 : ℝ) ^ (4 * t) ≤ 2 * j)
    (he : (1 + e : ℝ) ≤ (2 * j) ^ 2) :
    (3 * j : ℝ) ^ t * (2 ^ (t + 2) * (1 + e : ℝ) ^ (3 * t - 1)) ≤ (2 * j) ^ (7 * t - 1) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero ht.ne'
  have factor_le : (4 * 3 ^ (s + 1) : ℝ) ≤ 2 ^ (4 * (s + 1)) :=
    calc (4 * 3 ^ (s + 1) : ℝ) = 12 * 3 ^ s := by ring
      _ ≤ 16 * 16 ^ s := by gcongr <;> norm_num
      _ = 2 ^ (4 * (s + 1)) := by rw [pow_mul, pow_succ']; norm_num
  calc _ ≤ (3 * j : ℝ) ^ (s + 1) * (2 ^ (s + 1 + 2) * ((2 * j) ^ 2) ^ (3 * (s + 1) - 1)) := by gcongr
    _ = 4 * 3 ^ (s + 1) * (2 * j) ^ (7 * s + 5) := by
        rw [show 3 * (s + 1) - 1 = 3 * s + 2 by omega, ← pow_mul]
        ring
    _ ≤ 2 * j * (2 * j) ^ (7 * s + 5) := mul_le_mul_of_nonneg_right (factor_le.trans hm) (by positivity)
    _ = (2 * j) ^ (7 * (s + 1) - 1) := (pow_succ' ..).symm

/-- PAPER. P01 Lemma 21.11. -/
theorem IsEps.weightBound (h0 : 0 < g) (hg : g < δ) {ε : Shape δ → ℝ} (h : IsEps δ g (2 * j) ε)
    (hm : 2 ^ δ ^ 2 ≤ 2 * j) : WeightBound δ g j (wOf δ g j ε) := by
  have ht := tg_pos h0 hg
  have t_le : 4 * tg δ g ≤ δ ^ 2 := four_mul_tg_le
  have delta0_lt : delta0 δ < 2 * j := by logs [two_mul_delta0_le (δ := δ), delta0 δ ≤ δ ^ 2]
  have pow_le_m : (2 : ℝ) ^ (4 * tg δ g) ≤ 2 * j := by logs
  have sum_le (e) := (sum_wOf_eq ε e).trans_le ((mul_le_mul_of_nonneg_left (h.sum_le h0 hg e)
    (by split <;> positivity)).trans_eq (mul_assoc ..).symm)
  generalize tg δ g = t at *
  have one_le_m : (1 : ℝ) ≤ 2 * j := (one_le_pow₀ one_le_two).trans pow_le_m
  refine ⟨fun e he size_le => (sum_le e).trans ?_, fun e he => ?_⟩
  · have factor_le : (if e < eStar t then 1 else (3 * j : ℝ) ^ t) ≤ (2 * j : ℝ) ^ ((e : ℝ) / 4) := by
      split_ifs with h
      · exact Real.one_le_rpow one_le_m (by positivity)
      · exact three_mul_pow_le_rpow pow_le_m (not_lt.1 h)
    have min_le : ((delta0 δ : ℝ) * e / (2 * j)) ^ ((e : ℝ) / 2) ≤
        (delta0 δ : ℝ) ^ ((e : ℝ) / 2) * (2 * j : ℝ) ^ (-(3 * e : ℝ) / 8) := by logs [delta0_pos (δ := δ) (by omega)]
    calc _ ≤ (2 * j : ℝ) ^ ((e : ℝ) / 4) * (2 ^ (t + 2) * (1 + e : ℝ) ^ (3 * t - 1)) *
          ((delta0 δ : ℝ) ^ ((e : ℝ) / 2) * (2 * j : ℝ) ^ (-(3 * e : ℝ) / 8)) := by
          gcongr; exact (min_le_right _ _).trans min_le
      _ = 2 ^ (t + 2) * (1 + e : ℝ) ^ (3 * t - 1) * (delta0 δ : ℝ) ^ ((e : ℝ) / 2) *
          (2 * j : ℝ) ^ (-(e : ℝ) / 8) := by
          rw [show -(e : ℝ) / 8 = e / 4 + -(3 * e) / 8 by ring, Real.rpow_add (one_pos.trans_le one_le_m)]
          ring
      _ ≤ Real.exp (δ ^ 2 * e) * (2 * j : ℝ) ^ (-(e : ℝ) / 8) := by
          gcongr
          exact xe_le (by omega) ht t_le he
  · rcases ({α ∈ Pset δ g j | α.size = e}).eq_empty_or_nonempty with h | ⟨α, hα⟩
    · rw [h, sum_empty]; positivity
    have size_le : e ≤ delta0 δ * (2 * j) := by
      have hα' := (mem_Pset.1 (mem_filter.1 hα).1).1
      exact (mem_filter.1 hα).2 ▸ (size_le_of_mem hα').trans (Nat.mul_le_mul_left _ (mem_Aset.1 hα').1)
    have bound_le_sq : 1 + delta0 δ * (2 * j) ≤ (2 * j) ^ 2 := by logs
    have e_le_sq : (1 + e : ℝ) ≤ (2 * j) ^ 2 := by num
    have factor_le : (if e < eStar t then 1 else (3 * j : ℝ) ^ t) ≤ (3 * j : ℝ) ^ t := by
      split_ifs
      exacts [one_le_pow₀ (by linarith), le_rfl]
    calc _ ≤ _ := sum_le _
      _ ≤ (3 * j : ℝ) ^ t * (2 ^ (t + 2) * (1 + e : ℝ) ^ (3 * t - 1)) := by
        rw [← mul_one (_ ^ t * _)]
        gcongr
        exact min_le_left _ _
      _ ≤ (2 * j) ^ (7 * t - 1) := three_mul_pow_mul_xe_le ht pow_le_m e_le_sq
      _ ≤ (2 * j) ^ (2 * δ ^ 2) := pow_le_pow_right₀ one_le_m (by omega)

end QL

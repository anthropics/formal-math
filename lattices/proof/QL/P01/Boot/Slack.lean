/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Boot.Params
import QL.P01.Shape.Alpha
import Mathlib.Algebra.Order.Field.GeomSum
import QL.P01.Shape.Dominance
public import QLStatement.P01.Lemmas.Three.Slack
import QL.P01.Shape.Basic
import QL.Num.Logs.Basic

/-! # The condition (Shape bound) and the estimates for the first stage (Definition 16.5, Lemmas 16.7 and 16.8)

Functions on shapes are total; only their values at shapes with at most D columns are read. -/

public section

open Real Finset

namespace QL.Boot.Setting

open Shape

variable {K : Consts} {N δ : ℕ} {η : ℝ} {P : Setting K N δ η} {p p' : ℕ → ℝ} {H : Shape δ → ℝ} {A A₁ : ℝ} {g i j : ℕ}
  {γ : ℕ → ℝ}

theorem Slack.mono (h : P.Slack p H A) (hA : A ≤ A₁) : P.Slack p H A₁ :=
  ⟨h.nonneg.trans hA, fun ν h1 h2 h3 => (h.le ν h1 h2 h3).trans (by have := ν.f_nonneg; gcongr)⟩

/-- (Shape bound) for p gives (Shape bound) for every p' ≥ p (after Definition 17.11). -/
theorem Slack.mono_left (h : P.Slack p H A) (hp : ∀ g ≤ δ, p g ≤ p' g) : P.Slack p' H A :=
  ⟨h.nonneg, fun ν h1 h2 h3 => (h.le ν h1 h2 h3).trans (by have := eval_le_eval hp ν; gcongr)⟩

/-- (Shape bound) for the shapes i ω_g. -/
theorem Slack.le_smul_ω (h : P.Slack p H A) (h0 : 0 < g) (hg : g < δ) (hi : 0 < i) (hD : i ≤ P.D) :
    H (i • ω δ g) ≤ 2 * i * p g + A * tg δ g * i + P.c i := by
  have slack := h.le _ ((isReduced_ω hg).smul i) (smul_ω_ne_zero hi h0 hg.le) (by simpa [cols_ω h0 hg.le])
  rw [eval_smul, f_smul, cols_smul, cols_ω h0 hg.le, eval_ω_of_pos h0 hg.le, f_ω hg.le, mul_one] at slack
  linarith

/-- The step from shapes with a_δ = 0 to all shapes in (16.7), for one shape. -/
theorem RankOne.le_of_reduced (hK : K.Good) (h : P.RankOne p H) {μ : Shape δ} (hD : μ.cols ≤ P.D)
    (hμ : μ.reduced ≠ 0 → H μ.reduced ≤ 2 * μ.reduced.eval p + A * μ.reduced.f + P.c μ.reduced.cols) :
    H μ ≤ 2 * μ.eval p + A * μ.f + P.c μ.cols + cphi N := by
  have hδ : 0 < δ := by have := P.two_le_δ; omega
  have reduced_le : H μ.reduced ≤ 2 * μ.reduced.eval p + A * μ.reduced.f + P.c μ.cols := by
    by_cases h0 : μ.reduced = 0
    · simpa [h0, h.zero] using P.c_nonneg hK _
    · linarith [hμ h0, P.c_mono hK μ.cols_reduced_le]
  have eval_eq := congrArg (eval · p) μ.reduced_add
  simp only [eval_add, eval_smul, eval_ω_of_pos hδ le_rfl] at eval_eq
  rw [f_reduced] at reduced_le
  rcases Nat.eq_zero_or_pos (μ.mult δ) with h0 | h0
  · rw [IsReduced.reduced_eq h0] at reduced_le; linarith [cphi_nonneg P.one_le_N]
  · linarith [h.le μ hD h0]

/-- PAPER. (16.7); the condition λ ≠ 0 is not needed (c(0) is read with log 0 = 0). -/
theorem Slack.plus_excess (hK : K.Good) (h : P.Slack p H A) (h1 : P.RankOne p H) {μ : Shape δ}
    (hD : μ.cols ≤ P.D) : H μ ≤ 2 * μ.eval p + A * μ.f + P.c μ.cols + cphi N :=
  h1.le_of_reduced hK hD fun h0 => h.le _ μ.isReduced_reduced h0 (μ.cols_reduced_le.trans hD)

/-- t_g (A - A') ≤ A / 2 (before (16.9)). -/
theorem tg_mul_sub_le (P : Setting K N δ η) (hA : 0 ≤ A) (g : ℕ) : tg δ g * (A - P.A' A) ≤ A / 2 :=
  have τ_pos := P.tau_pos
  calc tg δ g * (A - P.A' A) = tg δ g * (A / (2 * tau δ)) := by unfold A'; ring
    _ ≤ tau δ * (A / (2 * tau δ)) := by gcongr; exact tg_le_tau
    _ = _ := by field

theorem A'_le_Abar (P : Setting K N δ η) (hA : 0 ≤ A) : P.A' A ≤ P.Abar A := by logs [P.tau_pos, A', Abar]

theorem Abar_nonneg (P : Setting K N δ η) (hA : 0 ≤ A) : 0 ≤ P.Abar A := by
  have := P.one_le_tau
  exact mul_nonneg (sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by linarith))) hA

theorem Abar_lt (P : Setting K N δ η) (hA : 0 < A) : P.Abar A < A := by
  have := P.tau_pos
  exact mul_lt_of_lt_one_left hA (sub_lt_self _ (by positivity))

/-- PAPER. (16.9), first inequality, for all A ≥ 0, g and i ≤ M (c(0) is read with log 0 = 0). -/
theorem le_B (hK : K.Good) (hA : 0 ≤ A) (hi : i ≤ P.M) : 2 * i * p g + A * tg δ g * i + P.c i ≤ P.B p A g i := by
  have mul_le := mul_le_mul (P.tg_mul_sub_le hA g) (Nat.cast_le.2 hi) (Nat.cast_nonneg i) (by positivity)
  unfold B; linarith [P.c_mono hK hi]

theorem B_add (a : ℕ) : P.B p A g (i + a) = P.B p A g i + 2 * a * p g + P.A' A * tg δ g * a := by
  unfold B
  push_cast
  ring

/-- PAPER. (16.9), second inequality, for all A ≥ 0, g and i. -/
theorem le_B_succ (hA : 0 ≤ A) : 2 * p g + A * tg δ g ≤ P.B p A g (i + 1) - P.B p A g i + A / 2 := by
  rw [B_add]
  push_cast
  linarith [P.tg_mul_sub_le hA g]

theorem GBound.of_le (hK : K.Good) (hA : 0 ≤ A) (h : γ i ≤ P.B p A g i) : P.GBound p A g γ i :=
  ⟨fun _ => h, by linarith [P.c_nonneg hK 1]⟩

/-- (16.10) for i ≤ M (proofs of Propositions 16.6 and 17.14). -/
theorem GBound.low (hK : K.Good) (h : P.Slack p H A) (h0 : 0 < g) (hg : g < δ) (hi : 0 < i) (hM : i ≤ P.M)
    (hγ : γ i ≤ H (i • ω δ g)) : P.GBound p A g γ i :=
  .of_le hK h.nonneg <| hγ.trans <|
    (h.le_smul_ω h0 hg hi (by have := P.M_le_D; omega)).trans (le_B hK h.nonneg hM)

/-- (16.10) for an odd index above M, from the even index below it. -/
theorem GBound.odd (h : P.Slack p H A) (h0 : 0 < g) (hg : g < δ) (hM : P.M ≤ i) (hi : Even i)
    (hb : P.GBound p A g γ i) (hγ : γ (i + 1) ≤ γ i + H (ω δ g)) : P.GBound p A g γ (i + 1) := by
  refine ⟨fun h' => absurd h' (by rw [Nat.even_add_one]; push Not; exact ⟨by omega, hi⟩), ?_⟩
  have row := h.le_smul_ω h0 hg one_pos (by have := P.M_le_D; have := P.M_pos; omega)
  rw [one_smul] at row; push_cast at row
  linarith [hb.even (.inr hi), le_B_succ (P := P) (p := p) (g := g) (i := i) h.nonneg]

/-! ## A sum over 𝒫_j (Lemma 16.7) -/

/-- The second inequality of Lemma 16.7, for all m > M: A m / 2 ≥ η M / (8 τ) ≥ (log M)⁴. -/
private theorem renewal_half (hK : K.Good) (hA : P.Astar ≤ A) {m : ℕ} (hM : P.M < m) :
    P.c P.D + P.cQ + 2 < A * m / 2 :=
  have le_sq : 1600 ^ 2 ≤ log P.M ^ 2 := by gcongr; exact P.le_log_M hK
  have A_pos := P.Astar_pos.trans_le hA
  calc _ ≤ log P.M ^ 2 + 2 := by linarith [(P.large hK).sum_le, cphi_nonneg P.one_le_N]
    _ < log P.M ^ 4 := by nlinarith
    _ ≤ η * P.M / (8 * tau δ) := P.log_pow_le hK
    _ = P.Astar * P.M / 2 := by unfold Astar; ring
    _ ≤ _ := by gcongr

/-- Proof of Lemma 16.7: 2 c(a) + c_φ / 2 ≤ C 𝖫 (1 + log e) ≤ C 𝖫 e for 1 ≤ a ≤ e, with C = 2 C_c + 9. -/
theorem err_le (hK : K.Good) {a e : ℕ} (ha : 0 < a) (hae : a ≤ e) :
    2 * P.c a + cphi N / 2 ≤ (2 * K.Cc + 9) * bigL N δ η * (1 + log e) ∧
      (2 * K.Cc + 9) * bigL N δ η * (1 + log e) ≤ (2 * K.Cc + 9) * bigL N δ η * e := by
  have one_le : (1 : ℝ) ≤ e := mod_cast ha.trans_le hae
  have le_Cc := hK.le_Cc
  have sq_le := P.sq_le_bigL
  have four_le := P.four_le_sq
  have log_nonneg := log_natCast_nonneg e
  have log_N := P.log_two_mul_nonneg
  constructor
  · have second : K.Cc * δ ^ 2 * (1 + log a) ≤ K.Cc * δ ^ 2 * (1 + log e) := by gcongr
    have first : 33 + 18 * log (2 * N) ≤ (2 * K.Cc + 9) * bigL N δ η - 2 * K.Cc * δ ^ 2 := by
      unfold bigL
      nlinarith [P.log_inv_nonneg]
    have first_mul := mul_le_mul first (show 1 ≤ 1 + log e by linarith) zero_le_one (by linarith)
    unfold c cErr cphi
    linarith [theta0_le P.one_le_N]
  · have log_le : 1 + log e ≤ e := by logs
    grw [log_le]
    logs

/-- Proof of Lemma 16.7: exp(C 𝖫 e + δ² e) m^{-e/8} ≤ m^{-e/16} for m ≥ M. -/
theorem small_le (hK : K.Good) {m : ℝ} (hm : P.M ≤ m) (e : ℕ) :
    exp ((2 * K.Cc + 9) * bigL N δ η * e + δ ^ 2 * e) * m ^ (-(e : ℝ) / 8) ≤ m ^ (-(e : ℝ) / 16) := by
  have M_pos : (0 : ℝ) < P.M := P.M_near.pos
  have log_le : log P.M ≤ log m := by gcongr
  have exponent : δ ^ 2 + (2 * K.Cc + 9) * bigL N δ η ≤ log m / 16 := by
    nlinarith [(P.large hK).log_M, mul_nonneg hK.Cc_pos.le P.cQ_nonneg, P.cQ_nonneg, P.sq_le_bigL]
  have m_pos := M_pos.trans_le hm
  calc _ ≤ exp (log m / 16 * e) * m ^ (-(e : ℝ) / 8) := by
        gcongr
        linarith [mul_le_mul_of_nonneg_right exponent e.cast_nonneg]
    _ = _ := by logs

/-- Proof of Lemma 16.7: 2 m^{-1/8} ≤ exp(-c_Q - 2) / 2 for m ≥ M. -/
theorem two_mul_rpow_le (hK : K.Good) {m : ℝ} (hm : P.M ≤ m) : 2 * m ^ (-1 / 8 : ℝ) ≤ exp (-P.cQ - 2) / 2 := by
  logs [P.bigL_le_log_M hK, P.four_le_sq.trans P.sq_le_bigL, P.cQ_nonneg, P.M_near.pos]

/-- Proof of Lemma 16.7: A a / 4 ≥ η m^{1/4} / (16 τ δ₀) ≥ (log M)⁴ / 2 if δ₀ a ≥ m^{1/4}, as 8 τ δ₀ ≤ δ³. -/
private theorem log_pow_le_mul (hK : K.Good) (hA : P.Astar ≤ A) {m : ℝ} (hm : P.M ≤ m) {a : ℕ}
    (ha : m ^ (1 / 4 : ℝ) ≤ delta0 δ * a) : log P.M ^ 4 / 2 ≤ A * a / 4 := by
  have hτ := P.tau_pos; have hη := P.η_pos
  have δ₀_pos : (0 : ℝ) < delta0 δ := by exact_mod_cast delta0_pos P.two_le_δ
  have le_cube : (8 * tau δ * delta0 δ : ℝ) ≤ δ ^ 3 := by logs [four_mul_tau_le (δ := δ), two_mul_delta0_le (δ := δ)]
  calc log P.M ^ 4 / 2 ≤ η * m ^ (1 / 4 : ℝ) / (16 * tau δ * delta0 δ) := by
        logs [(P.large hK).root, P.le_log_M hK, P.M_pos]
    _ ≤ P.Astar * a / 4 := by logs [Astar]
    _ ≤ _ := by gcongr

/-- The α ∈ 𝒫_j with |α| = e. -/
private theorem fiber_le {w x : Shape δ → ℝ} (hw0 : ∀ α ∈ Pset δ g j, 0 < w α) {e : ℕ} {B : ℝ}
    (hB : ∀ α ∈ Pset δ g j, α.size = e → x α ≤ B) :
    ∑ α ∈ Pset δ g j with α.size = e, w α * exp (x α) ≤ (∑ α ∈ Pset δ g j with α.size = e, w α) * exp B := by
  rw [sum_mul]
  refine sum_le_sum fun α hα => ?_
  obtain ⟨mem, size_eq⟩ := mem_filter.1 hα
  have := hw0 α mem
  gcongr; exact hB α mem size_eq

section

variable (hK : K.Good) (hA : P.Astar ≤ A) (hM : P.M < 2 * j) (hD : 2 * j ≤ P.D)
  {w : Shape δ → ℝ} (hw0 : ∀ α ∈ Pset δ g j, 0 < w α) (hw : WeightBound δ g j w)

include hK hA hM hw0 hw in
/-- Proof of Lemma 16.7, the terms with e ≤ m^{1/4}: the α with |α| = e contribute at most m^{-e/16}, and these numbers
add up to at most 2 m^{-1/8} ≤ exp(-c_Q - 2) / 2. -/
private theorem sum_small_le (n : ℕ) :
    ∑ e ∈ Ico 2 n with ((e : ℕ) : ℝ) ≤ (2 * j : ℝ) ^ (1 / 4 : ℝ), ∑ α ∈ Pset δ g j with α.size = e,
      w α * exp (2 * P.c α.cols + cphi N / 2 - A * α.cols / 4) ≤ exp (-P.cQ - 2) / 2 := by
  have M_pos : (0 : ℝ) < P.M := P.M_near.pos
  have M_le : (P.M : ℝ) ≤ 2 * j := by exact_mod_cast hM.le
  have m_pos : (0 : ℝ) < 2 * j := by linarith
  have pow_eq (e : ℕ) : (2 * j : ℝ) ^ (-(e : ℝ) / 16) = ((2 * j : ℝ) ^ (-1 / 16 : ℝ)) ^ e := by logs
  have ratio_le : (2 * j : ℝ) ^ (-1 / 16 : ℝ) ≤ 1 / 2 := by logs [P.le_log_M hK]
  have error_le (e : ℕ) (α : Shape δ) (hα : α ∈ Pset δ g j) (size_eq : α.size = e) :
      2 * P.c α.cols + cphi N / 2 - A * α.cols / 4 ≤ (2 * K.Cc + 9) * bigL N δ η * e := by
    obtain ⟨le_log, log_le⟩ :=
      err_le (P := P) hK (Shape.cols_pos.2 (mem_Pset.1 hα).2.1) (α.cols_le_size.trans size_eq.le)
    linarith [mul_nonneg (P.Astar_pos.trans_le hA).le α.cols.cast_nonneg]
  have term_le (e : ℕ) (he : 2 ≤ e) (small : (e : ℝ) ≤ (2 * j : ℝ) ^ (1 / 4 : ℝ)) : ∑ α ∈ Pset δ g j with α.size = e,
      w α * exp (2 * P.c α.cols + cphi N / 2 - A * α.cols / 4) ≤ (2 * j : ℝ) ^ (-(e : ℝ) / 16) :=
    calc _ ≤ _ := fiber_le hw0 (error_le e)
      _ ≤ exp (δ ^ 2 * e) * (2 * j : ℝ) ^ (-(e : ℝ) / 8) * exp ((2 * K.Cc + 9) * bigL N δ η * e) := by
          gcongr; exact hw.small e he small
      _ = exp ((2 * K.Cc + 9) * bigL N δ η * e + δ ^ 2 * e) * (2 * j : ℝ) ^ (-(e : ℝ) / 8) := by rw [exp_add]; ring
      _ ≤ _ := small_le hK M_le e
  calc _ ≤ ∑ e ∈ Ico 2 n with ((e : ℕ) : ℝ) ≤ (2 * j : ℝ) ^ (1 / 4 : ℝ), (2 * j : ℝ) ^ (-((e : ℕ) : ℝ) / 16) :=
        sum_le_sum fun e he => term_le e (mem_Ico.1 (mem_filter.1 he).1).1 (mem_filter.1 he).2
    _ ≤ ∑ e ∈ Ico 2 n, (2 * j : ℝ) ^ (-((e : ℕ) : ℝ) / 16) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ ≤ 2 * (2 * j : ℝ) ^ (-1 / 8 : ℝ) := by
        simp only [pow_eq]
        refine (geom_sum_Ico_le_of_lt_one (by positivity) (by linarith)).trans ?_
        rw [div_le_iff₀ (by linarith), ← pow_eq, show (-((2 : ℕ) : ℝ) / 16) = -1 / 8 by norm_num]
        nlinarith [rpow_pos_of_pos m_pos (-1 / 8)]
    _ ≤ _ := two_mul_rpow_le hK M_le

include hK hA hM hD hw0 hw in
/-- Proof of Lemma 16.7, the terms with e > m^{1/4}: there are at most δ₀ m ≤ m² values of e, and log m ≤ 2 log M. -/
private theorem sum_large_le :
    ∑ e ∈ Ico 2 (delta0 δ * (2 * j) + 1) with ¬((e : ℕ) : ℝ) ≤ (2 * j : ℝ) ^ (1 / 4 : ℝ),
      ∑ α ∈ Pset δ g j with α.size = e, w α * exp (2 * P.c α.cols + cphi N / 2 - A * α.cols / 4) ≤
        exp (-P.cQ - 2) / 2 := by
  have M_pos : (0 : ℝ) < P.M := P.M_near.pos
  have M_le : (P.M : ℝ) ≤ 2 * j := by exact_mod_cast hM.le
  have m_pos : (0 : ℝ) < 2 * j := by linarith
  have card_le : #{e ∈ Ico 2 (delta0 δ * (2 * j) + 1) | ¬((e : ℕ) : ℝ) ≤ (2 * j : ℝ) ^ (1 / 4 : ℝ)} ≤
      delta0 δ * (2 * j) :=
    (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
  have le_sq : delta0 δ * (2 * j) ≤ (2 * j) ^ 2 := by
    have δ₀_le : delta0 δ ≤ δ ^ 2 := by linarith [two_mul_delta0_le (δ := δ), Nat.le_self_pow two_ne_zero δ]
    rw [sq]
    exact Nat.mul_le_mul_right _ (((δ₀_le.trans (P.mc_bound hK).2).trans (P.large hK).mc_le).trans hM.le)
  have log_le : log (2 * j) ≤ 2 * log P.M := (log_le_log m_pos (by exact_mod_cast hD)).trans (P.large hK).log_D
  have term_le (e : ℕ) (he : 2 ≤ e) (large : (2 * j : ℝ) ^ (1 / 4 : ℝ) ≤ e) : ∑ α ∈ Pset δ g j with α.size = e,
      w α * exp (2 * P.c α.cols + cphi N / 2 - A * α.cols / 4) ≤
        (2 * j : ℝ) ^ (2 * δ ^ 2) * exp (2 * log P.M ^ 2 - log P.M ^ 4 / 2) := by
    refine (fiber_le hw0 fun α hα hs => ?_).trans (mul_le_mul_of_nonneg_right (hw.all e he) (exp_pos _).le)
    have mem := (mem_Pset.1 hα).1
    have e_le : (e : ℝ) ≤ delta0 δ * α.cols := mod_cast hs ▸ size_le_of_mem mem
    have c_le : P.c α.cols ≤ P.c P.D := P.c_mono hK ((mem_Aset.1 mem).1.trans hD)
    linarith [log_pow_le_mul hK hA M_le (large.trans e_le), (P.large hK).sum_le, P.cQ_nonneg, cphi_nonneg P.one_le_N,
      P.c_nonneg hK P.D]
  have exponent : (2 + 2 * δ ^ 2) * (2 * log P.M) + 2 * log P.M ^ 2 - log P.M ^ 4 / 2 + 1 ≤ -P.cQ - 2 := by
    logs [P.le_log_M hK, P.bigL_le_log_M hK, P.sq_le_bigL, P.cQ_nonneg]
  calc _ ≤ _ := sum_le_card_nsmul _ _ _ fun e he =>
        term_le e (mem_Ico.1 (mem_filter.1 he).1).1 (not_le.1 (mem_filter.1 he).2).le
    _ ≤ (2 * j : ℝ) ^ 2 * ((2 * j : ℝ) ^ (2 * δ ^ 2) * exp (2 * log P.M ^ 2 - log P.M ^ 4 / 2)) := by
        rw [nsmul_eq_mul]
        gcongr
        exact_mod_cast card_le.trans le_sq
    _ ≤ exp ((2 + 2 * δ ^ 2) * (2 * log P.M) + 2 * log P.M ^ 2 - log P.M ^ 4 / 2) := by logs
    _ ≤ _ := (le_div_iff₀' two_pos).2 (two_mul_exp_le exponent)

end

/-- PAPER. Lemma 16.7, for m = 2j. -/
theorem renewal (hK : K.Good) (hA : P.Astar ≤ A) (_ : 0 < g) (_ : g < δ) (hM : P.M < 2 * j)
    (hD : 2 * j ≤ P.D) {w : Shape δ → ℝ} (hw0 : ∀ α ∈ Pset δ g j, 0 < w α) (hw : WeightBound δ g j w) :
    ∑ α ∈ Pset δ g j, w α * exp (2 * P.c α.cols + cphi N / 2 - A * α.cols / 4) ≤ exp (-P.cQ - 2) ∧
      P.c P.D + P.cQ + 2 < A * (2 * j : ℕ) / 2 := by
  refine ⟨?_, renewal_half hK hA hM⟩
  have size_bounds : ∀ α ∈ Pset δ g j, α.size ∈ Ico 2 (delta0 δ * (2 * j) + 1) := fun α hα => by
    obtain ⟨mem, ne_zero, k, even⟩ := mem_Pset.1 hα
    have size_le := (size_le_of_mem mem).trans (Nat.mul_le_mul_left _ (mem_Aset.1 mem).1)
    have size_ne := Shape.size_eq_zero.not.2 ne_zero
    rw [mem_Ico]
    omega
  rw [← sum_fiberwise_of_maps_to size_bounds,
    ← sum_filter_add_sum_filter_not _ fun e : ℕ => (e : ℝ) ≤ (2 * j : ℝ) ^ (1 / 4 : ℝ)]
  linarith [sum_small_le hK hA hM hw0 hw (delta0 δ * (2 * j) + 1), sum_large_le hK hA hM hD hw0 hw]

/-! ## The first stage (Lemma 16.8) -/

/-- Proof of Lemma 16.8: (a + 1) / 2 - Σ_k c_k² ≤ -a / 4. -/
private theorem half_sub_le {α : Shape δ} (hα : α ∈ Pset δ g j) :
    ((α.cols : ℝ) + 1) / 2 - ∑ k ∈ range α.cols, (α.colLen k : ℝ) ^ 2 ≤ -(α.cols / 4) := by
  obtain ⟨-, ne_zero, even⟩ := mem_Pset.1 hα
  rcases (show 2 ≤ α.cols ∨ α.cols = 1 by have := cols_pos.2 ne_zero; omega) with two_le | one
  · have cols_le : (α.cols : ℝ) ≤ ∑ k ∈ range α.cols, (α.colLen k : ℝ) ^ 2 := by
      simpa using card_nsmul_le_sum (range α.cols) (fun k => (α.colLen k : ℝ) ^ 2) 1 fun k hk =>
        one_le_pow₀ (mod_cast colLen_pos.2 (mem_range.1 hk))
    calc _ ≤ ((α.cols : ℝ) + 1) / 2 - α.cols := by gcongr
      _ ≤ _ := by linarith [show (2 : ℝ) ≤ α.cols from mod_cast two_le]
  · have size_eq : α.size = α.colLen 0 := by simp [α.size_eq_sum_colLen le_rfl, one]
    have two_le : 2 ≤ α.colLen 0 := Nat.le_of_dvd (colLen_pos.2 (by omega)) (size_eq ▸ even).two_dvd
    have four_le : (4 : ℝ) ≤ α.colLen 0 ^ 2 := mod_cast Nat.pow_le_pow_left two_le 2
    rw [one, range_one, sum_singleton, Nat.cast_one]
    linarith

/-- Proof of Lemma 16.8, first display. -/
private theorem half_add_half_le (hK : K.Good) (hp : ConcaveUpTo δ p) (hp0 : p 0 = 0) (h1 : P.RankOne p H)
    (hH : P.Slack p H A) (h0 : 0 < g) (hg : g < δ) {m : ℕ} (hD : m ≤ P.D) {α : Shape δ} (hα : α ∈ Aset δ g m) :
    H (lamMinus g α) / 2 + H (lamPlus g α) / 2 ≤ 2 * α.cols * p g + A * α.cols * tg δ g -
      A * ∑ k ∈ range α.cols, (α.colLen k : ℝ) ^ 2 + P.c α.cols + cphi N / 2 := by
  have cols_le := (mem_Aset.1 hα).1.trans hD
  have minus_le : H (lamMinus g α) ≤ 2 * (lamMinus g α).eval p + A * (lamMinus g α).f + P.c α.cols := by
    by_cases zero : lamMinus g α = 0
    · simpa [zero, h1.zero] using P.c_nonneg hK _
    · linarith [hH.le _ (isReduced_lamMinus hg α) zero ((cols_lamMinus_le α).trans cols_le),
        P.c_mono hK (cols_lamMinus_le (g := g) α)]
  have plus_le := hH.plus_excess hK h1 ((cols_lamPlus h0 hg hα).trans_le cols_le)
  rw [cols_lamPlus h0 hg hα] at plus_le
  linarith [eval_lam_le hp hp0 hg hα, congrArg (A * ·) (f_lam hg hα)]

/-- (16.12), the second inequality of Lemma 16.8, for all g and M < m ≤ D. -/
theorem ascent_W (hK : K.Good) (hA : P.Astar ≤ A) {m : ℕ} (hM : P.M < m) (hD : m ≤ P.D) :
    2 * m * p g + A * (tg δ g - 1) * m + P.c m < P.B p A g m - P.cQ - 2 := by
  have A_nonneg := P.Astar_pos.le.trans hA
  have slack_le : A * (tg δ g - 1 / 2) * m ≤ tg δ g * P.A' A * m := by
    linarith [mul_le_mul_of_nonneg_right (P.tg_mul_sub_le A_nonneg g) (Nat.cast_nonneg m)]
  have difference :
      A * m / 2 - P.c m - P.cQ - 2 ≤ P.B p A g m - P.cQ - 2 - (2 * m * p g + A * (tg δ g - 1) * m + P.c m) := by
    unfold B
    linarith [P.c_nonneg hK P.M, show 0 ≤ A * P.M / 2 by positivity]
  linarith [renewal_half hK hA hM, P.c_mono hK hD]

/-- PAPER. Lemma 16.8, for m = 2j: (16.11) and (16.12). -/
theorem ascent (hK : K.Good) (hp : ConcaveUpTo δ p) (hp0 : p 0 = 0) (h1 : P.RankOne p H) (hA : P.Astar ≤ A)
    (hH : P.Slack p H A) (h0 : 0 < g) (hg : g < δ) (hM : P.M < 2 * j) (hD : 2 * j ≤ P.D)
    {w : Shape δ → ℝ} (hw0 : ∀ α ∈ Pset δ g j, 0 < w α) (hw : WeightBound δ g j w)
    {γ : ℕ → ℝ} (hγ0 : γ 0 = 0) (hγ : ∀ i, 1 ≤ i → i < 2 * j → γ i ≤ P.B p A g i + A / 2 + P.c 1) :
    ∑ α ∈ Pset δ g j, w α * exp (γ (2 * j - α.cols) + H (lamMinus g α) / 2 + H (lamPlus g α) / 2) ≤
        exp (P.B p A g (2 * j) - P.cQ - 2) ∧
      2 * (2 * j : ℕ) * p g + A * (tg δ g - 1) * (2 * j : ℕ) + P.c (2 * j) < P.B p A g (2 * j) - P.cQ - 2 := by
  refine ⟨?_, ascent_W hK hA hM hD⟩
  have A_nonneg := hH.nonneg
  have term_le (α : Shape δ) (hα : α ∈ Pset δ g j) :
      γ (2 * j - α.cols) + H (lamMinus g α) / 2 + H (lamPlus g α) / 2 ≤
        P.B p A g (2 * j) + (2 * P.c α.cols + cphi N / 2 - A * α.cols / 4) := by
    obtain ⟨mem, ne_zero, -⟩ := mem_Pset.1 hα
    have cols_pos := cols_pos.2 ne_zero
    have row_le : γ (2 * j - α.cols) ≤ P.B p A g (2 * j - α.cols) + A / 2 + P.c 1 := by
      rcases Nat.eq_zero_or_pos (2 * j - α.cols) with zero | pos
      · simp only [zero, hγ0, B, Nat.cast_zero, mul_zero, zero_mul, zero_add]; positivity
      · exact hγ _ pos (by omega)
    have B_eq := B_add (P := P) (p := p) (A := A) (g := g) (i := 2 * j - α.cols) α.cols
    rw [Nat.sub_add_cancel (mem_Aset.1 mem).1] at B_eq
    have second_display : γ (2 * j - α.cols) + H (lamMinus g α) / 2 + H (lamPlus g α) / 2 ≤ P.B p A g (2 * j) +
        A * ((α.cols + 1) / 2 - ∑ k ∈ range α.cols, (α.colLen k : ℝ) ^ 2) + 2 * P.c α.cols + cphi N / 2 := by
      linarith [half_add_half_le hK hp hp0 h1 hH h0 hg hD mem, P.c_mono hK cols_pos,
        mul_le_mul_of_nonneg_right (P.tg_mul_sub_le A_nonneg g) (Nat.cast_nonneg α.cols)]
    linarith [mul_le_mul_of_nonneg_left (half_sub_le hα) A_nonneg]
  calc _ ≤ ∑ α ∈ Pset δ g j, w α * exp (P.B p A g (2 * j) + (2 * P.c α.cols + cphi N / 2 - A * α.cols / 4)) :=
        sum_le_sum fun α hα => mul_le_mul_of_nonneg_left (exp_le_exp.2 (term_le α hα)) (hw0 α hα).le
    _ = exp (P.B p A g (2 * j)) * ∑ α ∈ Pset δ g j, w α * exp (2 * P.c α.cols + cphi N / 2 - A * α.cols / 4) := by
        simp only [mul_sum, exp_add (P.B p A g (2 * j)), mul_left_comm]
    _ ≤ exp (P.B p A g (2 * j)) * exp (-P.cQ - 2) := by gcongr; exact (renewal hK hA h0 hg hM hD hw0 hw).1
    _ = _ := by rw [← exp_add]; ring_nf

end QL.Boot.Setting

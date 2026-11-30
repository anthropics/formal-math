/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Boot.Slack
import QL.P01.Shape.Dominance
import QL.P01.Boot.Params
import QL.P01.Shape.Alpha
import QL.P01.Shape.Basic
public import QLStatement.P01.Lemmas.Three.Slack
import QL.Num.Logs.Basic

/-! # The second stage (Lemma 16.9) and the upper bound for functions on shapes (Proposition 16.6) -/

public section

open Real Finset

namespace QL.Boot.Setting

open Shape

variable {K : Consts} {N δ : ℕ} {η : ℝ} {P : Setting K N δ η} {p : ℕ → ℝ} {H H' : Shape δ → ℝ} {A : ℝ}

/-- Proof of Lemma 16.9, Step 1: A M / 4 ≥ η M / (16 τ) ≥ 2 c(M) + 3. -/
theorem two_c_le (hK : K.Good) (hA : P.Astar ≤ A) :
    η * P.M / (16 * tau δ) ≤ A * P.M / 4 ∧ 2 * P.c P.M + 3 ≤ η * P.M / (16 * tau δ) := by
  refine ⟨?_, ?_⟩
  · calc η * P.M / (16 * tau δ) = P.Astar * P.M / 4 := by unfold Astar; ring
      _ ≤ _ := by gcongr
  have c_le := P.c_mono hK (show P.M ≤ P.D by have := P.M_le_D; omega)
  have le_sq : 1600 ^ 2 ≤ log P.M ^ 2 := by gcongr; exact P.le_log_M hK
  calc _ ≤ 2 * log P.M ^ 2 + 3 := by linarith [(P.large hK).sum_le, cphi_nonneg P.one_le_N, P.cQ_nonneg]
    _ ≤ log P.M ^ 4 / 2 := by nlinarith
    _ ≤ η * P.M / (8 * tau δ) / 2 := by gcongr; exact P.log_pow_le hK
    _ = _ := by ring

/-- Step 1 of the proof of Lemma 16.9, the displayed formula. -/
private theorem sum_row_le (hK : K.Good) (hA : 0 ≤ A) {γ : ℕ → ℕ → ℝ}
    (hγ : ∀ g, 0 < g → g < δ → ∀ i, 1 ≤ i → i ≤ P.D → P.GBound p A g (γ g) i) {ν : Shape δ}
    (hν : ν.IsReduced) (hD : ν.cols ≤ P.D) :
    3 + ∑ g ∈ Icc 1 δ with 0 < ν.mult g, γ g (ν.mult g) - 2 * ν.eval p ≤
      P.A' A * ν.f + δ * (A * P.M / 2 + A / 2 + 2 * P.c P.M + 3) := by
  have hδ : (2 : ℝ) ≤ δ := mod_cast P.two_le_δ
  have c_one_le := P.c_mono hK (show 1 ≤ P.M from P.M_pos)
  have sum_le : ∑ g ∈ Icc 1 δ with 0 < ν.mult g, γ g (ν.mult g) ≤ ∑ g ∈ Icc 1 δ,
      (2 * (ν.mult g * p g) + P.A' A * (ν.mult g * tg δ g) + (A * P.M / 2 + A / 2 + 2 * P.c P.M)) := by
    rw [sum_filter]
    refine sum_le_sum fun g hg => ?_
    obtain ⟨one_le, le_δ⟩ := mem_Icc.1 hg
    split_ifs with h
    · have row := (hγ g one_le (le_δ.lt_of_ne fun e => h.ne' (e ▸ hν)) _ h ((ν.mult_le_cols g).trans hD)).all
      unfold B at row
      linarith
    · simp only [Nat.eq_zero_of_not_pos h, Nat.cast_zero, zero_mul, mul_zero, zero_add]
      positivity
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← eval_eq, ← f_eq] at sum_le
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at sum_le
  linarith

/-- Step 1 of the proof of Lemma 16.9: f(ν) ≥ δ D / 4 = 4 τ δ M if ν has more than D/2 columns. -/
private theorem le_f {ν : Shape δ} (hν : ν.IsReduced) (hl : P.D < 2 * ν.cols) : 4 * tau δ * δ * P.M ≤ ν.f := by
  have half_le : (δ : ℝ) / 2 ≤ (δ - 1 : ℕ) := by logs [P.two_le_δ]
  calc (4 * tau δ * δ * P.M : ℝ) = δ * P.D / 4 := by unfold D; push_cast; ring
    _ ≤ δ / 2 * ν.cols := by logs
    _ ≤ (δ - 1 : ℕ) * ν.cols := by gcongr
    _ ≤ ν.f := hν.le_f

/-- Step 1 of the proof of Lemma 16.9: more than D/2 columns. -/
private theorem rebuild_top (hK : K.Good) (hA : P.Astar ≤ A) {γ : ℕ → ℕ → ℝ}
    (hγ : ∀ g, 0 < g → g < δ → ∀ i, 1 ≤ i → i ≤ P.D → P.GBound p A g (γ g) i) {ν : Shape δ}
    (hν : ν.IsReduced) (hD : ν.cols ≤ P.D) (hl : P.D < 2 * ν.cols) :
    3 + ∑ g ∈ Icc 1 δ with 0 < ν.mult g, γ g (ν.mult g) ≤ 2 * ν.eval p + P.Abar A * ν.f := by
  have A_nonneg := P.Astar_pos.le.trans hA
  have hM : (2 : ℝ) ≤ P.M := mod_cast P.two_le_M hK
  have hτ := P.tau_pos
  have half_le : A / 2 ≤ A * P.M / 4 := by nlinarith
  have error_le : δ * (A * P.M / 2 + A / 2 + 2 * P.c P.M + 3) ≤ 1 / (4 * tau δ) * A * ν.f :=
    calc _ ≤ δ * (A * P.M) := by gcongr; linarith [(two_c_le hK hA).1, (two_c_le hK hA).2]
      _ = 1 / (4 * tau δ) * A * (4 * tau δ * δ * P.M) := by field_simp
      _ ≤ _ := by gcongr; exact le_f hν hl
  have Abar_eq : P.Abar A = P.A' A + 1 / (4 * tau δ) * A := by
    unfold Abar A'
    field
  rw [Abar_eq]
  linarith [sum_row_le hK A_nonneg hγ hν hD]

/-- PAPER. Lemma 16.9. -/
theorem rebuild (hK : K.Good) (hp : ConcaveUpTo δ p) (hp0 : p 0 = 0) (h1 : P.RankOne p H)
    (h1' : P.RankOne p H') (hA : P.Astar ≤ A) (hH : P.Slack p H A) {γ : ℕ → ℕ → ℝ}
    (hγ : ∀ g, 0 < g → g < δ → ∀ i, 1 ≤ i → i ≤ P.D → P.GBound p A g (γ g) i)
    (hi : ∀ ν : Shape δ, ν.IsReduced → ν ≠ 0 → ν.cols ≤ P.D → P.D < 2 * ν.cols →
      H' ν ≤ 3 + ∑ g ∈ Icc 1 δ with 0 < ν.mult g, γ g (ν.mult g))
    (hii : ∀ ν : Shape δ, ν.IsReduced → ν ≠ 0 → 2 * ν.cols ≤ P.D → ∃ μ ≤ 2 • ν,
      H' ν ≤ (if ν.cols < μ.reduced.cols then H' μ else H μ) / 2 + theta0 N + P.z ν.cols) :
    P.Slack p H' (P.Abar A) := by
  have Abar_nonneg := P.Abar_nonneg hH.nonneg
  refine ⟨Abar_nonneg, fun ν hν h0 hD => ?_⟩
  induction hn : P.D - ν.cols using Nat.strong_induction_on generalizing ν with | _ n ih
  rcases lt_or_ge P.D (2 * ν.cols) with hl | hl
  · linarith [hi ν hν h0 hD hl, rebuild_top hK hA hγ hν hD hl, P.c_nonneg hK ν.cols]
  obtain ⟨μ, hμ, h⟩ := hii ν hν h0 hl
  have cols_le : μ.cols ≤ 2 * ν.cols := by simpa using cols_le_of_le hμ
  have reduced_le := μ.cols_reduced_le
  have eval_le : μ.eval p ≤ 2 * ν.eval p := by simpa using eval_mono hp hp0 hμ
  have c_le := P.c_mono hK cols_le
  obtain ⟨f_le, f_le_of_few⟩ := f_le_of_le P.two_le_δ hν hμ
  have both_cases : (if ν.cols < μ.reduced.cols then H' μ else H μ) - 2 * μ.eval p ≤
      2 * P.Abar A * ν.f + P.c (2 * ν.cols) + cphi N := by
    split_ifs with hlt
    · have new := h1'.le_of_reduced (A := P.Abar A) hK (cols_le.trans hl) fun e =>
        ih _ (by omega) _ μ.isReduced_reduced e (by omega) rfl
      linarith [mul_le_mul_of_nonneg_left f_le Abar_nonneg]
    · have excess := hH.plus_excess hK h1 (cols_le.trans hl)
      have gain := mul_le_mul_of_nonneg_left (f_le_of_few (not_lt.1 hlt)) hH.nonneg
      have A'_le := mul_le_mul_of_nonneg_right (P.A'_le_Abar hH.nonneg) ν.f_nonneg
      unfold A' at A'_le
      linarith
  have last_display : H' ν - 2 * ν.eval p ≤ P.Abar A * ν.f + P.c ν.cols :=
    calc _ ≤ P.Abar A * ν.f + (P.c (2 * ν.cols) / 2 + cphi N / 2 + theta0 N + P.z ν.cols) := by linarith
      _ ≤ _ := by gcongr; exact P.c_root hK (cols_pos.2 h0)
  linarith

/-- Proof of Proposition 16.6: there are finitely many shapes ν ≠ 0 with a_δ = 0 and at most D columns, and f(ν) > 0 for
each of them; hence there is a least A in [A_*, ∞) with (Shape bound). -/
private theorem exists_least (H : Shape δ → ℝ) (p : ℕ → ℝ) :
    ∃ A, IsLeast {A | P.Astar ≤ A ∧ P.Slack p H A} A := by
  let s : Finset (Shape δ) := {ν ∈ upTo δ P.D | ν.IsReduced ∧ ν ≠ 0}
  let q (ν : Shape δ) : ℝ := (H ν - 2 * ν.eval p - P.c ν.cols) / ν.f
  have slack_iff (A : ℝ) : P.Astar ≤ A ∧ P.Slack p H A ↔ s.fold max P.Astar q ≤ A := by
    rw [fold_max_le]
    refine and_congr_right fun hA =>
      ⟨fun slack ν hν => ?_, fun bound => ⟨P.Astar_pos.le.trans hA, fun ν reduced ne_zero few => ?_⟩⟩
    · obtain ⟨few, reduced, ne_zero⟩ := mem_filter.1 hν
      rw [div_le_iff₀ (reduced.f_pos P.two_le_δ ne_zero)]
      linarith [slack.le ν reduced ne_zero (mem_upTo.1 few)]
    · linarith [(div_le_iff₀ (reduced.f_pos P.two_le_δ ne_zero)).1
        (bound ν (mem_filter.2 ⟨mem_upTo.2 few, reduced, ne_zero⟩))]
  exact ⟨_, (slack_iff _).2 le_rfl, fun A hA => (slack_iff A).1 hA⟩

/-- Proof of Proposition 16.6: (16.10) for even m = 2j > M, from (16.10) for smaller i, by Lemma 16.8. -/
private theorem gBound_even (hK : K.Good) (hp : ConcaveUpTo δ p) (hp0 : p 0 = 0) (h1 : P.RankOne p H)
    (add : ∀ ν ν', H (ν + ν') ≤ H ν + H ν') (hA : P.Astar ≤ A) (hH : P.Slack p H A) {g j : ℕ} (g0 : 0 < g) (hg : g < δ)
    (hM : P.M < 2 * j) (hD : 2 * j ≤ P.D) {w : Shape δ → ℝ} (w0 : ∀ α ∈ Pset δ g j, 0 < w α) (hw : WeightBound δ g j w)
    (weighted : H ((2 * j) • ω δ g) ≤
      max (2 * (2 * j : ℕ) * p g) (log (∑ α ∈ Pset δ g j, w α * exp (H (nuOf g (2 * j) α) / 2))) + P.cQ + 2)
    (ih : ∀ i, 1 ≤ i → i < 2 * j → H (i • ω δ g) ≤ P.B p A g i + A / 2 + P.c 1) :
    P.GBound p A g (fun i => H (i • ω δ g)) (2 * j) := by
  obtain ⟨sum_le, degree_le⟩ :=
    ascent (γ := fun i => H (i • ω δ g)) hK hp hp0 h1 hA hH g0 hg hM hD w0 hw (by simpa using h1.zero) ih
  have log_le : log (∑ α ∈ Pset δ g j, w α * exp (H (nuOf g (2 * j) α) / 2)) ≤ P.B p A g (2 * j) - P.cQ - 2 := by
    rw [log_le_iff_le_exp (sum_pos (fun α hα => mul_pos (w0 α hα) (exp_pos _)) (Pset_nonempty g0 hg (by omega)))]
    refine le_trans (sum_le_sum fun α hα => ?_) sum_le
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (w0 α hα).le
    rw [nuOf, two_mul (2 * j - α.cols), add_smul]
    set x := (2 * j - α.cols) • ω δ g
    linarith [add (x + x + lamMinus g α) (lamPlus g α), add (x + x) (lamMinus g α), add x x]
  have one_le : (1 : ℝ) ≤ tg δ g := mod_cast tg_pos g0 hg
  have slack_nonneg : 0 ≤ A * (tg δ g - 1) * (2 * j : ℕ) :=
    mul_nonneg (mul_nonneg hH.nonneg (by linarith)) (Nat.cast_nonneg _)
  have first_le : 2 * (2 * j : ℕ) * p g ≤ P.B p A g (2 * j) - P.cQ - 2 := by linarith [P.c_nonneg hK (2 * j)]
  exact .of_le hK hH.nonneg (weighted.trans (by linarith [max_le first_le log_le]))

/-- Proof of Proposition 16.6: (Subadditivity) and (Rank-one bound) give (16.6). -/
theorem Properties.rankOne {w : ℕ → ℕ → Shape δ → ℝ} (h : P.Properties p w H) : P.RankOne p H := by
  refine ⟨h.zero, fun μ _ hk => ?_⟩
  have split := h.add μ.reduced (μ.mult δ • ω δ δ)
  rw [reduced_add] at split
  linarith [h.one _ hk]

/-- PAPER. After (16.10), and Section 14.2: the bounds (16.10) for γ_g(i) = H(i ω_g), by induction on i. -/
theorem Properties.gBound (hK : K.Good) (hp : ConcaveUpTo δ p) (hp0 : p 0 = 0) {w : ℕ → ℕ → Shape δ → ℝ}
    (hw : P.Weights w) (h : P.Properties p w H) (hA : P.Astar ≤ A) (hH : P.Slack p H A) {g : ℕ} (g0 : 0 < g)
    (hg : g < δ) (i : ℕ) (i1 : 1 ≤ i) (iD : i ≤ P.D) : P.GBound p A g (fun i => H (i • ω δ g)) i := by
  induction i using Nat.strong_induction_on with | _ i ih
  rcases le_or_gt i P.M with hM | hM
  · exact .low hK hH g0 hg i1 hM le_rfl
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · obtain ⟨w0, hw⟩ := hw g j g0 hg hM iD
    exact gBound_even hK hp hp0 h.rankOne h.add hA hH g0 hg hM iD w0 hw (h.weighted g j g0 hg hM iD)
      fun i a b => (ih i b a (by omega)).all
  · obtain ⟨k, hk⟩ := P.even_M hK
    have := P.M_pos
    exact .odd hH g0 hg (by omega) (even_two_mul j) (ih _ (by omega) (by omega) (by omega))
      (by simpa [succ_nsmul] using h.add _ _)

/-- PAPER. Proposition 16.6. -/
theorem boot (hK : K.Good) (hp : ConcaveUpTo δ p) (hp0 : p 0 = 0) {w : ℕ → ℕ → Shape δ → ℝ} (hw : P.Weights w)
    (h : P.Properties p w H) : P.Slack p H P.Astar := by
  obtain ⟨A, ⟨hA, hH⟩, least⟩ := exists_least (P := P) H p
  have products (ν : Shape δ) : H ν ≤ 3 + ∑ g ∈ Icc 1 δ with 0 < ν.mult g, H (ν.mult g • ω δ g) := by
    have columns : ∑ g ∈ Icc 1 δ with 0 < ν.mult g, ν.mult g • ω δ g = ν := by
      rw [sum_filter_of_ne fun g _ h => Nat.pos_of_ne_zero fun e => h (by simp [e]), sum_mult_smul_ω]
    have subadditive := le_sum_of_subadditive H h.zero.le h.add {g ∈ Icc 1 δ | 0 < ν.mult g} fun g => ν.mult g • ω δ g
    rw [columns] at subadditive
    linarith
  have roots (ν : Shape δ) (ne_zero : ν ≠ 0) (few : 2 * ν.cols ≤ P.D) :
      ∃ μ ≤ 2 • ν, H ν ≤ H μ / 2 + theta0 N + P.z ν.cols := by
    obtain ⟨μ, greatest⟩ := exists_eq_ciSup_of_finite (f := fun μ : Set.Iic (2 • ν) => H μ)
    exact ⟨μ, μ.2, greatest ▸ h.root ν (cols_pos.2 ne_zero) few⟩
  have rebuilt := rebuild hK hp hp0 h.rankOne h.rankOne hA hH (fun g => h.gBound hK hp hp0 hw hA hH)
    (fun ν _ _ _ _ => products ν) fun ν _ ne_zero few => by simpa using roots ν ne_zero few
  by_contra not_slack
  have lt : P.Astar < A := hA.lt_of_ne fun e => not_slack (e ▸ hH)
  exact (least ⟨le_max_left _ _, rebuilt.mono (le_max_right _ _)⟩).not_gt
    (max_lt lt (P.Abar_lt (P.Astar_pos.trans lt)))

/-- For a shape with a_δ = 0 and more than D/2 columns, (A - Ā) f(ν) exceeds c(D). -/
private theorem c_lt_gain (hK : K.Good) (hA : P.Astar ≤ A) {ν : Shape δ} (hν : ν.IsReduced) (hl : P.D < 2 * ν.cols) :
    P.c P.D < 1 / (4 * tau δ) * A * ν.f :=
  have le_sq : 1600 ^ 2 ≤ log P.M ^ 2 := by gcongr; exact P.le_log_M hK
  have A_pos := P.Astar_pos.trans_le hA
  have τ_pos := P.tau_pos
  calc _ ≤ log P.M ^ 2 := by linarith [(P.large hK).sum_le, cphi_nonneg P.one_le_N, P.cQ_nonneg]
    _ < log P.M ^ 4 := by nlinarith
    _ ≤ η * P.M / (8 * tau δ) := P.log_pow_le hK
    _ = 1 / 2 * (P.Astar * P.M) := by unfold Astar; ring
    _ ≤ δ * (A * P.M) := by gcongr; linarith [show (2 : ℝ) ≤ δ from mod_cast P.two_le_δ]
    _ = 1 / (4 * tau δ) * A * (4 * tau δ * δ * P.M) := by field
    _ ≤ _ := by gcongr; exact le_f hν hl

/-- PAPER. Section 14.2, the bootstrap argument, and the Overview (integral forms): as λ = 2ν occurs in the maximum,
(Subadditivity) and (Square-root bound) do not yield a smaller A. They hold of H = 2 p + A f (the second even without
its error terms), which satisfies (Shape bound) for A, but not for Ā. -/
theorem add_and_root (hK : K.Good) (hA : P.Astar ≤ A) (hH : ∀ ν, H ν = 2 * ν.eval p + A * ν.f) :
    (∀ ν ν', H (ν + ν') ≤ H ν + H ν') ∧ (∀ ν, H ν ≤ (⨆ μ : Set.Iic (2 • ν), H μ) / 2) ∧ P.Slack p H A ∧
      ¬P.Slack p H (P.Abar A) := by
  refine ⟨fun ν ν' => ?_, fun ν => ?_, ⟨P.Astar_pos.le.trans hA, fun ν _ _ _ => ?_⟩, fun slack => ?_⟩
  · rw [hH, hH, hH, eval_add, f_add]
    linarith
  · have double : H (2 • ν) = 2 * H ν := by
      rw [hH, hH, eval_smul, f_smul, Nat.cast_ofNat]
      ring
    linarith [le_ciSup (f := fun μ : Set.Iic (2 • ν) => H μ) (Finite.bddAbove_range _) ⟨_, Set.self_mem_Iic⟩]
  · linarith [hH ν, P.c_nonneg hK ν.cols]
  · have two_le := P.two_le_δ
    have D_pos : 0 < P.D := by linarith [P.M_le_D, P.M_pos]
    have reduced := (isReduced_ω (show 1 < δ by omega)).smul P.D
    have cols_eq : (P.D • ω δ 1).cols = P.D := by simp [cols_ω one_pos (show 1 ≤ δ by omega)]
    have bound := slack.le _ reduced (smul_ω_ne_zero D_pos one_pos (by omega)) cols_eq.le
    rw [hH, cols_eq, Abar] at bound
    linarith [c_lt_gain hK hA reduced (by omega)]

end QL.Boot.Setting

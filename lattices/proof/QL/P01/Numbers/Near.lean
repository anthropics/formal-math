/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Numbers
public import QL.Num.App.Functions
import QL.Num.Logs.Basic

/-! Powers of two near a given number (Convention 17.6) and the numbers Θ₀, ϑ₀, c_φ of (19.2) and Section 16.2. -/

public section

open Real

namespace QL

@[sign] theorem Near.pos {x B : ℝ} (h : Near x B) : 0 < x := h.pow.pos

theorem Near.base_pos {x B : ℝ} (h : Near x B) : 0 < B := by
  have := h.pos
  have := h.le_four
  linarith

theorem Near.log_le {x B : ℝ} (h : Near x B) : log x ≤ log B + log 4 := by logs [h.base_pos, h.pos, h.le_four]

theorem Near.le_log {x B : ℝ} (h : Near x B) : log B ≤ log x := log_le_log h.base_pos h.le

/-- Every positive number has a power of two near it. -/
theorem exists_near {B : ℝ} (hB : 0 < B) : ∃ x, Near x B := by
  obtain ⟨k, lower, upper⟩ := exists_mem_Ico_zpow hB (one_lt_two (α := ℝ))
  refine ⟨2 ^ (k + 1), ⟨_, rfl⟩, upper.le, ?_⟩
  rw [zpow_add_one₀ two_ne_zero]; linarith

/-- A power of two that is at least one is a natural power of two. -/
theorem IsPow2.exists_nat {x : ℝ} (h : IsPow2 x) (h1 : 1 ≤ x) : ∃ k : ℕ, x = 2 ^ k := by
  obtain ⟨k, rfl⟩ := h
  have hk : 0 ≤ k := by
    by_contra hk
    exact absurd h1 (not_le.2 (zpow_lt_one_of_neg₀ one_lt_two (not_le.1 hk)))
  exact ⟨k.toNat, by rw [← zpow_natCast, Int.toNat_of_nonneg hk]⟩

/-- x is an integer if B ≥ 1. -/
theorem Near.exists_nat {x B : ℝ} (h : Near x B) (hB : 1 ≤ B) : ∃ k : ℕ, x = 2 ^ k :=
  h.pow.exists_nat (hB.trans h.le)

/-- The numbers of Convention 17.6 exist, as integers if `B ≥ 1`. -/
theorem exists_nat_near {B : ℝ} (hB : 1 ≤ B) : ∃ n : ℕ, Near n B := by
  obtain ⟨x, hx⟩ := exists_near (zero_lt_one.trans_le hB)
  obtain ⟨k, rfl⟩ := hx.exists_nat hB
  exact ⟨2 ^ k, by exact_mod_cast hx⟩

/-- A natural power of two other than one is even. -/
theorem IsPow2.even {n : ℕ} (h : IsPow2 n) (h2 : 2 ≤ n) : Even n := by
  obtain ⟨k, hk⟩ := h.exists_nat (by exact_mod_cast (by omega : 1 ≤ n))
  obtain rfl : n = 2 ^ k := by exact_mod_cast hk
  rcases k with _ | k
  · simp at h2
  · exact ⟨2 ^ k, by ring⟩

/-- PAPER. P01, the text after (19.2): `17² log 2 > 200` and `2⁶ log 20 < 192`. -/
theorem Theta0_at_one : 200 < 17 ^ 2 * log 2 ∧ 2 ^ 6 * log 20 < 192 := by interval

/-- PAPER. P01, the text after (19.2): the difference of the two sides, divided by `N²`, increases with `t = N m_Z`. -/
theorem Theta0_gap_mono :
    MonotoneOn (fun t : ℝ => 17 ^ 2 * log (2 * t) - 2 ^ 6 * log (20 * t)) (Set.Ioi 0) := by
  intro s (hs : 0 < s) t (ht : 0 < t) h
  have expand {c u : ℝ} (hc : c ≠ 0) (hu : 0 < u) : log (c * u) = log c + log u := log_mul hc hu.ne'
  simp only [expand two_ne_zero, expand (show (20 : ℝ) ≠ 0 by norm_num), hs, ht]
  linarith [log_le_log hs h]

/-- (19.2), the inequality. -/
theorem Theta0_sq_ge {N mZ : ℝ} (hN : 1 ≤ N) (hm : 1 ≤ mZ) :
    2 ^ 6 * N ^ 2 * log (20 * N * mZ) ≤ Theta0 N mZ ^ 2 := by
  have one_le : 1 ≤ N * mZ := one_le_mul_of_one_le_of_one_le hN hm
  have increases := Theta0_gap_mono (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 (one_pos.trans_le one_le)) one_le
  simp only [mul_one, ← mul_assoc] at increases
  have divided : 2 ^ 6 * log (20 * N * mZ) ≤ 17 ^ 2 * log (2 * N * mZ) := by
    linarith [Theta0_at_one.1, Theta0_at_one.2]
  rw [Theta0, mul_pow, mul_pow, sq_sqrt (log_nonneg (by nlinarith))]
  linarith [mul_le_mul_of_nonneg_left divided (sq_nonneg N)]

theorem le_Theta0 {N mZ : ℝ} (hN : 1 ≤ N) (hm : 1 ≤ mZ) : 13 * N ≤ Theta0 N mZ := by
  logs [Theta0, 0.64 ≤ log (2 * N * mZ)]

@[sign] theorem Theta0_pos {N mZ : ℝ} (hN : 1 ≤ N) (hm : 1 ≤ mZ) : 0 < Theta0 N mZ := by
  linarith [le_Theta0 hN hm]

theorem Theta0_mono {N N' mZ mZ' : ℝ} (hN : 1 ≤ N) (hm : 1 ≤ mZ) (h : N ≤ N') (h' : mZ ≤ mZ') :
    Theta0 N mZ ≤ Theta0 N' mZ' := by
  have : 0 ≤ N' := by linarith
  unfold Theta0; gcongr

theorem two_le_theta0 {N : ℕ} (hN : 1 ≤ N) : 2 ≤ theta0 N := by
  logs [theta0, le_Theta0 (Nat.one_le_cast.2 hN) (Nat.one_le_cast.2 hN)]

theorem theta0_le {N : ℕ} (hN : 1 ≤ N) : theta0 N ≤ 3 + 2 * log (2 * N) := by logs [theta0, Theta0]

theorem cphi_nonneg {N : ℕ} (hN : 1 ≤ N) : 0 ≤ cphi N := by
  unfold cphi; linarith [two_le_theta0 hN]

noncomputable instance HasApp.Theta0 (N m : ℝ) [HasApp N] [HasApp m] : HasApp (QL.Theta0 N m) :=
  inferInstanceAs (HasApp (17 * N * √(Real.log (2 * N * m))))

noncomputable instance HasApp.theta0 (N : ℕ) : HasApp (QL.theta0 N) :=
  inferInstanceAs (HasApp (Real.log (QL.Theta0 N N)))

end QL

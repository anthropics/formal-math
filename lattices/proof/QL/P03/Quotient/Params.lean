/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P03.Quotient.Frame
import QL.P03.ExtrapolateWeights
public import QLStatement.P03.Lemmas.Notions
import QL.Num.Logs.Basic

/-! # Paper 3: the parameters (8.2) and (10.1), and their sizes in terms of `ℓ = ln (2n / δ)` -/

public section

namespace QL.P03

open P02 Real

attribute [sign] Range FineJ Rep Data

/-- `ℓ = ln (2 n / δ)`, as in Section 11. -/
@[expose] noncomputable def ell (n : ℕ) (δ : ℝ) : ℝ := log (2 * n / δ)

variable {n m J : ℕ}

theorem fineJ_iff {θ : ℝ} (hθ : 0 ≤ θ) : FineJ J θ m ↔ 1 ≤ J ∧ 4900 * m * (epsJ J : ℝ) ^ 2 ≤ θ ^ 2 := by
  have e : (epsJ J * (70 * √m) : ℝ) ^ 2 = 4900 * m * (epsJ J : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, sq_sqrt m.cast_nonneg]
    ring
  rw [← e, sq_le_sq₀ (by positivity) hθ]
  exact ⟨fun h => ⟨h.one_le, h.le⟩, fun h => ⟨h.1, h.2⟩⟩

theorem FineJ.mono {θ : ℝ} {m' : ℕ} (h : FineJ J θ m) (le : m' ≤ m) : FineJ J θ m' :=
  ⟨h.one_le, le_trans (by gcongr) h.le⟩

/-! ## The remarks after (8.2) -/

section
variable {K : Type} [Field K] [LinearOrder K] {δ H2 : K}

omit [LinearOrder K] in
/-- `1 / θ = O(n² / δ)` -/
theorem inv_theta : 1 / theta n δ = 9 * (n ^ 2 / δ) := by rw [theta, one_div_div, mul_div_assoc]

@[sign] theorem Range.theta_pos [IsStrictOrderedRing K] (h : Range n δ) : 0 < theta n δ :=
  div_pos h.pos (by positivity)

/-- PAPER. P03 Equation 8.2, the sentence after it: `θ ≤ 1/9`. -/
theorem Range.theta_le [IsStrictOrderedRing K] (h : Range n δ) : theta n δ ≤ 1 / 9 := by
  have hn : (1 : K) ≤ n := mod_cast h.one_le
  rw [theta, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [h.le_one]

variable [Emb K]

theorem re_theta : re (theta n δ) = theta n (re δ) := by simp [theta, map_ofNat]

theorem mbar_re [FloorRing K] : mbar n (re δ) = mbar n δ := by
  rw [mbar, mbar, ceilLog_eq, ceilLog_eq, ← ceil_re (1 / (2 * theta n δ)), map_div₀, map_mul, map_one, map_ofNat,
    re_theta]

theorem Range.real (h : Range n δ) : Range n (re δ) :=
  ⟨h.one_le, re_pos.2 h.pos, by simpa using re_le_re.2 h.le_one⟩

theorem Range.re_theta_pos (h : Range n δ) : 0 < re (theta n δ) := re_theta (δ := δ) ▸ h.real.theta_pos

theorem Range.re_theta_le (h : Range n δ) : re (theta n δ) ≤ 1 / 9 := re_theta (δ := δ) ▸ h.real.theta_le

private theorem Range.four_le (h : Range n δ) : 2 ^ 2 ≤ 1 / (2 * re (theta n δ)) := by
  logs [h.re_theta_pos, h.re_theta_le]

section
variable [FloorRing K]

/-- PAPER. P03 Equation 8.2: `m̄ = 4 n ⌈lg (1/2θ)⌉`. -/
theorem Range.cast_mbar (h : Range n δ) : (mbar n δ : ℝ) = 4 * n * ⌈logb 2 (1 / (2 * re (theta n δ)))⌉₊ := by
  rw [← mbar_re, mbar, ← re_theta, ceilLog_eq_ceil_logb (by linarith [h.four_le])]
  push_cast
  rfl

/-- PAPER. P03 Equation 8.2, the sentence after it: `4 k lg (1/2θ) ≤ m̄` for `k ≤ n`. -/
theorem Range.le_mbar (h : Range n δ) {k : ℕ} (hk : k ≤ n) :
    4 * k * logb 2 (1 / (2 * re (theta n δ))) ≤ mbar n δ := by
  logs [h.cast_mbar, h.four_le]

@[sign] theorem Range.eight_le_mbar (h : Range n δ) : 8 ≤ mbar n δ := by
  have two_le : 2 ≤ logb 2 (1 / (2 * re (theta n δ))) := by logs [h.four_le, h.re_theta_pos]
  logs [h.le_mbar h.one_le]

end

/-- PAPER. P03 Equation 8.2, the sentence after it: `e^(-π H²) ≤ δ/8n`. -/
theorem Params.exp_le (h : Params n δ H2) : exp (-π * re H2) ≤ re δ / (8 * n) := by logs [h.lower, h.real.pos, h.one_le]

/-- `1/2 ≤ H² ≤ n / δ` (proof of Lemma 11.1). -/
theorem Params.sq_mem (h : Params n δ H2) : 1 / 2 ≤ re H2 ∧ re H2 ≤ n / re δ := by
  logs [h.lower, h.upper, h.real.pos, h.real.le_one, h.one_le]

theorem Params.sqrt_pos (h : Params n δ H2) : 0 < √(re H2) := Real.sqrt_pos.2 (by linarith [h.sq_mem.1])

end

/-! ## Sizes -/

namespace Range

variable {δ : ℝ} (h : Range n δ)
include h

private theorem two_le : 2 ≤ 2 * n / δ := by logs [h.le_one, h.pos, h.one_le]

theorem log_two_le : log 2 ≤ ell n δ := log_le_log two_pos h.two_le

theorem le_ell : 0.69 ≤ ell n δ := by linarith [h.log_two_le, log_two_gt_d9]

theorem log_eight_mul : log (8 * n / δ) = 2 * log 2 + ell n δ := by logs [ell]

/-- `1 / θ = 9 n² / δ ≤ 9/4 · e^(2ℓ)`, where `e^ℓ = 2 n / δ`. -/
private theorem inv_theta_le : 1 / theta n δ ≤ 9 / 4 * (2 * n / δ) ^ 2 :=
  calc _ = 9 * (n ^ 2 / δ) := inv_theta
    _ ≤ 9 * (n ^ 2 / δ ^ 2) := by logs [h.le_one, h.pos]
    _ = _ := by ring

/-- `m̄ = O(n ℓ)` -/
theorem mbar_le_ell : mbar n δ ≤ 40 * n * ell n δ := by
  have cube : 1 / (2 * theta n δ) ≤ (2 * n / δ) ^ 3 := by logs [h.inv_theta_le, h.two_le, h.theta_pos]
  have lg_le : logb 2 (1 / (2 * theta n δ)) ≤ 3 * (2 * ell n δ) :=
    (logb_le_mul_logb (by positivity) cube).trans (by grw [logb_le_two_mul_log (one_le_two.trans h.two_le)]; rfl)
  have ceil_le : (⌈logb 2 (1 / (2 * theta n δ))⌉₊ : ℝ) ≤ 10 * ell n δ := by
    logs [h.le_ell, show _ ≤ 1 / (2 * theta n δ) from h.four_le]
  logs [show _ = 4 * n * (⌈logb 2 (1 / (2 * theta n δ))⌉₊ : ℝ) from h.cast_mbar]

/-- By (9.2), `ε_J ≤ e^(-16 ℓ)` for `J ≥ 8 ℓ`. -/
private theorem epsJ_le (hJ : 8 * ell n δ ≤ J) : (epsJ J : ℝ) ≤ ((2 * n / δ) ^ 16)⁻¹ := by
  have three_le : 3 ≤ J := mod_cast (by linarith [h.le_ell] : (3 : ℝ) ≤ J)
  exact (epsJ_bounds (by omega)).2.trans (by logs [ell, h.two_le])

/-- (10.1) holds with `m̄` in place of `m` for `J ≥ 8 ℓ`. -/
theorem fineJ_of_le (hJ : 8 * ell n δ ≤ J) : FineJ J (theta n δ) (mbar n δ) := by
  have one_le : 1 ≤ J := mod_cast (by linarith [h.le_ell] : (1 : ℝ) ≤ J)
  have ell_le : ell n δ ≤ 2 * n / δ := log_le_self (zero_le_two.trans h.two_le)
  have mbar_le : (mbar n δ : ℝ) ≤ 40 * (2 * n / δ) ^ 2 := by logs [h.mbar_le_ell, h.le_ell, h.pos, h.le_one]
  have theta_ge : (9 / 4 * (2 * n / δ) ^ 2)⁻¹ ≤ theta n δ :=
    inv_le_of_inv_le₀ h.theta_pos ((one_div _).ge.trans h.inv_theta_le)
  refine (fineJ_iff h.theta_pos.le).2 ⟨one_le, ?_⟩
  calc 4900 * mbar n δ * (epsJ J : ℝ) ^ 2 ≤ 4900 * (40 * (2 * n / δ) ^ 2) * ((2 * n / δ) ^ 16)⁻¹ ^ 2 := by
        grw [h.epsJ_le hJ, mbar_le]
    _ ≤ (9 / 4 * (2 * n / δ) ^ 2)⁻¹ ^ 2 := by logs [h.two_le]
    _ ≤ theta n δ ^ 2 := by gcongr

end Range

end QL.P03

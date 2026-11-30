/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QLStatement.P01.PartTwo
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import QLStatement.Base.Lattice.Given
public import QL.Tactic.Num.Sign
import QL.Num.Logs.Basic
import QL.Analysis.Calculus.Interval
public import PaperDefs.P01.Notions

/-! # The numbers `v_J` (Definition 11.7, Lemma 11.12), and the least `J` with `v_J < γ` (Theorem B, Corollary 11.17) -/

namespace QL

open Real Set Filter Topology

export ModuleLattices (decodingRatio leastListIndex decodingRank Phi minWidth)

variable {J j : ℕ} {γ x y : ℝ}

/-- `log v_x` for real `x > 0`, as in the proof of Lemma 11.12(b). -/
noncomputable def logV (x : ℝ) : ℝ := log (1 + 1 / x) / 2 + log (1 + x) / (2 * x)

@[sign] public theorem vJ_pos (hJ : 1 ≤ J) : 0 < decodingRatio J := by
  unfold decodingRatio; positivity

theorem log_vJ (hJ : 1 ≤ J) : log (decodingRatio J) = logV J := by
  have : log (1 + 1 / J) = log (J + 1) - log J := by logs [(1 + 1 / J : ℝ) = (J + 1) / J]
  rw [decodingRatio, logV, this, add_comm (1 : ℝ)]
  logs

theorem vJ_eq_exp (hJ : 1 ≤ J) : decodingRatio J = exp (logV J) := by rw [← log_vJ hJ, exp_log (vJ_pos hJ)]

theorem logV_pos (hx : 0 < x) : 0 < logV x :=
  add_pos (half_pos (log_pos (by simpa using hx))) (div_pos (log_pos (by linarith)) (by positivity))

/-- Proof of 11.12(b): `log v_x` has the derivative `-log(1+x)/(2x²)`. -/
theorem hasDerivAt_logV (hx : 0 < x) : HasDerivAt logV (-log (1 + x) / (2 * x ^ 2)) x := by
  have first := (((hasDerivAt_inv hx.ne').const_add 1).log (by positivity)).div_const 2
  have second := (((hasDerivAt_id' x).const_add 1).log (by positivity)).div ((hasDerivAt_id' x).const_mul 2)
    (by positivity)
  convert first.add second using 1
  · ext z
    simp [logV]
  · field_simp
    ring

/-- Proof of 11.12(b): the derivative is negative. -/
theorem strictAntiOn_logV : StrictAntiOn logV (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun _ hx => (hasDerivAt_logV hx).continuousAt.continuousWithinAt)
    fun x hx => by
      have hx : 0 < x := by simpa using hx
      rw [(hasDerivAt_logV hx).deriv]
      exact div_neg_of_neg_of_pos (neg_lt_zero.2 (log_pos (by linarith))) (by positivity)

theorem logV_lt (hx : 0 < x) (h : x < y) : logV y < logV x := strictAntiOn_logV hx (hx.trans h) h

/-- Proof of 11.12(b): `log v_x` tends to `0` as `x → ∞`. -/
theorem tendsto_logV : Tendsto logV atTop (𝓝 0) := by
  have first : Tendsto (fun x : ℝ => log (1 + 1 / x) / 2) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.const_add (1 : ℝ)).log (by simp)).div_const 2
  have second := (tendsto_pow_log_div_mul_add_atTop 2 (-2) 1 two_ne_zero).comp
    (tendsto_atTop_add_const_left _ 1 tendsto_id)
  simpa using (first.add second).congr fun x => show _ = logV x by simp [logV, mul_add, add_comm]

/-- `v_J^(2J) = (J+1)^(J+1) / J^J` is rational (proof of Corollary 11.17). -/
public theorem vJ_pow_two_mul (hJ : 1 ≤ J) : decodingRatio J ^ (2 * J) = ((J : ℝ) + 1) ^ (J + 1) / (J : ℝ) ^ J := by
  logs [decodingRatio]

/-- PAPER. P01 Lemma 11.12 (a), the formula: `v_J^J = J^(1/2) (1 + 1/J)^((J+1)/2)`. -/
public theorem vJ_pow (hJ : 1 ≤ J) : decodingRatio J ^ J = √J * (1 + 1 / (J : ℝ)) ^ (((J : ℝ) + 1) / 2) := by
  rw [show (1 : ℝ) + 1 / J = (J + 1) / J by field_simp]
  logs [decodingRatio]

/-- PAPER. P01 Lemma 11.12 (a): the value `v_J^J` is attained at `y² = 1/J`. -/
public theorem vJ_pow_eq (hJ : 1 ≤ J) (hy : 0 < y) (h : y ^ 2 = 1 / J) :
    (1 + y ^ 2) ^ (((J : ℝ) + 1) / 2) / y = decodingRatio J ^ J := by
  have h0 : (0 : ℝ) < J := by positivity
  have : √(J : ℝ) = y⁻¹ := by rw [sqrt_eq_iff_mul_self_eq h0.le (by positivity), ← mul_inv, ← sq, h, one_div, inv_inv]
  rw [vJ_pow hJ, this, h]
  ring

/-- Proof of 11.12(a): the logarithmic derivative of `(1 + y²)^((J+1)/2) / y` is `(J+1) y/(1+y²) - 1/y`. -/
theorem hasDerivAt_log_div (J : ℕ) (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => log ((1 + y ^ 2) ^ (((J : ℝ) + 1) / 2) / y)) ((J + 1) * y / (1 + y ^ 2) - 1 / y) y := by
  have h := ((((hasDerivAt_pow 2 y).const_add 1).log (by positivity)).const_mul (((J : ℝ) + 1) / 2)).sub
    (hasDerivAt_log hy.ne')
  refine (h.congr_of_eventuallyEq ((eventually_gt_nhds hy).mono fun z hz => ?_)).congr_deriv ?_
  · simp only [Pi.sub_apply]
    rw [log_div (by positivity) hz.ne', log_rpow (by positivity)]
  · simp
    field_simp

/-- Proof of 11.12(a): the logarithmic derivative has the sign of `y² - 1/J`; so it vanishes at `y² = 1/J` only. -/
theorem logDeriv_eq (hJ : 1 ≤ J) (hy : 0 < y) :
    ((J : ℝ) + 1) * y / (1 + y ^ 2) - 1 / y = J / (y * (1 + y ^ 2)) * (y ^ 2 - 1 / J) := by
  field_simp
  ring

/-- PAPER. P01 Lemma 11.12 (a): `v_J^J` is the minimum of `(1 + y²)^((J+1)/2) / y` over `y > 0`. -/
public theorem isLeast_vJ_pow (hJ : 1 ≤ J) :
    IsLeast ((fun y : ℝ => (1 + y ^ 2) ^ (((J : ℝ) + 1) / 2) / y) '' Ioi 0) (decodingRatio J ^ J) := by
  have ha : 0 < √(1 / J : ℝ) := by positivity
  have e := vJ_pow_eq hJ ha (sq_sqrt (by positivity))
  refine ⟨⟨√(1 / J), ha, e⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hy : 0 < y := hy
  rw [← e, ← log_le_log_iff (by positivity) (by positivity)]
  have hd {s : Set ℝ} (hs : s ⊆ Ioi 0) := fun z (hz : z ∈ s) => (hasDerivAt_log_div J (hs hz)).hasDerivWithinAt (s := s)
  have deriv_nonpos_before {z : ℝ} (hz : 0 < z) (le : z ≤ √(1 / J)) : (J + 1) * z / (1 + z ^ 2) - 1 / z ≤ 0 := by
    rw [logDeriv_eq hJ hz]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 ((le_sqrt' hz).1 le))
  have deriv_nonneg_after {z : ℝ} (hz : 0 < z) (le : √(1 / J) ≤ z) : 0 ≤ (J + 1) * z / (1 + z ^ 2) - 1 / z := by
    rw [logDeriv_eq hJ hz]
    exact mul_nonneg (by positivity) (sub_nonneg.2 ((sqrt_le_left hz.le).1 le))
  rcases le_total y √(1 / J) with h | h
  · have hs : Icc y √(1 / J) ⊆ Ioi 0 := fun z hz => hy.trans_le hz.1
    exact ordConnected_Icc.antitoneOn_of_hasDerivWithinAt (hd hs) (fun z hz => deriv_nonpos_before (hs hz) hz.2)
      ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  · have hs : Icc √(1 / J) y ⊆ Ioi 0 := fun z hz => ha.trans_le hz.1
    exact ordConnected_Icc.monotoneOn_of_hasDerivWithinAt (hd hs) (fun z hz => deriv_nonneg_after (hs hz) hz.1)
      ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h

/-- PAPER. P01 Lemma 11.12 (b): `v_1 = 2`. -/
@[simp] public theorem vJ_one : decodingRatio 1 = 2 := by norm_num [decodingRatio]

/-- PAPER. P01 Lemma 11.12 (b): `v_1 > v_2 > ⋯`. -/
public theorem vJ_strictAntiOn : StrictAntiOn decodingRatio (Ici 1) := fun a ha b hb h => by
  rw [vJ_eq_exp ha, vJ_eq_exp hb]
  exact exp_lt_exp.2 (logV_lt (by exact_mod_cast ha) (by exact_mod_cast h))

/-- PAPER. P01 Lemma 11.12 (b): `v_J > 1`. -/
public theorem one_lt_vJ (hJ : 1 ≤ J) : 1 < decodingRatio J := by
  rw [vJ_eq_exp hJ]
  exact one_lt_exp_iff.2 (logV_pos (by positivity))

public theorem vJ_le_two (hJ : 1 ≤ J) : decodingRatio J ≤ 2 := vJ_one ▸ vJ_strictAntiOn.antitoneOn (le_refl 1) hJ hJ

/-- PAPER. P01 Lemma 11.12 (c): `J^(1/2) (1 + 1/J)^((j+1)/2) ≤ v_J^j` for `j ≥ J`. -/
public theorem sqrt_mul_rpow_le_vJ_pow (hJ : 1 ≤ J) (hj : J ≤ j) :
    √J * (1 + 1 / (J : ℝ)) ^ (((j : ℝ) + 1) / 2) ≤ decodingRatio J ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  have root_le : (1 + 1 / (J : ℝ)) ^ (1 / 2 : ℝ) ≤ decodingRatio J := by
    refine le_of_pow_le_pow_left₀ (by omega : J ≠ 0) (vJ_pos hJ).le ?_
    calc ((1 + 1 / (J : ℝ)) ^ (1 / 2 : ℝ)) ^ J ≤ √J * (1 + 1 / (J : ℝ)) ^ (((J : ℝ) + 1) / 2) := by logs
      _ = decodingRatio J ^ J := (vJ_pow hJ).symm
  calc _ = decodingRatio J ^ J * ((1 + 1 / (J : ℝ)) ^ (1 / 2 : ℝ)) ^ d := by rw [vJ_pow hJ]; logs
    _ ≤ decodingRatio J ^ J * decodingRatio J ^ d := by gcongr
    _ = _ := (pow_add ..).symm

/-- PAPER. P01 Lemma 11.12 (d): `v_J < γ` for `1 < γ ≤ 2` and `J ≥ 3/(2(γ-1)) log(e/(γ-1))`. -/
public theorem vJ_lt (hJ : 1 ≤ J) (h1 : 1 < γ) (h2 : γ ≤ 2) (h : 3 / (2 * (γ - 1)) * log (exp 1 / (γ - 1)) ≤ J) :
    decodingRatio J < γ := by
  obtain ⟨u, rfl⟩ : ∃ u, γ = 1 + u := ⟨γ - 1, by ring⟩
  have hu : 0 < u := by linarith
  have hu1 : u ≤ 1 := by linarith
  rw [add_sub_cancel_left] at h
  set y := log (exp 1 / u) with hy
  have log_inv : log (1 / u) = y - 1 := by
    rw [hy, log_div (exp_pos 1).ne' hu.ne', log_exp, one_div, log_inv]
    ring
  have hy1 : 1 ≤ y := by linarith [log_nonneg (one_le_one_div hu hu1)]
  set x := 3 / (2 * u) * y with hx
  have hx0 : 0 < x := by positivity
  have one_add_le : 1 + x ≤ 5 / 2 * y * (1 / u) := by
    rw [mul_one_div, le_div_iff₀ hu, add_mul, hx, show 3 / (2 * u) * y * u = 3 / 2 * y by field_simp]
    linarith
  have log_one_add_le : log (1 + x) ≤ 2 * y + log (5 / 2) - 2 :=
    calc log (1 + x) ≤ log (5 / 2 * y * (1 / u)) := log_le_log (by positivity) one_add_le
      _ = log (5 / 2) + log y + log (1 / u) := by rw [log_mul, log_mul] <;> positivity
      _ ≤ _ := by linarith [log_le_sub_one_of_pos (one_pos.trans_le hy1)]
  have display : 2 * x * logV x < 2 * y :=
    calc 2 * x * logV x = x * log (1 + 1 / x) + log (1 + x) := by rw [logV]; field_simp
      _ ≤ 1 + log (1 + x) := by gcongr; logs
      _ ≤ 2 * y + log (5 / 2) - 1 := by linarith
      _ < 2 * y := by linarith [show log (5 / 2) < 1 by logs]
  rw [vJ_eq_exp hJ, ← lt_log_iff_exp_lt (by positivity)]
  calc logV J ≤ logV x := h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun e => (logV_lt hx0 e).le
    _ < 2 / 3 * u := by
      refine lt_of_mul_lt_mul_left (display.trans_eq ?_) (by positivity : 0 ≤ 2 * x)
      rw [hx]; field_simp
    _ < u * log 2 := by logs
    _ ≤ log (1 + u) := by logs [rpow_one_add_le_one_add_mul_self (s := 1) (p := u) (by norm_num) hu.le hu1]

/-- PAPER. P01 Lemma 11.12 (b): the `v_J` tend to `1`. -/
public theorem tendsto_vJ : Tendsto decodingRatio atTop (𝓝 1) := by
  have := (continuous_exp.tendsto 0).comp (tendsto_logV.comp tendsto_natCast_atTop_atTop)
  rw [exp_zero] at this
  exact this.congr' ((eventually_ge_atTop 1).mono fun J hJ => (vJ_eq_exp hJ).symm)

theorem exists_vJ_lt (h : 1 < γ) : ∃ J, 1 ≤ J ∧ decodingRatio J < γ :=
  ((eventually_ge_atTop 1).and (tendsto_vJ.eventually_lt_const h)).exists

/-! ### The least `J` with `v_J < γ` -/

public theorem one_le_leastJ (h : 1 < γ) : 1 ≤ leastListIndex γ := (Nat.sInf_mem (exists_vJ_lt h)).1

public theorem vJ_leastJ_lt (h : 1 < γ) : decodingRatio (leastListIndex γ) < γ := (Nat.sInf_mem (exists_vJ_lt h)).2

public theorem leastJ_le (hJ : 1 ≤ J) (h : decodingRatio J < γ) : leastListIndex γ ≤ J := Nat.sInf_le ⟨hJ, h⟩

/-- Proof of Theorem B(a): `J = 1` for `γ > 2`. -/
public theorem leastJ_eq_one (h : 2 < γ) : leastListIndex γ = 1 :=
  le_antisymm (leastJ_le le_rfl (vJ_one ▸ h)) (one_le_leastJ (by linarith))

/-- Theorem B(a), the bound `J < 1 + 3/(2(γ-1)) log(e/(γ-1))` for `γ ≤ 2`. -/
public theorem leastJ_lt (h1 : 1 < γ) (h2 : γ ≤ 2) :
    leastListIndex γ < 1 + 3 / (2 * (γ - 1)) * log (exp 1 / (γ - 1)) := by
  have h0 : 0 < 3 / (2 * (γ - 1)) * log (exp 1 / (γ - 1)) := by logs [0 < γ - 1, γ - 1 ≤ 1]
  have hJ := Nat.one_le_ceil_iff.2 h0
  exact (Nat.cast_le.2 (leastJ_le hJ (vJ_lt hJ h1 h2 (Nat.le_ceil _)))).trans_lt
    ((Nat.ceil_lt_add_one h0.le).trans_eq (add_comm _ _))

/-- Proof of Corollary 11.17: `v_J < γ` is decided by comparing `γ^(2J)` with `v_J^(2J)`. -/
public theorem vJ_lt_iff (hJ : 1 ≤ J) (h : 0 < γ) :
    decodingRatio J < γ ↔ ((J : ℝ) + 1) ^ (J + 1) < γ ^ (2 * J) * (J : ℝ) ^ J := by
  rw [← pow_lt_pow_iff_left₀ (vJ_pos hJ).le h.le (by omega : 2 * J ≠ 0), vJ_pow_two_mul hJ, div_lt_iff₀ (by positivity)]

/-- The number `γ^(2J) - v_J^(2J)` in the proof of Corollary 11.17. -/
def gapPow (γ : ℚ) (J : ℕ) : ℚ := γ ^ (2 * J) - ((J : ℚ) + 1) ^ (J + 1) / (J : ℚ) ^ J

theorem cast_gapPow (hJ : 1 ≤ J) (γ : ℚ) : (gapPow γ J : ℝ) = γ ^ (2 * J) - decodingRatio J ^ (2 * J) := by
  rw [vJ_pow_two_mul hJ, gapPow]
  push_cast
  rfl

theorem den_gapPow_le (hJ : 1 ≤ J) (γ : ℚ) : (gapPow γ J).den ≤ γ.den ^ (2 * J) * J ^ J := by
  have h : (((J : ℚ) + 1) ^ (J + 1) / (J : ℚ) ^ J).den ∣ J ^ J := by
    have := Rat.den_dvd ((J + 1) ^ (J + 1)) (J ^ J)
    rw [Rat.divInt_eq_div] at this
    push_cast at this
    exact_mod_cast this
  exact Nat.le_of_dvd (by have := γ.pos; positivity) ((Rat.sub_den_dvd _ _).trans (mul_dvd_mul (Rat.den_pow _ _).dvd h))

/-- Proof of Corollary 11.17: `γ^(2J) - v_J^(2J)` has a denominator of at most `2 J β + J lg J` bits. -/
theorem den_gapPow_le_rpow (hJ : 1 ≤ J) {γ : ℚ} {β : ℕ} (hβ : γ.den ≤ 2 ^ β) :
    ((gapPow γ J).den : ℝ) ≤ 2 ^ (2 * J * β + J * logb 2 J : ℝ) := by
  logs [den_gapPow_le hJ γ, (gapPow γ J).pos, γ.pos]

/-- Proof of Corollary 11.17: the number `γ^(2J) - v_J^(2J)` is positive, so at least the inverse of its denominator
`δ`; hence `log(γ/v_J) ≥ 1 / (2J γ^(2J) δ)`. -/
theorem inv_den_le_log (hJ : 1 ≤ J) {γ : ℚ} (h : decodingRatio J < γ) :
    1 / (2 * J * (γ : ℝ) ^ (2 * J) * (gapPow γ J).den) ≤ log (γ / decodingRatio J) := by
  have hv := vJ_pos hJ
  have hγ : (0 : ℝ) < γ := hv.trans h
  have hδ : (0 : ℝ) < (gapPow γ J).den := by exact_mod_cast (gapPow γ J).pos
  have gap_pos : (0 : ℝ) < gapPow γ J := by
    rw [cast_gapPow hJ]; exact sub_pos.2 (pow_lt_pow_left₀ h hv.le (by omega))
  have inv_le_gap : 1 / ((gapPow γ J).den : ℝ) ≤ gapPow γ J := by
    have num_pos : 1 ≤ (gapPow γ J).num := Rat.num_pos.2 (by exact_mod_cast gap_pos)
    conv_rhs => rw [Rat.cast_def]
    gcongr
    exact_mod_cast num_pos
  have ratio_le : gapPow γ J / (γ : ℝ) ^ (2 * J) ≤ 2 * J * log (γ / decodingRatio J) := by
    have := one_sub_inv_le_log_of_pos (by positivity : 0 < (γ / decodingRatio J) ^ (2 * J))
    rwa [log_pow, div_pow, inv_div, one_sub_div (by positivity), ← cast_gapPow hJ, Nat.cast_mul, Nat.cast_two] at this
  calc _ = 1 / ((gapPow γ J).den : ℝ) / (γ : ℝ) ^ (2 * J) / (2 * J) := by field
    _ ≤ gapPow γ J / (γ : ℝ) ^ (2 * J) / (2 * J) := by gcongr
    _ ≤ _ := (div_le_iff₀' (by positivity)).2 ratio_le

/-- Proof of Corollary 11.17: `log(γ/v_J) ≥ 2^(-C (J β + J lg 2J))`, with `C = 4`, for `γ` of at most `β` bits. -/
public theorem rpow_le_log_div_vJ (hJ : 1 ≤ J) {γ : ℚ} (h : decodingRatio J < γ) {β : ℕ} (hn : γ.num ≤ 2 ^ β)
    (hd : γ.den ≤ 2 ^ β) : (2 : ℝ) ^ (-(4 * (J * β + J * logb 2 (2 * J))) : ℝ) ≤ log (γ / decodingRatio J) := by
  have hγ : (0 : ℝ) < γ := (vJ_pos hJ).trans h
  have γ_le : (γ : ℝ) ≤ 2 ^ β := by
    have hp : (0 : ℝ) < γ.num := by exact_mod_cast Rat.num_pos.2 (by exact_mod_cast hγ)
    rw [Rat.cast_def]
    exact (div_le_self hp.le (by exact_mod_cast γ.pos)).trans (by exact_mod_cast hn)
  have den_pos : (0 : ℝ) < (gapPow γ J).den := mod_cast (gapPow γ J).pos
  calc _ ≤ 1 / (2 * J * ((2 : ℝ) ^ β) ^ (2 * J) * 2 ^ (2 * J * β + J * logb 2 J : ℝ)) := by logs
    _ ≤ 1 / (2 * J * (γ : ℝ) ^ (2 * J) * (gapPow γ J).den) := by
        gcongr
        exact den_gapPow_le_rpow hJ hd
    _ ≤ _ := inv_den_le_log hJ h

end QL

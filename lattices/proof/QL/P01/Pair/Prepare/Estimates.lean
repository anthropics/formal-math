/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Pair.Prepare.Recover
import QL.LinAlg.Positive.Factor
import QL.Lattice.Reduce.Gram.Size
import QL.P01.Pair.Prepare.Law
import QL.Num.Logs.Basic
import QL.Lattice.Reduce.Gram.Profile

/-! # Bounds for `ϱ_i` and `δ` (Lemma 34.5)

The steps follow the sentences of the printed proof. At the end: the class state of Theorem 34.3 is defined. -/

public section

namespace QL.Pair

open Real

attribute [sign] Input.Data

variable {ι : Type} [Fintype ι] {r ν d : ℕ}

/-- PAPER. Definition 34.4: `Q² = (r + 2d) / 3`. -/
theorem ratio_sq (r d : ℕ) : ratio r d ^ 2 = (r + 2 * d) / 3 := sq_sqrt (by positivity)

/-- `s_* = s Q` -/
theorem radius_eq {sSq : ℚ} (hs : 0 ≤ sSq) : radius r d sSq = √sSq * ratio r d := by
  rw [radius, mul_div_assoc, sqrt_mul (mod_cast hs)]

/-- PAPER. Definition 34.4: `Q² = s_*² / s²`. -/
theorem ratio_sq_eq_div {sSq : ℚ} (hs : 0 < sSq) : ratio r d ^ 2 = radius r d sSq ^ 2 / sSq := by
  rw [radius_eq hs.le, mul_pow, sq_sqrt (Rat.cast_nonneg.2 hs.le), mul_div_cancel_left₀ _ (Rat.cast_ne_zero.2 hs.ne')]

/-- PAPER. After Theorem 34.3: if `a²` is of the order of `log (r (r + d))`, then `ν` can be chosen polynomial in `r`
and `d`. -/
theorem exists_samples (c : ℝ) : ∃ e : ℕ, ∀ (r d : ℕ) (aSq : ℝ), 1 ≤ r → 9 ≤ d → aSq ≤ c * log (r * (r + d)) →
    ∃ ν ≤ (r + d) ^ e, 8 * d * (r + 2 * d) * exp (π * aSq / 32) ≤ ν := by
  refine ⟨2 * ⌈π * c / 32⌉₊ + 4, fun r d aSq hr hd ha => ⟨_, le_rfl, ?_⟩⟩
  have one_le : (1 : ℝ) ≤ r * (r + d) := by norm_cast; nlinarith
  have factor_le : exp (π * aSq / 32) ≤ (r + d : ℝ) ^ (2 * ⌈π * c / 32⌉₊) :=
    calc exp (π * aSq / 32) ≤ exp (⌈π * c / 32⌉₊ * log (r * (r + d))) := by
          have := mul_le_mul_of_nonneg_right (Nat.le_ceil (π * c / 32)) (log_nonneg one_le)
          gcongr
          nlinarith [pi_pos]
      _ = (r * (r + d) : ℝ) ^ ⌈π * c / 32⌉₊ := by rw [exp_nat_mul, exp_log (by positivity)]
      _ ≤ ((r + d) * (r + d) : ℝ) ^ ⌈π * c / 32⌉₊ := by gcongr; simp
      _ = _ := by rw [← sq, ← pow_mul]
  have front_le : 8 * d * (r + 2 * d) ≤ (r + d) ^ 4 :=
    calc 8 * d * (r + 2 * d) ≤ 8 * (r + d) * (2 * (r + d)) := by gcongr <;> omega
      _ = 4 ^ 2 * (r + d) ^ 2 := by ring
      _ ≤ (r + d) ^ 2 * (r + d) ^ 2 := by gcongr; omega
      _ = _ := by ring
  rw [Nat.cast_pow, Nat.cast_add, pow_add, mul_comm]
  exact mul_le_mul factor_le (mod_cast front_le) (by positivity) (by positivity)

variable {D : Input ι r} {RM : ℝ} {aSq R₁Sq : ℚ}

namespace Input

/-! ## Consequences of (Smoothing) and (Samples) -/

namespace Data

variable (h : D.Data RM d ν aSq R₁Sq)
include h

@[sign] theorem R₁_pos : 0 < R₁Sq := by
  have first_pos : 0 < gsSq (gramOn D.S.bilin D.v) ⟨0, h.one_le⟩ := gsSq_pos (h.posDef.isInner.posDef h.frame.indep) _
  exact first_pos.trans_le (h.frame.gsSq_le h.posDef _)

/-- `s² = a² R₁²` is positive. -/
theorem sSq_pos : 0 < aSq * R₁Sq := mul_pos h.a_pos h.R₁_pos

private theorem four_le_root : 4 ≤ √(r + 2 * d : ℝ) := le_sqrt_of_sq_le (by num [h.nine_le])

@[sign] theorem one_le_ratio : 1 ≤ ratio r d := one_le_sqrt.2 (by num [h.nine_le])

/-- (Samples) without the exponential factor. -/
theorem mul_le_number : 8 * d * (r + 2 * d) ≤ ν := by
  have one_le_factor : 1 ≤ exp (π * aSq / 32) := one_le_exp (by num [h.a_pos])
  exact_mod_cast (le_mul_of_one_le_right (by positivity) one_le_factor).trans h.number

theorem four_mul_le_number : 4 * r * d ≤ ν := le_trans (by nlinarith) h.mul_le_number

/-- (Smoothing) without the logarithm. -/
private theorem le_exp : 13 * r * √(r + 2 * d : ℝ) ≤ exp (15 / 64 * (π * aSq)) :=
  (le_exp_log _).trans (exp_le_exp.2 (by linarith [h.width]))

/-- Proof of 34.5, first sentence: `π a² ≥ (64/15) log (13 √19) > 17`. -/
private theorem seventeen_lt : 17 < π * aSq :=
  calc (17 : ℝ) < 64 / 15 * log (13 * 1 * √19) := by interval
    _ ≤ 64 / 15 * log (13 * r * √(r + 2 * d)) := by gcongr <;> num [h.one_le, h.nine_le]
    _ ≤ π * aSq := h.width

/-- Proof of 34.5, first sentence: `π a² > 17` gives `a ≥ 2`. -/
private theorem four_le : (4 : ℝ) ≤ aSq :=
  le_of_mul_le_mul_left (by linarith [h.seventeen_lt, pi_lt_four]) pi_pos

/-- Proof of 34.5, first sentence: `e^(-π a²) ≤ 1/(24 r)`. -/
private theorem exp_neg_le : exp (-π * aSq) ≤ 1 / (24 * r) := by logs [h.four_le_root, h.le_exp, h.seventeen_lt]

/-- Proof of 34.5, fifth sentence: `e^(-π a²/4) = e^(-15 π a²/64) e^(-π a²/64) ≤ e^(-π a²/64)/(13 r (r + 2d)^(1/2))`. -/
private theorem exp_quarter_le : exp (-π * aSq / 4) ≤ exp (-π * aSq / 64) / (13 * r * √(r + 2 * d : ℝ)) := by
  calc exp (-π * aSq / 4) = exp (-(15 / 64 * (π * aSq))) * exp (-π * aSq / 64) := by rw [← exp_add]; ring_nf
    _ ≤ exp (-π * aSq / 64) / (13 * r * √(r + 2 * d)) := by logs [h.le_exp]

/-- Proof of 34.5, last sentence: `(1 + 2.01 e^(-π a²/4))^r ≤ 1 + 0.16 e^(-π a²/64) (r + 2d)^(-1/2)`. -/
private theorem one_add_pow_le :
    (1 + 2.01 * exp (-π * aSq / 4)) ^ r ≤ 1 + 0.16 * exp (-π * aSq / 64) / √(r + 2 * d : ℝ) := by
  have mul_le : r * exp (-π * aSq / 4) ≤ exp (-π * aSq / 64) / (13 * √(r + 2 * d)) := by logs [h.exp_quarter_le]
  have small : r * exp (-π * aSq / 4) ≤ 1 / 60 := by logs [h.four_le_root, h.seventeen_lt]
  set x := exp (-π * aSq / 4)
  calc (1 + 2.01 * x) ^ r ≤ exp (r * (2.01 * x)) := Real.one_add_pow_le_exp (by num) r
    _ ≤ 1 + r * (2.01 * x) + (r * (2.01 * x)) ^ 2 := exp_le_quadratic (by positivity) (by linarith)
    _ ≤ 1 + 0.16 * 13 * (r * x) := by nlinarith [show 0 ≤ r * x by positivity]
    _ ≤ 1 + 0.16 * 13 * (exp (-π * aSq / 64) / (13 * √(r + 2 * d))) := by gcongr
    _ = 1 + 0.16 * exp (-π * aSq / 64) / √(r + 2 * d) := by ring

end Data

/-! ## The bases `(e_i)`, `(e'_i)` and the numbers `ϱ_i`, `δ` -/

@[sign] theorem rho_pos (D : Input ι r) (sSq : ℚ) (i : Fin r) : 0 < D.rho sSq i := exp_pos _

/-- `ϱ_i = e^(-π τ²)` for `τ² = s² ‖ẽ'_i‖²`. -/
theorem rho_eq (D : Input ι r) (sSq : ℚ) (i : Fin r) :
    D.rho sSq i = exp (-π * (sSq * (quad D.S (D.S.bilin.gramSchmidt D.e' i) : ℚ))) := by
  rw [rho, Rat.cast_mul, mul_comm (sSq : ℝ)]

namespace Data

variable (h : D.Data RM d ν aSq R₁Sq)
include h

theorem rho_le_one (i : Fin r) : D.rho (aSq * R₁Sq) i ≤ 1 := by
  have exponent_nonneg := mul_nonneg (h.posDef.quad_nonneg (D.S.bilin.gramSchmidt D.e' i)) h.sSq_pos.le
  rw [rho, exp_le_one_iff, neg_mul, neg_nonpos]
  positivity

@[sign] theorem varpi_pos (i : Fin r) : 0 < D.varpi (aSq * R₁Sq) i := mul_pos (mod_cast h.sSq_pos) (D.rho_pos _ i)

/-- Proof of 34.5, second sentence: `‖ẽ_i‖ ≤ R₁`. -/
theorem gsSq_le (i : Fin r) : gsSq (gramOn D.S.bilin D.e) i ≤ R₁Sq := h.isShortBasis_e.frame.gsSq_le h.posDef i

/-- Proof of 34.5, second sentence: `‖ẽ'_i‖ ≤ R_M`. -/
theorem len_gs_le (i : Fin r) : len D.S (D.S.bilin.gramSchmidt D.e' i) ≤ RM :=
  sqrt_le_iff.2 ⟨h.RM_nonneg, h.isShortBasis_e'.frame.short i⟩

/-- Proof of 34.5, third sentence: `‖e_i‖² ≤ (r + 3) R₁² / 4 ≤ s_*²`, as `(e_i)` is size-reduced. -/
private theorem len_e_le (i : Fin r) : len D.S (D.e i) ≤ radius r d (aSq * R₁Sq) := by
  obtain ⟨basis, reduced, -⟩ := h.isShortBasis_e
  have posDef := h.posDef.isInner.posDef basis.indep
  have four_le : 4 ≤ aSq := mod_cast h.four_le
  have quad_le : quad D.S (D.e i) ≤ aSq * R₁Sq * (r + 2 * d) / 3 :=
    calc quad D.S (D.e i) ≤ gsSq (gramOn D.S.bilin D.e) i + 1 / 4 * ∑ k ∈ Finset.Iio i, gsSq (gramOn D.S.bilin D.e) k :=
          reduced.diag_le posDef i
      _ ≤ (i + 1 + 3) / 4 * R₁Sq := add_quarter_sum_le fun _ _ => h.gsSq_le _
      _ ≤ (r + 3) / 4 * R₁Sq := by gcongr; num
      _ ≤ 4 * ((r + 2 * d) / 3) * R₁Sq := by gcongr ?_ * _; num [h.nine_le]
      _ ≤ aSq * ((r + 2 * d) / 3) * R₁Sq := by gcongr
      _ = aSq * R₁Sq * (r + 2 * d) / 3 := by ring
  exact sqrt_le_sqrt (mod_cast quad_le)

/-- Proof of 34.5, fourth sentence: `s ‖ẽ'_i‖ ≤ a R₁ R_M ≤ a/8`; hence `ϱ_i ≥ e^(-π a²/64)`. -/
private theorem le_rho (i : Fin r) : exp (-π * aSq / 64) ≤ D.rho (aSq * R₁Sq) i := by
  have mul_len_le : √(aSq * R₁Sq : ℚ) * len D.S (D.S.bilin.gramSchmidt D.e' i) ≤ √aSq / 8 :=
    calc √(aSq * R₁Sq : ℚ) * len D.S (D.S.bilin.gramSchmidt D.e' i) ≤ √aSq * √R₁Sq * RM := by
          rw [Rat.cast_mul, sqrt_mul (mod_cast h.a_pos.le)]
          gcongr
          exact h.len_gs_le i
      _ ≤ √aSq / 8 := by logs [h.modulus]
  rw [rho_eq, exp_le_exp, mul_div_assoc]
  refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.2 pi_pos.le)
  calc ((aSq * R₁Sq : ℚ) * (quad D.S (D.S.bilin.gramSchmidt D.e' i) : ℚ) : ℝ)
      = (√(aSq * R₁Sq : ℚ) * len D.S (D.S.bilin.gramSchmidt D.e' i)) ^ 2 := by
        rw [mul_pow, sq_sqrt (mod_cast h.sSq_pos.le), sq_sqrt (mod_cast h.posDef.quad_nonneg _)]
    _ ≤ (√aSq / 8) ^ 2 := by gcongr
    _ = aSq / 64 := by rw [div_pow, sq_sqrt (mod_cast h.a_pos.le)]; norm_num

/-- Proof of 34.5, fourth sentence: `ν ϱ_i² ≥ 8 d (r + 2d) = 24 d Q²`. -/
private theorem le_mul_rho_sq (i : Fin r) : 24 * d * ratio r d ^ 2 ≤ ν * D.rho (aSq * R₁Sq) i ^ 2 :=
  calc 24 * d * ratio r d ^ 2 = 8 * d * (r + 2 * d) := by rw [ratio_sq]; ring
    _ = 8 * d * (r + 2 * d) * exp (π * aSq / 32) * exp (-π * aSq / 64) ^ 2 := by
        rw [mul_assoc _ (exp _), sq, ← exp_add, ← exp_add, show π * aSq / 32 + (_ + _) = (0 : ℝ) by ring, exp_zero,
          mul_one]
    _ ≤ ν * D.rho (aSq * R₁Sq) i ^ 2 := by
        gcongr ?_ * ?_ ^ 2
        exacts [h.number, h.le_rho i]

variable [DecidableEq ι]

/-- Proof of 34.5, fifth and last sentence: `1 + δ ≤ (1 + 2.01 e^(-π a²/4))^r`, by Lemma A.6(a) for the width
`s/2 ≥ R₁`; hence `δ ≤ 0.16 e^(-π a²/64) (r + 2d)^(-1/2) ≤ 0.093 ϱ_i/Q`. -/
private theorem delta_le (i : Fin r) : D.delta (aSq * R₁Sq) ≤ 0.093 * D.rho (aSq * R₁Sq) i / ratio r d := by
  have := h.latL
  have one_add_le : 1 + D.delta (aSq * R₁Sq) ≤ (1 + 2.01 * exp (-π * aSq / 4)) ^ r :=
    one_add_dualMass_le h.posDef h.isBasis_e h.four_le h.R₁_pos h.gsSq_le
  calc D.delta (aSq * R₁Sq) ≤ 0.16 * exp (-π * aSq / 64) / √(r + 2 * d) :=
        le_of_add_le_add_left (one_add_le.trans h.one_add_pow_le)
    _ ≤ 0.093 * exp (-π * aSq / 64) / ratio r d := by logs [ratio]
    _ ≤ 0.093 * D.rho (aSq * R₁Sq) i / ratio r d := by
        gcongr
        exact h.le_rho i

omit h in
/-- PAPER. Lemma 34.5, with (34.1), in the situation of Theorem 34.3. -/
theorem estimates (h : D.Data RM d ν aSq R₁Sq) : D.Estimates d ν aSq R₁Sq where
  two_le := le_sqrt_of_sq_le (by linarith [h.four_le])
  exp_le := h.exp_neg_le
  spans := by
    rw [eq_top_iff, ← h.isBasis_e.indep.span_eq_top_of_card_eq_finrank' (by simp [h.frame.card])]
    exact Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨h.isBasis_e.mem i, h.len_e_le i⟩)
  le_rho := h.le_rho
  le_mul_rho_sq := h.le_mul_rho_sq
  delta_le := h.delta_le
  le_half i := by logs [h.rho_le_one i, h.one_le_ratio]

omit [DecidableEq ι] in
/-- Proof of 34.3, first sentence: the class state is defined, by Lemma 34.5 and (Samples). -/
theorem classData : ClassData D.L D.S √(aSq * R₁Sq : ℚ) (radius r d (aSq * R₁Sq)) r ν := by
  classical
  have s_pos : 0 < √(aSq * R₁Sq : ℚ) := sqrt_pos.2 (mod_cast h.sSq_pos)
  have radius_pos : 0 < radius r d (aSq * R₁Sq) :=
    radius_eq h.sSq_pos.le ▸ mul_pos s_pos (one_pos.trans_le h.one_le_ratio)
  have rank_le : r ≤ ν := le_trans (by nlinarith [h.nine_le]) h.four_mul_le_number
  exact ⟨h.posDef, h.latL, h.frame.card, rank_le, s_pos, radius_pos, h.estimates.spans⟩

end Data

end Input

end QL.Pair

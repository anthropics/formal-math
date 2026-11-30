/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Degree.Laws
import QL.Lattice.Euclid.Minkowski
import QL.Num.Logs.Basic

/-! # A variant of Minkowski's first theorem (Fact 25.16) -/

public section

namespace QL.HermitianLattice

open NumberField Module

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] {ι : Type} [Fintype ι]

private theorem two_mul_log_intCovol :
    2 * Real.log (intCovol E) = Real.log |(discr E : ℝ)| - finrank ℚ E * Real.log (finrank ℚ E) := by
  logs [intCovol, (abs_pos.2 (mod_cast discr_ne_zero E) : (0 : ℝ) < |(discr E : ℝ)|), finrank_pos (R := ℚ) (M := E)]

/-- Minkowski's first theorem for the Euclidean lattice of a module `W ≠ 0`. -/
private theorem exists_short (h : Metric E ι 𝕜) {W : Submodule (𝓞 E) (ι → E)} (hW : W.FG) (hr : 1 ≤ QL.moduleRank W) :
    ∃ x ∈ W, x ≠ 0 ∧ Real.log (mean fun v => h.squaredNormAt v x) ≤
      Real.log (QL.moduleRank W) + Real.log |(discr E : ℝ)| / finrank ℚ E - 2 * h.submoduleSlope W := by
  have degree_ne : 0 < finrank ℚ E := finrank_pos
  have degree_pos : (0 : ℝ) < finrank ℚ E := mod_cast degree_ne
  have rk_pos : (0 : ℝ) < QL.moduleRank W := mod_cast hr
  have lattice : Euclid.IsDiscreteLattice (h.euclid W) := h.realizes_emb.isLat hW
  have rank_pos : 0 < latticeRank (h.euclid W) := h.rk_euclid ▸ mul_pos hr finrank_pos
  obtain ⟨_, ⟨x, hx, rfl⟩, ne, shortest⟩ := Euclid.exists_shortest lattice (lattice.rk_eq_zero_iff.not.1 rank_pos.ne')
  have short : (‖h.emb x‖ ^ 2 / latticeRank (h.euclid W)) ^ latticeRank (h.euclid W) ≤ h.covol W ^ 2 := by
    rw [Metric.covol, ← lattice.nd_pow, pow_right_comm]
    gcongr
    rw [div_le_iff₀' (mod_cast rank_pos), ← Real.sq_sqrt (Nat.cast_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (shortest.trans_le (Euclid.lam_one_le_sqrt_mul_nd lattice)) 2
  have norm_sq : ‖h.emb x‖ ^ 2 = mean fun v => h.squaredNormAt v x := by
    rw [← real_inner_self_eq_norm_sq, h.inner_emb]
    rfl
  rw [Metric.rk_euclid] at short
  have log_short := Real.log_le_log (by positivity) short
  rw [h.covol_eq hW, Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_exp, Real.log_div (by positivity) (by positivity), Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), norm_sq, Nat.cast_ofNat, mul_add, mul_left_comm,
    two_mul_log_intCovol] at log_short
  refine ⟨x, hx, fun e => ne (by simp [e]), le_of_mul_le_mul_left ?_ (mul_pos rk_pos degree_pos)⟩
  rw [Metric.submoduleSlope]
  field_simp
  linarith

theorem muMax_of_rk_zero {M : HermitianLattice E ι 𝕜} (h : M.rank = 0) : M.muMax = ⊥ := by
  rw [muMax, Degree.muMax, Sat.eq_bot_iff.2 (moduleRank_eq_zero_iff.1 h : (⊤ : M.Saturated).1 = ⊥),
    Degree.muMaxOn_self]

/-- The maximal slope of a nonzero lattice is attained. -/
theorem exists_muMax_eq_mu (M : HermitianLattice E ι 𝕜) (hr : 1 ≤ M.rank) :
    ∃ W : M.Saturated, 1 ≤ QL.moduleRank W.1 ∧ M.muMax = M.metric.submoduleSlope W.1 := by
  have bot_lt_top : (⊥ : M.Saturated) < ⊤ := bot_lt_iff_ne_bot.2 fun e => by
    have := M.degree_rk_top
    rw [e, M.degree.rk_bot] at this
    omega
  obtain ⟨W, hW, -, muMax_eq⟩ := M.degree.exists_muMaxOn_eq bot_lt_top
  exact ⟨W, (Nat.zero_le _).trans_lt (M.degree.rk_strictMono hW), muMax_eq.trans (congrArg _ (M.degree_slope_bot W))⟩

/-- Minkowski's theorem for a vector: the mean of the logarithms of its norms is small. -/
theorem exists_vec_ge (M : HermitianLattice E ι 𝕜) (hr : 1 ≤ M.rank) : ∃ x ∈ M.carrierModule, x ≠ 0 ∧ M.muMax ≤
    (-(mean fun v => Real.log (M.metric.normAt v x)) + Real.log M.rank / 2 +
      Real.log |(discr E : ℝ)| / (2 * finrank ℚ E) : ℝ) := by
  obtain ⟨W, rk_pos, muMax_eq⟩ := M.exists_muMax_eq_mu hr
  obtain ⟨x, hx, ne, short⟩ := exists_short M.metric (M.fg_of_le W.2.le) rk_pos
  refine ⟨x, W.2.le hx, ne, muMax_eq.trans_le ?_⟩
  have concave := mean_log_le fun v => M.metric.squaredNormAt_pos v ne
  have log_sq : (mean fun v => Real.log (M.metric.squaredNormAt v x)) =
      2 * mean fun v => Real.log (M.metric.normAt v x) := by
    simp only [← mean_mul_left, ← Metric.normAt_sq, Real.log_pow, Nat.cast_ofNat]
  have rk_le : Real.log (QL.moduleRank W.1) ≤ Real.log M.rank :=
    Real.log_le_log (mod_cast rk_pos) (mod_cast moduleRank_mono W.2.le)
  rw [EReal.coe_le_coe_iff, mul_comm 2, ← div_div]
  linarith

/-- PAPER. Fact 25.16. -/
theorem exists_line_ge {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) (hr : 1 ≤ M.rank) :
    ∃ Y : M.Saturated, QL.moduleRank Y.1 = 1 ∧
    M.muMax - (Real.log M.rank / 2 + Real.log |(discr E : ℝ)| / (2 * finrank ℚ E) : ℝ) ≤ M.metric.degree Y.1 := by
  obtain ⟨x, hx, h0, h⟩ := M.exists_vec_ge hr
  refine ⟨M.line x, M.rk_line (Submodule.subset_span hx) h0, EReal.sub_le_of_le_add (h.trans ?_)⟩
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [M.neg_mean_log_le_deg_line hx h0]

end QL.HermitianLattice

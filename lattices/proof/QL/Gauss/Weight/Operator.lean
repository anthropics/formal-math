/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Operator.Order
public import QL.Analysis.Operator.Spectral
public import QL.Gauss.Weight.Basic
public import QLStatement.Base.Lattice.Gauss.Operator
import QL.Analysis.Operator.DetTrace

/-! # The Gaussian weight `rhoOp T` whose squared width is a positive operator -/

public section

namespace QL

open Real Operator

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {T T' : Op F} {s : ℝ}

@[sign] theorem rhoOp_pos (T : Op F) (x : F) : 0 < rhoOp T x := exp_pos _

@[fun_prop] theorem continuous_rhoOp (T : Op F) : Continuous (rhoOp T) := by
  unfold rhoOp
  fun_prop

variable [FiniteDimensional ℝ F]

/-- At a point `T y` no inverse is needed. -/
theorem rhoOp_apply (hT : IsPositiveDefinite T) (y : F) : rhoOp T (T y) = exp (-π * qf T y) := by
  rw [rhoOp, qf_eq, hT.inv_apply, real_inner_comm, qf_eq]

theorem rhoOp_sqrt (hT : IsPositiveDefinite T) (x : F) : rhoOp T (CFC.sqrt T x) = gaussianWeight 1 x := by
  rw [rhoOp, ← qf_conj, ← conjSqrt, hT.conjSqrt_inv, qf_one, gaussianWeight, one_pow, div_one]

theorem rhoOp_le_one (hT : IsPositiveDefinite T) (x : F) : rhoOp T x ≤ 1 :=
  exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 pi_pos.le) (hT.inv.qf_nonneg x))

/-- GUARD. `ρ_s = ρ_{s²I}`. -/
theorem rhoOp_smul_one (hs : s ≠ 0) (x : F) : rhoOp (s ^ 2 • (1 : Op F)) x = gaussianWeight s x := by
  rw [rhoOp, gaussianWeight, inv_smul_one (pow_ne_zero 2 hs), qf_smul, qf_one, inv_mul_eq_div]

theorem rhoOp_mono (hT : IsPositiveDefinite T) (le : T ≤ T') (x : F) : rhoOp T x ≤ rhoOp T' x :=
  exp_le_exp.2 (mul_le_mul_of_nonpos_left (qf_mono (hT.inv_anti le) x) (neg_nonpos.2 pi_pos.le))

end QL

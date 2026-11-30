/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Lemmas.One
public import QL.P03.Finite.Versions
public import QL.P03.Quotient.Frame
import QL.Num.Logs.Basic

/-! # Paper 3, Definition 11.5: advice strings, and the bounds of Lemma 11.6 -/

public section

namespace QL.P03

open P02 Matrix Real Alg

variable {n p : ℕ}

/-- The bound for the runs of `𝒟` in Lemma 11.6, polynomial in `n` and `1/δ`. -/
@[expose] def decodeRuns (n : ℕ) (δ : ℚ) : ℕ := 10 ^ 30 * (n * ⌈1 / δ⌉₊) ^ 14

/-- The bound `O(n^4.5 δ⁻¹ ℓ^(5/2) log(2ℓ) log(2nℓ))` for the coherent calls in Lemma 11.6. -/
@[expose] noncomputable def decodeCalls (n : ℕ) (δ : ℚ) : ℝ := 10 ^ 13 * decodingCalls n δ

theorem decodeCalls_eq (n : ℕ) (δ : ℚ) : decodeCalls n δ =
    10 ^ 13 * (n ^ (4.5 : ℝ) / δ * ell n δ ^ (5 / 2 : ℝ) * log (2 * ell n δ) * log (2 * n * ell n δ)) := rfl

theorem Range.decodeCalls_nonneg {δ : ℚ} (h : Range n δ) : 0 ≤ decodeCalls n δ := by
  have large := log_two_gt_d9.trans_le h.log_two_le_ell
  have : 0 ≤ log (2 * n * ell n δ) := by logs [h.one_le]
  have : 0 ≤ log (2 * ell n δ) := by logs
  rw [decodeCalls_eq]
  positivity

namespace Str

attribute [fields] encStr

variable {s : Str n p} {D : Grid p n → PMF Bool} {t : Fin s.ψ.k → ℚ}

theorem Good.posDef (h : s.Good D) : (s.ψ.G s.B s.τ2).PosDef := Rep.posDef_G h.data h.bounded.valid

theorem Formed.posDef (h : s.Formed) : (s.ψ.G s.B s.τ2).PosDef := Rep.posDef_G h.data h.valid

private theorem Formed.mid_iff (h : s.Formed) {w} :
    s.ψ.Mid s.B s.τ2 w ↔ 0.45 ≤ s.τ2 * quad s.Γ⁻¹ w ∧ s.τ2 * quad s.Γ⁻¹ w ≤ 0.5 := by
  rw [Rep.Mid, Rep.normSq_zeta h.data h.valid, re_rat, ← Rat.cast_le (K := ℝ), ← Rat.cast_le (K := ℝ) (q := 0.5)]
  norm_num

theorem Check.mid (h : s.Check) (i) : s.ψ.Mid s.B s.τ2 (s.w i) := h.mid_iff.2 (h.midQ i)

/-- A string that passes the check is decoded. -/
theorem Check.wp_decodeFin (h : s.Check) {F τ f} : (s.decodeFin t).wp F τ f =
    ((decode ℚ s.plus.mulVec s.rounds t fun x j => round (x j)).subst s.estimate).wp F τ f := by
  simp [decodeFin, wp_bind, wp_step, h]

theorem Good.check (h : s.Good D) : s.Check := by
  have formed : s.Formed := ⟨h.data, h.range, h.bounded.valid⟩
  refine ⟨formed, h.bounded, fun i => formed.mid_iff.1 ⟨h.system.lower i, h.system.upper i⟩, h.lt,
    (Rep.posSemidef_checkS_sub_iff h.data formed.valid _ (by positivity [h.range.theta_pos])).2 fun x => ?_⟩
  push_cast
  exact h.system.inj x

theorem Check.site (h : s.Check) : Site s.B s.τ2 s.J s.hψ s.ψ := ⟨h.data, h.bounded, h.range.bigJ_spec.1⟩

/-- `r = 1 / 2J` with `J ≥ 1`. -/
theorem Check.rSq_mem (h : s.Check) : 0 < s.rSq ∧ s.rSq ≤ 1 := by logs [rSq, h.site.J]

/-- `ε = θ r / 9` and `ε' = 10^(-5) / (N' + 1)` are in the range of Proposition 11.4, as `θ ≤ 1/9` and `J ≥ 1`. -/
theorem Check.errs (h : s.Check) : Errs s.ε s.ε' := by
  have θ_pos : 0 < s.θ := h.range.theta_pos
  have θ_le : s.θ ≤ 1 / 9 := h.range.theta_le
  exact ⟨by logs [ε, h.site.J], by logs [ε, h.site.J], by logs [ε'], by logs [ε']⟩

theorem Good.fineJ (h : s.Good D) : FineJ s.J s.θ s.rows.length := h.range.fineJ h.lt.le

theorem Good.isAcceptOn (h : s.Good D) : IsAcceptOn (s.ψ.Z s.B s.τ2) (s.f D) :=
  (Rep.frame h.data h.bounded.valid (isAcceptOn_accOf h.data.unit D)).1

end Str

end QL.P03

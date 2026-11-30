/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Gauss.Form.Width
import Mathlib.Analysis.Complex.ExponentialBounds
import QL.Prob.Pmf.Tv
public import QLStatement.Base.Lattice.Gauss.Instance
import QL.LinAlg.Form.Matrix

/-! # Sampling instances (Definition 9.5)

In the given basis `(e_i)` the lattice `L` is `Fin D → ℤ`, forms are their Gram matrices (Convention 9.4), and a
functional, such as the center `c` or an answer `y ∈ L^∨`, is the family of its values at the `e_i`. -/

public section

namespace QL

namespace SamplingInstance

variable (I : SamplingInstance)

theorem eps_eq : (I.eps : ℝ) = 1 / 4 ∨ (I.eps : ℝ) = 1 / 8 := by
  unfold eps
  split_ifs <;> norm_num

theorem le_eps : (1 / 8 : ℝ) ≤ I.eps := by rcases I.eps_eq with h | h <;> norm_num [h]

theorem eps_le : (I.eps : ℝ) ≤ 1 / 4 := by rcases I.eps_eq with h | h <;> norm_num [h]

variable {I}

/-- An event has at most `ε` more probability under the answer than under the discrete Gaussian. -/
theorem Close.pr_le {μ : PMF (Fin I.D → ℤ)} (h : I.Close μ) (A : Set (Fin I.D → ℤ)) : μ.prob A ≤ I.law.prob A + I.eps :=
  (μ.pr_le_add_tv I.law A).trans (add_le_add_right h _)

/-- PAPER. P01 Lemma 19.1 (a), second sentence: `ρ_S(L ∖ 0) ≤ 1/100`. -/
theorem Valid.mass_le (h : I.Valid) : formMass I.SR 0 - 1 ≤ 1 / 100 :=
  widthNorm_mass_int h.posDef_S h.posDef_b I.eps_eq h.trace_le

/-- The answers with `|(y - c)(e_i)|² ≤ log(16 D) S(e_i, e_i)` for all `i` (proof of Corollary 24.8). -/
@[expose] def Typical (I : SamplingInstance) : Set (Fin I.D → ℤ) :=
  {y | ∀ i, (y i - I.cR i) ^ 2 ≤ Real.log (16 * I.D) * I.SR i i}

/-- Proof of Corollary 24.8: by Lemma 19.1 (a), (b) for `x = log 16D`, an answer is typical except with probability at
most `1.03 D e^(-x) < 1/8`. -/
theorem Valid.pr_not_typical_lt (h : I.Valid) : I.law.prob I.Typicalᶜ < 1 / 8 := by
  have tail (i : Fin I.D) : I.law.prob {y | ¬ (y i - I.cR i) ^ 2 ≤ Real.log (16 * I.D) * I.SR i i} ≤
      1.03 * Real.exp (-Real.log (16 * I.D)) := by
    have hD : (1 : ℝ) ≤ I.D := Nat.one_le_cast.2 i.pos
    have hx : 1 ≤ Real.log (16 * I.D) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      linarith [Real.exp_one_lt_d9]
    simpa [law, quad_apply] using widthNorm_tail h.posDef_S h.mass_le I.cR (Pi.single i 1) hx
  calc _ ≤ ∑ i, I.law.prob {y | ¬ (y i - I.cR i) ^ 2 ≤ Real.log (16 * I.D) * I.SR i i} :=
        I.law.pr_le_sum_of_subset fun y hy => not_forall.1 hy
    _ ≤ 1.03 * I.D * Real.exp (-Real.log (16 * I.D)) := (Finset.sum_le_sum fun i _ => tail i).trans_eq (by simp; ring)
    _ < 1 / 8 := by
      rcases I.D.eq_zero_or_pos with zero | pos
      · simp [zero]
      · rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
        norm_num

/-- The discrete Gaussian conditioned on the typical answers is within `ε` of it (proof of Corollary 24.8). -/
theorem Valid.exists_close_typical (h : I.Valid) : ∃ μ, I.Close μ ∧ μ.support ⊆ I.Typical := by
  have hlt := h.pr_not_typical_lt
  have hne : ∃ a ∈ I.Typical, a ∈ I.law.support := by
    by_contra! hc
    have := I.law.pr_le_tsum (A := I.Typical) summable_zero (fun _ => le_rfl) fun a ha => by
      simp [PMF.real, (I.law.apply_eq_zero_iff a).2 (hc a ha)]
    rw [tsum_zero] at this
    linarith [I.law.pr_add_pr_compl I.Typical]
  exact ⟨I.law.filter _ hne, (I.law.tv_filter hne).trans (hlt.le.trans I.le_eps), by simp⟩

end SamplingInstance

end QL

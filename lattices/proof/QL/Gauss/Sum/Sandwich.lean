/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Sum.Basic

/-! # Discrete Gaussians whose exponents lie between two multiples of one squared norm -/

public section

namespace QL

open Real

variable {α : Type*} {p q q' : α → ℝ} {n : ℕ} {a s : ℝ}

/-- Two laws whose exponents lie between `p` and `r` have the weights `exp (-π r) / gaussianSum p` in common. -/
theorem tv_gaussianLaw_le_of_between [Nonempty α] {r : α → ℝ} (hp : GaussSummable p)
    (hq : ∀ x, q x ∈ Set.Icc (p x) (r x)) (hq' : ∀ x, q' x ∈ Set.Icc (p x) (r x)) :
    (gaussianLaw q).totalVariation (gaussianLaw q') ≤ 1 - gaussianSum r / gaussianSum p := by
  have common {q : α → ℝ} (hq : ∀ x, q x ∈ Set.Icc (p x) (r x)) (x) :
      exp (-π * r x) / gaussianSum p ≤ (gaussianLaw q).real x := by
    have sum_q := hp.of_le fun x => (hq x).1
    rw [gaussianLaw_real sum_q]
    exact div_le_div₀ (exp_pos _).le (exp_le_exp.2 (by nlinarith [(hq x).2, pi_pos]))
      (gaussianSum_pos sum_q) (gaussianSum_anti hp fun x => (hq x).1)
  have sum_r := hp.of_le fun x => (hq x).1.trans (hq x).2
  exact PMF.tv_le_of_hasSum ((gaussianLaw q).hasSum_real.sub (sum_r.hasSum.div_const (gaussianSum p)))
    (fun x => sub_nonneg.2 (common hq x)) fun x => by linarith [common hq' x]

/-- Jensen's inequality for the difference of two exponents. -/
theorem mul_ex_sub_le_log [Nonempty α] (hq : GaussSummable q) (hq' : GaussSummable q')
    (finite : (gaussianLaw q).HasEx fun x => q x - q' x) :
    π * (gaussianLaw q).expectation (fun x => q x - q' x) ≤ log (gaussianSum q' / gaussianSum q) := by
  have moment := hasSum_gaussianLaw_mul_exp hq hq'
  rw [le_log_iff_exp_le (div_pos (gaussianSum_pos hq') (gaussianSum_pos hq)), ← PMF.ex_const_mul]
  exact (PMF.exp_ex_le (finite.bdd_mul (.const π)) moment.summable).trans_eq moment.tsum_eq

/-- `p` behaves as the squared norm on a lattice of rank `n`: the mass for the width `s` grows at most like `s ^ n`. -/
structure GaussScales (p : α → ℝ) (n : ℕ) : Prop where
  nonneg (x) : 0 ≤ p x
  summable {s : ℝ} : 0 < s → GaussSummable fun x => p x / s ^ 2
  mass_mul_le {s a : ℝ} : 0 < s → 1 ≤ a →
    gaussianSum (fun x => p x / (a * s) ^ 2) ≤ a ^ n * gaussianSum fun x => p x / s ^ 2

end QL

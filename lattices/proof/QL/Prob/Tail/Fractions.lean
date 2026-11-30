/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.TwoSteps
import QL.Prob.Tail.Hoeffding
import QL.Comb.List.Basic
import QL.Comb.List.Count

/-! # Fractions of successes and majorities among independent samples -/

public section

open Real Finset

namespace PMF

variable {t δ : ℝ} {m : ℕ}

/-! ## Estimates of probabilities -/

/-- The fraction of the outcomes `true` among `m` samples is near to the probability. -/
theorem pr_samples_fraction_far (μ : PMF Bool) (m : ℕ) (ht : 0 ≤ t) :
    (μ.samples m).prob {l | t ≤ |l.count true / m - μ.prob {true}|} ≤ 2 * exp (-2 * t ^ 2 * m) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · exact (pr_le_one ..).trans (by simp)
  have : NeZero m := ⟨hm.ne'⟩
  have hoeffding := pr_pi_le_abs_fraction (fun _ : Fin m => μ) (A := fun _ => {true}) (fun _ => rfl) ht
  rw [samples, pr_map]
  simpa [List.count, List.countP_ofFn] using hoeffding

/-- Several probabilities are estimated, each from a group of `m` samples: an event that occurs only if some fraction
deviates. -/
theorem pr_le_of_fractions {Ω ι : Type} {P : PMF Ω} {s : Finset ι} {group : ι → Ω → List Bool} {β : ι → PMF Bool}
    (law : ∀ i ∈ s, P.map (group i) = (β i).samples m) (ht : 0 ≤ t) {A : Set Ω}
    (h : ∀ ω, (∀ i ∈ s, |(group i ω).count true / m - (β i).prob {true}| < t) → ω ∉ A) :
    P.prob A ≤ #s * (2 * exp (-2 * t ^ 2 * m)) := by
  have one (i) (hi : i ∈ s) := (pr_map ..).symm.trans_le (law i hi ▸ (β i).pr_samples_fraction_far m ht)
  refine (pr_mono _ fun ω hω => ?_).trans (pr_exists_le _ s one)
  by_contra! near
  exact h ω (by simpa using near) hω

/-! ## Majorities -/

/-- Events that fail with probability at most `1/2 - δ` occur for more than half of the samples. -/
theorem pr_pi_minority {α ι : Type*} [Fintype ι] (μ : ι → PMF α) {q : ι → α → Prop} [∀ i a, Decidable (q i a)]
    (hδ : 0 ≤ δ) (h : ∀ i, (μ i).prob {a | ¬q i a} ≤ 1 / 2 - δ) :
    (pi μ).prob {x | 2 * #{i | q i (x i)} ≤ Fintype.card ι} ≤ exp (-2 * δ ^ 2 * Fintype.card ι) := by
  have hoeffding := pr_pi_card_le μ (fun i => {a | q i a}) (t := δ * Fintype.card ι) (by positivity)
  have means : Fintype.card ι * (1 / 2 + δ) ≤ ∑ i, (μ i).prob {a | q i a} := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun i _ => by linarith [((μ i).pr_compl {a | q i a}).symm.trans_le (h i)]
  refine (pr_mono _ fun x few => ?_).trans (hoeffding.trans_eq ?_)
  · have : (2 * #{i | q i (x i)} : ℝ) ≤ Fintype.card ι := mod_cast few
    simp only [Set.mem_ofPred_eq]
    linarith
  · simp [mul_pow, sq (Fintype.card ι : ℝ), neg_div, mul_div_assoc, mul_assoc]

end PMF

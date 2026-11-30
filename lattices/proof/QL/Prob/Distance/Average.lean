/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Distance.Rules
public import QL.Prob.Pmf.FoldlM

/-! # Distances on average over common data; pools of samples -/

public section

namespace PMF

/-- From the same data `ξ`, any number of samples. -/
theorem ex_tv_samples_le {Ξ α : Type} (μ : PMF Ξ) (t : Ξ → PMF α) (ν : PMF α) (N : ℕ) :
    (μ.expectation fun ξ => ((t ξ).samples N).totalVariation (ν.samples N)) ≤
      N * μ.expectation fun ξ => (t ξ).totalVariation ν :=
  (ex_le_ex fun _ _ => tv_samples_le le_rfl N).trans_eq (ex_const_mul ..)

/-- From the same data `ξ`, samples from several distributions. -/
theorem ex_tv_pi_le {Ξ α ι : Type} [Fintype ι] (μ : PMF Ξ) (t : Ξ → ι → PMF α) {ν : ι → PMF α}
    {e : ℝ} (h : ∀ j, (μ.expectation fun ξ => (t ξ j).totalVariation (ν j)) ≤ e) :
    (μ.expectation fun ξ => (pi (t ξ)).totalVariation (pi ν)) ≤ Fintype.card ι * e :=
  calc _ ≤ μ.expectation fun ξ => ∑ j, (t ξ j).totalVariation (ν j) := ex_le_ex fun _ _ => tv_pi_le ..
    _ = ∑ j, μ.expectation fun ξ => (t ξ j).totalVariation (ν j) := HasEx.ex_sum
    _ ≤ _ := (Finset.sum_le_sum fun j _ => h j).trans_eq (by simp)

/-- The triangle inequality, on average over the data `ξ`. -/
theorem ex_tv_le_add {Ξ α : Type} (μ : PMF Ξ) (t : Ξ → PMF α) (ν ν' : PMF α) :
    (μ.expectation fun ξ => (t ξ).totalVariation ν') ≤ (μ.expectation fun ξ => (t ξ).totalVariation ν) +
      ν.totalVariation ν' :=
  ex_le_ex_add fun _ _ => tv_triangle ..

/-- `N` independent samples from each `ν x`. -/
noncomputable abbrev pool {X A : Type} [Fintype X] (N : ℕ) (ν : X → PMF A) : PMF (X → List A) :=
  .pi fun x => (ν x).samples N

theorem tv_pool_le {X A : Type} [Fintype X] {μ ν : X → PMF A} {η : ℝ} (h : ∀ x, (μ x).totalVariation (ν x) ≤ η)
    (N : ℕ) : (pool N μ).totalVariation (.pool N ν) ≤ Fintype.card X * (N * η) :=
  tv_pi_le_card_mul fun x => tv_samples_le (h x) _

end PMF

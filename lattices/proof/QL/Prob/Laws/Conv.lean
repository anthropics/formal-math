/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Distance.Rules

/-! # Sums of independent samples -/

public section

namespace PMF

/-- The law of the sum of `n` independent samples. -/
@[expose] noncomputable def sumOf {M : Type} [AddCommMonoid M] (μ : PMF M) (n : ℕ) : PMF M :=
  (pi fun _ : Fin n => μ).map fun x => ∑ j, x j

variable {M : Type}

/-- The law of the sum of two independent samples. -/
@[expose] noncomputable def conv [Add M] (μ ν : PMF M) : PMF M := μ.bind fun a => ν.map (a + ·)

variable [AddCommMonoid M] (μ ν : PMF M)

theorem conv_comm : μ.conv ν = ν.conv μ :=
  (bind_comm μ ν fun a b => pure (a + b)).trans (by simp only [conv, add_comm]; rfl)

@[simp] theorem sumOf_zero : μ.sumOf 0 = pure 0 := map_const _ 0

theorem sumOf_succ (n : ℕ) : μ.sumOf (n + 1) = μ.conv (μ.sumOf n) := by
  simp only [sumOf, conv, pi_succ, map_bind, map_comp, Function.comp_def, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  rfl

end PMF

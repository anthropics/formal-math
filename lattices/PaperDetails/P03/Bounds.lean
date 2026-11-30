/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Probability.Distributions.Uniform
public import PaperDefs.P03

/-! Paper 3: the bounds in Theorem A. The name `τ2` stands for the rational number `τ²`. -/

@[expose] public section

namespace QL.P03

open QL.Common Real

/-- The bound `C √n ln(2n/δ) / τ` on the norm. -/
noncomputable def normA (C n : ℕ) (τ2 δ : ℚ) : ℝ := C * √n * log (2 * n / δ) / √τ2

/-- The bound `C n⁷ δ⁻¹ ln³(2n/δ)` on the number of coherent calls. -/
noncomputable def callsA (C n : ℕ) (δ : ℚ) : ℕ := ⌊C * n ^ 7 / (δ : ℝ) * log (2 * n / δ) ^ 3⌋₊

/-- `up n τ² δ` lies between the bound on the norm in Theorem A and twice this bound. -/
def Brackets (C : ℕ) (up : ℕ → ℚ → ℚ → ℚ) : Prop := ∀ (n : ℕ) (τ2 δ : ℚ), 1 ≤ n → 0 < τ2 → 0 < δ → δ ≤ 1 →
  (up n τ2 δ : ℝ) ∈ Set.Icc (normA C n τ2 δ) (2 * normA C n τ2 δ)

end QL.P03

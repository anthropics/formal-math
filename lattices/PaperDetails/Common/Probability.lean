/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Probability
public import PaperDetails.Common.Laws

/-! Lists of independent samples, repeated trials, the state of a distribution, uniform numbers. -/

@[expose] public section

namespace PMF

/-- `n` independent samples, as a list. -/
noncomputable def samples {α : Type} (μ : PMF α) (n : ℕ) : PMF (List α) :=
  (pi fun _ : Fin n => μ).map List.ofFn

/-- The first success among `n` independent trials. -/
noncomputable def tries {α : Type} (μ : PMF (Option α)) (n : ℕ) : PMF (Option α) :=
  (μ.samples n).map (·.findSome? id)

end PMF

namespace QL

/-- The vector `∑ μ(z)^(1/2) |z⟩`. -/
noncomputable def Ket.squareRootState {Z : Type} (μ : PMF Z) : Z → ℂ := fun z => (√(μ.real z) : ℝ)

end QL

/-- The uniform distribution on `{0, …, a - 1}` (on `{0}` for `a = 0`). -/
noncomputable def QL.uniformBelow (a : ℕ) : PMF ℕ := (PMF.uniformOfFintype (Fin (a - 1 + 1))).map (↑)

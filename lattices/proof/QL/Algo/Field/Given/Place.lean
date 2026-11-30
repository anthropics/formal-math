/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Field.Given.Ideal
public import QL.Algo.Field.Given.Roots
import QL.Data.Real.Closure
import QL.NumberField.Real.Span
public import QL.Data.Real.Basic

/-! # A basis of `K` over `ℚ` spans `K_ℝ` -/

public section

namespace QL.NumberFields

open NumberField Module Matrix

section One

variable {K : Type} [Field K] [NumberField K]

theorem exists_eq_sum_real {b : Fin (finrank ℚ K) → K} (hb : LinearIndependent ℚ b) (x : RealAlgebra K) :
    ∃ t : Fin (finrank ℚ K) → ℝ, ∑ i, t i • (ι₀ (b i) : RealAlgebra K) = x :=
  have : Nonempty (Fin (finrank ℚ K)) := ⟨⟨0, finrank_pos⟩⟩
  (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (((linearIndependent_emb.2 hb).span_eq_top_of_card_eq_finrank (by simp [finrank_realAlgebra])).ge trivial)

end One

end QL.NumberFields

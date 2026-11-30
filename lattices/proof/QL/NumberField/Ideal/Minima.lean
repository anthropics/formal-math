/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.NumberField.Real.Norm
public import QL.NumberField.Ideal.Basis
import QL.NumberField.Real.Span
import QL.LinAlg.Euclid.GramSchmidtNorm

/-! # Lengths of elements; the first minimum of an ideal -/

public section

namespace QL.NumberFields

open NumberField Module FractionalIdeal Euclid
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} {x : K} {t : ℝ}

local notation "d" => finrank ℚ K

@[sign] theorem canonicalNorm_nonneg (x : K) : 0 ≤ canonicalNorm x := Real.sqrt_nonneg _

theorem canonicalNorm_le_sqrt_mul (h : ∀ v : InfinitePlace K, ‖v.embedding x‖ ≤ t) : canonicalNorm x ≤ √d * t :=
  (norm_emb x).ge.trans
    ((RealAlgebra.norm_le_sup _).trans (mul_le_mul_of_nonneg_left (ciSup_le h) (Real.sqrt_nonneg _)))

@[sign]
theorem firstMinimum_nonneg (I : FractionalIdealOf K) : 0 ≤ firstMinimum I :=
  Real.sInf_nonneg fun _ ⟨x, _, e⟩ => e ▸ canonicalNorm_nonneg x

end QL.NumberFields

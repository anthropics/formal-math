/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.PartThree
public import QL.NumberField.RealSubfield.Integers
import QL.P01.Data.Input.Pseudo
import QL.Lattice.Hermitian.Degree.Laws
import QL.P01.Data.Input.Basic
import QL.P01.Major.Weyl

/-! # The theorems that the trusted objects of Part 3 need -/

public section

namespace QL

instance : Part3.Facts := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

open ModuleLattices in
theorem Part3.isCosineBasis (k : ℕ) : IsCosineBasis (thetaBasis k) := by
  have hz := Complex.isPrimitiveRoot_exp (4 * 2 ^ k) (by positivity)
  obtain ⟨σ, h, -⟩ := existsUnique_hom k hz
  refine ⟨σ, _, hz, fun j => ?_⟩
  rw [thetaBasis_apply]
  split_ifs with e
  exacts [by rw [e, theta_zero, map_one], h _ e]

end QL

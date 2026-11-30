/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import QL.LinAlg.Integer.Basis
public import QL.LinAlg.Matrix.Cast
public import PaperDetails.Common.Linear

/-! # The integer vectors in `ℚ^ι` -/

public section

namespace QL

variable {ι : Type} {y : ι → ℚ}

theorem mem_integerVectors : y ∈ integerVectors ι ↔ ∀ i, ∃ z : ℤ, y i = z := Iff.rfl

theorem mem_integerVectors_iff_ratV : y ∈ integerVectors ι ↔ ∃ z, ratV z = y :=
  Classical.skolem.trans (exists_congr fun _ => funext_iff.symm.trans (eq_comm (a := y)))

theorem ratV_injective {ι : Type*} : Function.Injective (ratV : (ι → ℤ) → ι → ℚ) := castVec_injective Int.cast_injective

theorem ratM_injective {ι κ : Type} : Function.Injective (ratM : Matrix ι κ ℤ → Matrix ι κ ℚ) :=
  Matrix.map_injective Int.cast_injective

theorem ratV_zsmul {ι : Type*} (c : ℤ) (z : ι → ℤ) : ratV (c • z) = (c : ℚ) • ratV z := castVec_smul ..

theorem single_mem_integerVectors [DecidableEq ι] (i : ι) : Pi.single i 1 ∈ integerVectors ι :=
  mem_integerVectors_iff_ratV.2 ⟨Pi.single i 1, castVec_single ..⟩

theorem isBasis_integerVectors [Fintype ι] [DecidableEq ι] :
    IsBasis (fun i => Pi.single i 1) (integerVectors ι) ℚ := by
  refine ⟨Pi.linearIndependent_single_one .., Submodule.ext fun y => ?_⟩
  simp [spannedLattice, mem_span_iff_latticePoint, mem_integerVectors_iff_ratV, latticePoint_apply, funext_iff,
    Pi.single_apply]

instance isLattice_integerVectors [Finite ι] : (integerVectors ι).IsLattice ℚ := by
  classical
  have := Fintype.ofFinite ι
  exact isBasis_integerVectors.isLattice (by simp)

end QL

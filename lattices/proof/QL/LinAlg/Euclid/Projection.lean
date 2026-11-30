/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import QL.Tactic.Small

/-! # Orthogonal projections in a real inner product space -/

public section

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Submodule

variable {S : Set E} {u w : E}

theorem mem_orthogonal_span : w ∈ (span ℝ S)ᗮ ↔ ∀ s ∈ S, ⟪s, w⟫_ℝ = 0 := mem_orthogonalBilin_span (B := innerₗ E)

variable [FiniteDimensional ℝ E]

/-- A subspace that does not contain `W` has a normal vector in `W`. -/
theorem exists_normal {V W : Submodule ℝ E} (h : ¬W ≤ V) :
    ∃ q ∈ (V ⊓ W)ᗮ ⊓ W, q ≠ 0 :=
  exists_mem_ne_zero_of_ne_bot fun e => h fun y hy => (show y ∈ V ⊓ W by
    simpa [e] using (sup_orthogonal_inf_of_hasOrthogonalProjection (inf_le_right (a := V))).ge hy).1

omit [FiniteDimensional ℝ E] in
/-- Against a vector of `K` the projection onto `K` does not matter. -/
theorem inner_starProjection_of_mem {K : Submodule ℝ E} [K.HasOrthogonalProjection] {x : E} (hx : x ∈ K)
    (y : E) : ⟪x, K.starProjection y⟫_ℝ = ⟪x, y⟫_ℝ :=
  K.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨x, hx⟩ y

omit [FiniteDimensional ℝ E] in
theorem starProjection_inner_of_mem {K : Submodule ℝ E} [K.HasOrthogonalProjection] {x : E} (hx : x ∈ K)
    (y : E) : ⟪K.starProjection y, x⟫_ℝ = ⟪y, x⟫_ℝ :=
  K.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨x, hx⟩ y

end Submodule

/-- Parseval's identity for the projection onto `U`. -/
theorem OrthonormalBasis.sum_sq_inner_coe [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {U : Submodule ℝ E}
    (o : OrthonormalBasis ι ℝ U) (x : E) : ∑ i, ⟪x, (o i : E)⟫_ℝ ^ 2 = ‖U.starProjection x‖ ^ 2 := by
  simpa [real_inner_comm] using o.sum_sq_inner_right (U.orthogonalProjectionOnto x)

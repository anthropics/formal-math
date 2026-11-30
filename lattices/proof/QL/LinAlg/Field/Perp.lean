/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Perp
public import QL.Tactic.Small
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # The orthogonal complement `W.perp` for the dot product; row space and kernel -/

public section

open Module Matrix

namespace Submodule

section Ring

variable {R ι κ : Type*} [CommRing R] [Fintype ι] {W W' : Submodule R (ι → R)} {z : ι → R}

theorem mem_perp : z ∈ W.perp ↔ ∀ w ∈ W, w ⬝ᵥ z = 0 := Iff.rfl

theorem mem_perp_span {s : Set (ι → R)} : z ∈ (span R s).perp ↔ ∀ w ∈ s, w ⬝ᵥ z = 0 := mem_orthogonalBilin_span

theorem perp_anti (h : W ≤ W') : W'.perp ≤ W.perp := orthogonalBilin_le h

theorem le_perp_comm : W ≤ W'.perp ↔ W' ≤ W.perp :=
  forall₂_comm.trans (forall₂_congr fun _ _ => forall₂_congr fun _ _ => (dotProduct_comm ..).congr_left)

/-- The kernel of a matrix is the complement of the span of its rows. -/
theorem perp_span_row (A : Matrix κ ι R) : (span R (Set.range A.row)).perp = LinearMap.ker A.mulVecLin :=
  Submodule.ext fun _ => mem_perp_span.trans (Set.forall_mem_range.trans funext_iff.symm)

end Ring

variable {K ι : Type*} [Field K] [Fintype ι] (W : Submodule K (ι → K))

private theorem nondegenerate : LinearMap.BilinForm.Nondegenerate (dotProductBilin K K (m := ι)) :=
  ⟨dotProduct_eq_zero, fun v h => dotProduct_eq_zero v fun w => (dotProduct_comm ..).trans (h w)⟩

theorem perp_perp : W.perp.perp = W :=
  LinearMap.BilinForm.orthogonal_orthogonal nondegenerate (fun _ _ => (dotProduct_comm ..).trans) W

theorem finrank_perp : finrank K W.perp = Fintype.card ι - finrank K W := by
  simpa using! LinearMap.BilinForm.finrank_orthogonal nondegenerate W

theorem card_perp_mul_card : Nat.card W.perp * Nat.card W = Nat.card K ^ Fintype.card ι := by
  rw [natCard_eq_pow_finrank (K := K), natCard_eq_pow_finrank (K := K) (V := W), ← pow_add, W.finrank_perp,
    Nat.sub_add_cancel (by simpa using W.finrank_le)]

variable {W}

theorem perp_le_perp_iff {W' : Submodule K (ι → K)} : W'.perp ≤ W.perp ↔ W ≤ W' := by rw [le_perp_comm, perp_perp]

/-- A vector orthogonal to everything that is orthogonal to `W` lies in `W`. -/
theorem mem_of_forall_mem_perp {x : ι → K} (h : ∀ t ∈ W.perp, t ⬝ᵥ x = 0) : x ∈ W := W.perp_perp.le h

theorem perp_eq_bot_iff : W.perp = ⊥ ↔ W = ⊤ := by
  rw [← le_bot_iff, ← top_le_iff, ← perp_le_perp_iff (W := ⊤),
    show perp ⊤ = ⊥ from LinearMap.BilinForm.orthogonal_top_eq_bot nondegenerate]

theorem exists_mem_perp_ne_zero (hW : W ≠ ⊤) : ∃ t ∈ W.perp, t ≠ 0 :=
  exists_mem_ne_zero_of_ne_bot (mt perp_eq_bot_iff.1 hW)

end Submodule

/-- The row spaces are ordered as the kernels, in the reverse direction. -/
theorem Matrix.ker_le_ker_iff {K ι κ μ : Type*} [Field K] [Fintype ι] {A : Matrix κ ι K} {B : Matrix μ ι K} :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin ↔
      Submodule.span K (Set.range B.row) ≤ Submodule.span K (Set.range A.row) := by
  rw [← Submodule.perp_span_row, ← Submodule.perp_span_row, Submodule.perp_le_perp_iff]

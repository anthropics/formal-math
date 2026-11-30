/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Tensors
public import QL.Tactic.Small

/-! # The span of the values of a bilinear map -/

public section

namespace QL

open Submodule

variable {R S F G H : Type*} [CommRing R] [CommSemiring S] [AddCommMonoid F] [AddCommMonoid G] [AddCommMonoid H]
  [Module R F] [Module R G] [Module R H] [Module S F] [Module S G] [Module S H] {t : F →ₗ[R] G →ₗ[R] H}
  {X X' : Submodule S F} {Y Y' : Submodule S G} {x : F} {y : G}

theorem mem_tensorBy (hx : x ∈ X) (hy : y ∈ Y) : t x y ∈ tensorBy t X Y := subset_span ⟨x, hx, y, hy, rfl⟩

variable [SMul S R] [IsScalarTower S R F] [IsScalarTower S R G] [IsScalarTower S R H]

theorem tensorBy_eq_map₂ : tensorBy t X Y = map₂ (t.restrictScalars₁₂ S S) X Y :=
  (congrArg _ (Set.ext fun _ => by simp [eq_comm])).trans (map₂_eq_span_image2 ..).symm

/-- A linear map sends `X ⊗ Y` into `W` if it sends the products there. -/
theorem apply_mem_of_mem_tensorBy {M : Type*} [AddCommMonoid M] [Module S M] (L : H →ₗ[S] M) {W : Submodule S M}
    (hL : ∀ x ∈ X, ∀ y ∈ Y, L (t x y) ∈ W) {z : H} (h : z ∈ tensorBy t X Y) : L z ∈ W :=
  (tensorBy_eq_map₂.trans_le ((map₂_le (r := W.comap L)).2 hL) :) h

theorem tensorBy_mono (h : X ≤ X') (h' : Y ≤ Y') : tensorBy t X Y ≤ tensorBy t X' Y' := by
  simpa only [tensorBy_eq_map₂] using map₂_le_map₂ h h'

theorem fg_tensorBy (hX : X.FG) (hY : Y.FG) : (tensorBy t X Y).FG := by
  simpa only [tensorBy_eq_map₂] using hX.map₂ _ hY

/-- Generators suffice. -/
theorem tensorBy_span (s : Set F) (s' : Set G) :
    tensorBy t (span S s) (span S s') = span S {z | ∃ x ∈ s, ∃ y ∈ s', z = t x y} := by
  rw [tensorBy_eq_map₂, map₂_span_span]
  exact congrArg _ (Set.ext fun _ => by simp [eq_comm])

end QL

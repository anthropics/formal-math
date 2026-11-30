/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import QL.Tactic.Small

/-! # Dimensions of subspaces -/

public section

open Module

variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The rank-nullity theorem on a subspace. -/
theorem LinearMap.finrank_map_add_finrank_inf_ker (f : V →ₗ[K] W) (U : Submodule K V) [FiniteDimensional K U] :
    finrank K (U.map f) + finrank K (U ⊓ ker f :) = finrank K U := by
  rw [← (f.domRestrict U).finrank_range_add_finrank_ker, range_domRestrict, ker_domRestrict,
    ← U.map_comap_subtype, Submodule.finrank_map_subtype_eq]

theorem Submodule.finrank_span_image_Iio_le {k : ℕ} (b : Fin k → V) (i : Fin k) :
    finrank K (span K (b '' Set.Iio i)) ≤ i := by
  classical
  rw [← Finset.coe_Iio, ← Finset.coe_image]
  exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans_eq (Fin.card_Iio i))

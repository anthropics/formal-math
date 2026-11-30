/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Saturated
public import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.GroupTheory.OrderOfElement

/-! # Submodules over `R` of a module over `K`: their spans over `K` and their images under `K`-linear maps -/

public section

namespace QL

open Submodule

variable {R K E F : Type} [Semiring R] [AddCommGroup E] [AddCommGroup F] [Module R E] [Module R F]
  {L M : Submodule R E} {V : Submodule R F} {x : E}

section
variable [Ring K] [Module K E] [Module K F]

theorem linearSpan_sup (L M : Submodule R E) : linearSpan (L ⊔ M) K = linearSpan L K ⊔ linearSpan M K := by
  refine le_antisymm (span_le.2 fun x hx => ?_)
    (sup_le (span_mono fun _ => mem_sup_left) (span_mono fun _ => mem_sup_right))
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 hx
  exact add_mem_sup (subset_span ha) (subset_span hb)

variable [LinearMap.CompatibleSMul E F R K] {f : E →ₗ[K] F}

@[simp] theorem linearImage_bot (f : E →ₗ[K] F) : linearImage f (⊥ : Submodule R E) = ⊥ := map_bot _

/-- The span of the image is the image of the span. -/
theorem linearSpan_linearImage (f : E →ₗ[K] F) (L : Submodule R E) :
    linearSpan (linearImage f L) K = (linearSpan L K).map f := (map_span ..).symm

theorem linearImage_inf_comap (h : V ≤ linearImage f L) :
    linearImage f (L ⊓ V.comap (f.restrictScalars R)) = V :=
  (map_inf_eq_map_inf_comap.symm.trans (inf_eq_right.2 h) :)

theorem linearSpan_linearImage_of_surjective (onto : Function.Surjective f) (full : linearSpan L K = ⊤) :
    linearSpan (linearImage f L) K = ⊤ := by
  rw [linearSpan_linearImage, full, Submodule.map_top, LinearMap.range_eq_top.2 onto]

theorem linearImage_comp {G : Type} [AddCommGroup G] [Module R G] [Module K G] [LinearMap.CompatibleSMul F G R K]
    [LinearMap.CompatibleSMul E G R K] (g : F →ₗ[K] G) (f : E →ₗ[K] F) (L : Submodule R E) :
    linearImage (g ∘ₗ f) L = linearImage g (linearImage f L) :=
  map_comp (f.restrictScalars R) (g.restrictScalars R) L

end

variable [Field K] [Module K E] [Module K F]

theorem mem_linearSpan_of_smul_mem {c : K} (hc : c ≠ 0) (h : c • x ∈ M) : x ∈ linearSpan M K :=
  (smul_mem_iff _ hc).1 (subset_span h)

theorem linearSpan_eq_of_relIndex [CharZero K] {L M : Submodule ℤ E} (le : M ≤ L)
    (finite : M.toAddSubgroup.relIndex L.toAddSubgroup ≠ 0) : linearSpan M K = linearSpan L K :=
  (span_mono le).antisymm (span_le.2 fun _ hx => mem_linearSpan_of_smul_mem (Nat.cast_ne_zero.2 finite)
    (by rw [Nat.cast_smul_eq_nsmul]; exact M.toAddSubgroup.nsmul_relIndex_mem (K := L.toAddSubgroup) hx))

/-- A map that is injective on the span of `L` is undone by a linear map. -/
theorem exists_linearImage_linearImage_eq [LinearMap.CompatibleSMul E F R K] [LinearMap.CompatibleSMul F E R K]
    {f : E →ₗ[K] F} (hf : Disjoint (linearSpan L K) (LinearMap.ker f)) :
    ∃ g : F →ₗ[K] E, (∀ x ∈ linearSpan L K, g (f x) = x) ∧ linearImage g (linearImage f L) = L := by
  obtain ⟨g, hg⟩ := (f.domRestrict (linearSpan L K)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (LinearMap.injective_domRestrict_iff.2 hf))
  have back (x) (hx : x ∈ linearSpan L K) : ((linearSpan L K).subtype ∘ₗ g) (f x) = x :=
    congrArg Subtype.val (LinearMap.congr_fun hg ⟨x, hx⟩)
  refine ⟨_, back, le_antisymm ?_ fun x hx => ⟨_, ⟨x, hx, rfl⟩, back x (subset_span hx)⟩⟩
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact (back x (subset_span hx)).symm ▸ hx

end QL

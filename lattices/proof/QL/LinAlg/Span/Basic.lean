/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Isomorphisms
public import QL.Tactic.Small

/-! # Spans and linear maps -/

public section

namespace Submodule

section
variable {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] {f : M →ₗ[R] N}

theorem map_span_range (f : M →ₗ[R] N) (b : ι → M) :
    (span R (Set.range b)).map f = span R (Set.range fun i => f (b i)) := by
  rw [map_span, ← Set.range_comp]
  rfl

theorem comap_le_map_of_leftInverse {g : N →ₗ[R] M} (h : ∀ x, g (f x) = x) (Y : Submodule R N) : Y.comap f ≤ Y.map g :=
  fun x hx => ⟨f x, hx, h x⟩

end

/-- A submodule of `X` with the image of `X` generates `X` together with the kernel. -/
theorem inf_ker_sup_eq {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} {W X : Submodule R M} (le : W ≤ X) (onto : X.map f ≤ W.map f) : X ⊓ f.ker ⊔ W = X := by
  rw [inf_comm, ← sup_comm W, ← sup_inf_assoc_of_le _ le, ← comap_map_eq, inf_eq_right]
  exact map_le_iff_le_comap.1 onto

/-- Multiplying the vectors by nonzero numbers does not change their span. -/
theorem span_image_smul {K V α : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {v w : α → V} {d : α → K}
    {S : Set α} (hd : ∀ a ∈ S, d a ≠ 0) (h : ∀ a ∈ S, w a = d a • v a) : span K (w '' S) = span K (v '' S) := by
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_) <;> rintro _ ⟨a, ha, rfl⟩
  · exact h a ha ▸ smul_mem _ _ (subset_span ⟨a, ha, rfl⟩)
  · exact (smul_mem_iff _ (hd a ha)).1 (h a ha ▸ subset_span ⟨a, ha, rfl⟩)

/-- Membership in a span can be tested in other coordinates. -/
theorem mem_span_iff_comp {R S α β : Type*} [Semiring S] [AddCommMonoid R] [Module S R] (e : α ≃ β) {s : Set (β → R)}
    {y : β → R} : y ∈ span S s ↔ y ∘ e ∈ span S ((· ∘ e) '' s) :=
  (apply_mem_span_image_iff_mem_span (f := LinearMap.funLeft S R e)
    (LinearMap.funLeft_injective_of_surjective _ _ _ e.surjective)).symm

end Submodule

/-- If `f` vanishes on all members but one, then it reads the coefficient of this member. -/
theorem LinearMap.map_sum_smul_eq_single {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) {s : Finset ι} {b : ι → M} {i : ι} (x : ι → R) (hi : i ∈ s)
    (zero : ∀ j ∈ s, j ≠ i → f (b j) = 0) : f (∑ j ∈ s, x j • b j) = x i • f (b i) := by
  rw [map_sum, Finset.sum_eq_single_of_mem i hi fun j hj ne => by rw [map_smul, zero j hj ne, smul_zero], map_smul]

/-- There is a linear map with given values on independent vectors. -/
theorem LinearIndependent.exists_comp_eq {K E F ι : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F]
    [Module K F] {v : ι → E} (hv : LinearIndependent K v) (w : ι → F) : ∃ f : E →ₗ[K] F, f ∘ v = w := by
  obtain ⟨f, hf⟩ := ((Module.Basis.span hv).constr K w).exists_extend
  refine ⟨f, funext fun i => ?_⟩
  simpa only [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coe_span_apply]
    using! LinearMap.congr_fun hf (Module.Basis.span hv i)

/-- Surjections with the same kernel differ by an isomorphism. -/
theorem LinearMap.exists_equiv_comp_eq {R M N N' : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup N']
    [Module R M] [Module R N] [Module R N'] {f : M →ₗ[R] N} {g : M →ₗ[R] N'} (hf : Function.Surjective f)
    (hg : Function.Surjective g) (h : ker f = ker g) : ∃ e : N ≃ₗ[R] N', ∀ x, e (f x) = g x :=
  ⟨(f.quotKerEquivOfSurjective hf).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ h ≪≫ₗ g.quotKerEquivOfSurjective hg,
    fun x => by simp⟩

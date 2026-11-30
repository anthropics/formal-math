/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Exterior
public import QL.Tactic.Small

/-! # The span of the values of a multilinear map -/

public section

open Submodule

/-- A module that contains the values of a multilinear map at generators contains its values on the spans. -/
theorem MultilinearMap.map_mem_of_span {R ι N : Type*} {M : ι → Type*} [CommSemiring R] [Finite ι]
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [AddCommMonoid N] [Module R N] (f : MultilinearMap R M N)
    {s : ∀ i, Set (M i)} {P : Submodule R N} (h : ∀ y : ∀ i, M i, (∀ i, y i ∈ s i) → f y ∈ P) {x : ∀ i, M i}
    (hx : ∀ i, x i ∈ Submodule.span R (s i)) : f x ∈ P := by
  classical
  have := Fintype.ofFinite ι
  choose n c y hy using fun i => Submodule.mem_span_set'.1 (hx i)
  rw [← funext hy, f.map_sum]
  exact P.sum_mem fun r _ => f.map_smul_univ .. ▸ P.smul_mem _ (h _ fun i => (y i (r i)).2)

namespace QL

variable {S ι N : Type*} {M : ι → Type*} [CommSemiring S] [AddCommMonoid N] [Module S N] {μ : (∀ j, M j) → N}
  {s t : ∀ j, Set (M j)} {P : Submodule S N}

theorem mem_multiSpan {x : ∀ j, M j} (hx : ∀ j, x j ∈ s j) : μ x ∈ multiSpan S μ s := subset_span ⟨x, hx, rfl⟩

theorem multiSpan_le : multiSpan S μ s ≤ P ↔ ∀ x, (∀ j, x j ∈ s j) → μ x ∈ P :=
  span_le.trans ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, e⟩ => e ▸ h x hx⟩

@[gcongr] theorem multiSpan_mono (h : ∀ j, s j ⊆ t j) : multiSpan S μ s ≤ multiSpan S μ t :=
  multiSpan_le.2 fun _ hx => mem_multiSpan fun j => h j (hx j)

theorem apply_mem_of_mem_multiSpan {N' : Type*} [AddCommMonoid N'] [Module S N'] (f : N →ₗ[S] N') {P : Submodule S N'}
    (h : ∀ x, (∀ j, x j ∈ s j) → f (μ x) ∈ P) {z : N} (hz : z ∈ multiSpan S μ s) : f z ∈ P :=
  (multiSpan_le (P := P.comap f)).2 h hz

theorem span_multiSpan (S' : Type*) [CommSemiring S'] [SMul S S'] [Module S' N] [IsScalarTower S S' N] :
    span S' (multiSpan S μ s : Set N) = multiSpan S' μ s := span_span_of_tower ..

/-- The image under a map `f` that is given on the values by maps `g j` of the entries; the scalars may change. -/
theorem span_image_multiSpan {S' N' : Type*} {M' : ι → Type*} [CommSemiring S'] [AddCommMonoid N'] [Module S' N']
    {σ : S →+* S'} {f : N →ₛₗ[σ] N'} {μ' : (∀ j, M' j) → N'} {g : ∀ j, M j → M' j}
    (h : ∀ x, f (μ x) = μ' fun j => g j (x j)) :
    span S' (f '' multiSpan S μ s) = multiSpan S' μ' fun j => g j '' s j := by
  refine le_antisymm
    (span_le.2 (Set.image_subset_iff.2 fun _ hz => mem_comap.1 (multiSpan_le.2 (fun x hx => ?_) hz)))
    (multiSpan_le.2 fun y hy => ?_)
  · exact mem_comap.2 (h x ▸ mem_multiSpan fun j => ⟨_, hx j, rfl⟩)
  · choose x hx e using hy
    exact subset_span ⟨_, mem_multiSpan hx, (h x).trans (congrArg _ (funext e))⟩

/-- If the unit vectors are values, then the values span the space. -/
theorem multiSpan_eq_top {R α : Type*} [CommRing R] [Finite α] [DecidableEq α] {μ : (∀ j, M j) → α → R}
    (units : ∀ a, ∃ x, μ x = Pi.single a 1) : (multiSpan R μ fun _ => .univ) = ⊤ :=
  top_unique ((Pi.basisFun R α).span_eq.ge.trans (span_le.2 (Set.range_subset_iff.2 fun a =>
    (units a).elim fun _ e => (Pi.basisFun_apply R α a).symm ▸ e ▸ mem_multiSpan fun _ => trivial)))

variable [Finite ι] [∀ j, AddCommMonoid (M j)] [∀ j, Module S (M j)] (μ : MultilinearMap S M N)

/-- Generators suffice. -/
theorem multiSpan_span (s : ∀ j, Set (M j)) : (multiSpan S μ fun j => span S (s j)) = multiSpan S μ s :=
  (multiSpan_le.2 fun _ => μ.map_mem_of_span fun _ => mem_multiSpan).antisymm (multiSpan_mono fun _ => subset_span)

theorem fg_multiSpan {X : ∀ j, Submodule S (M j)} (h : ∀ j, (X j).FG) : (multiSpan S μ fun j => X j).FG := by
  choose s hs e using fun j => fg_def.1 (h j)
  rw [← funext e, multiSpan_span]
  exact fg_span (((Set.Finite.pi' hs).image μ).subset fun _ ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩)

end QL

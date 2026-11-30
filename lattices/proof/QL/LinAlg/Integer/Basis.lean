/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Span.Image
public import QL.LinAlg.Span.Comb
public import Mathlib.Algebra.Module.Lattice
import QL.LinAlg.Matrix.Cast
import QL.LinAlg.Span.Basic
public import PaperDetails.Common.Spans

/-! # Subgroups of a module: points, rank, bases -/

public section

namespace QL

open Module Submodule

variable {E F : Type} [AddCommGroup E] [AddCommGroup F] {Λ Λ₁ Λ₂ : Submodule ℤ E} {ι κ : Type} {k : ℕ} {b : ι → E}
  {x : E} {K : Type} [Ring K] [Module K E] [Module K F] {f : E →ₗ[K] F}

/-! ## Points -/

section
variable [Fintype ι]

theorem latticePoint_apply (b : ι → E) (z : ι → ℤ) : latticePoint b z = ∑ k, z k • b k := rfl

variable (K) in
theorem latticePoint_eq_sum_cast (b : ι → E) (z : ι → ℤ) : latticePoint b z = ∑ i, (z i : K) • b i := by
  simp only [latticePoint_apply, Int.cast_smul_eq_zsmul]

theorem map_latticePoint (f : E →ₗ[ℤ] F) (b : ι → E) (z : ι → ℤ) :
    f (latticePoint b z) = latticePoint (fun k => f (b k)) z := by simp [latticePoint_apply]

theorem latticePoint_units [DecidableEq ι] (f : (ι → ℤ) →ₗ[ℤ] E) : latticePoint (fun j => f (Pi.single j 1)) = f :=
  LinearMap.pi_ext fun i z => by simp [← map_smul, ← Pi.single_smul]

theorem mem_span_iff_latticePoint : x ∈ span ℤ (Set.range b) ↔ ∃ z, latticePoint b z = x :=
  mem_span_range_iff_exists_fun ℤ

end

theorem latticePoint_append {l : ℕ} (b : Fin k → E) (c : Fin l → E) (z : Fin (k + l) → ℤ) :
    latticePoint (Fin.append b c) z =
      latticePoint b (fun j => z (.castAdd l j)) + latticePoint c fun j => z (.natAdd k j) := by
  simp [latticePoint_apply, Fin.sum_univ_add]

/-! ## The group that a family generates -/

theorem mem_spannedLattice_self (b : ι → E) (i : ι) : b i ∈ spannedLattice b := subset_span ⟨i, rfl⟩

theorem spannedLattice_le : spannedLattice b ≤ Λ ↔ ∀ i, b i ∈ Λ := span_le.trans Set.range_subset_iff

theorem spannedLattice_eq_span_univ (b : ι → E) : spannedLattice b = span ℤ (b '' Set.univ) := by
  rw [Set.image_univ, spannedLattice]

theorem spannedLattice_comp_of_surjective (b : ι → E) {e : κ → ι} (he : e.Surjective) :
    spannedLattice (b ∘ e) = spannedLattice b := by
  rw [spannedLattice, he.range_comp, spannedLattice]

theorem linearSpan_span_singleton (x : E) : linearSpan (ℤ ∙ x) K = K ∙ x := span_span_of_tower ..

theorem linearSpan_spannedLattice (b : ι → E) : linearSpan (spannedLattice b) K = span K (Set.range b) :=
  span_span_of_tower ..

theorem linearImage_spannedLattice (f : E →ₗ[K] F) (b : ι → E) :
    linearImage f (spannedLattice b) = spannedLattice fun i => f (b i) :=
  map_span_range ..

@[simp] theorem latticeRank_bot : latticeRank (⊥ : Submodule ℤ E) = 0 := finrank_bot _ _

/-! ## Bases -/

theorem isBasis_spannedLattice (h : LinearIndependent K b) : IsBasis b (spannedLattice b) K := ⟨h, rfl⟩

/-- A basis of the group `Λ`, as a family in `E`. -/
theorem isBasis_of_basis (e : Basis ι ℤ Λ) : IsBasis (fun i => (e i : E)) Λ ℤ :=
  ⟨e.linearIndependent.map' Λ.subtype Λ.ker_subtype,
    (map_span_range Λ.subtype e).symm.trans (by rw [e.span_eq, map_subtype_top])⟩

/-- Over `ℚ`, independence over `ℤ` is enough. -/
theorem isBasis_rat_iff [Module ℚ E] : IsBasis b Λ ℚ ↔ IsBasis b Λ ℤ :=
  have indep := LinearIndependent.iff_fractionRing ℤ ℚ (b := b)
  ⟨fun h => ⟨indep.2 h.indep, h.spannedLattice_eq⟩, fun h => ⟨indep.1 h.indep, h.spannedLattice_eq⟩⟩

namespace IsBasis

variable (hb : IsBasis b Λ K)
include hb

theorem linearSpan_eq : linearSpan Λ K = span K (Set.range b) := hb.spannedLattice_eq ▸ linearSpan_spannedLattice b

theorem mem (i) : b i ∈ Λ := hb.spannedLattice_eq ▸ mem_spannedLattice_self b i

theorem fg [Finite ι] : Λ.FG := hb.spannedLattice_eq ▸ fg_span (Set.finite_range b)

theorem comp_equiv (e : κ ≃ ι) : IsBasis (b ∘ e) Λ K :=
  ⟨hb.indep.comp _ e.injective, (spannedLattice_comp_of_surjective b e.surjective).trans hb.spannedLattice_eq⟩

theorem map (hf : Disjoint (linearSpan Λ K) (LinearMap.ker f)) : IsBasis (fun i => f (b i)) (linearImage f Λ) K :=
  ⟨hb.indep.map (hb.linearSpan_eq ▸ hf), hb.spannedLattice_eq ▸ (linearImage_spannedLattice f b).symm⟩

/-- A basis of `Λ` as a `ℤ`-basis. -/
@[expose] noncomputable def toBasis [CharZero K] : Basis ι ℤ Λ :=
  (Basis.span (hb.indep.restrict_scalars' ℤ)).map (.ofEq _ _ hb.spannedLattice_eq)

@[simp] theorem coe_toBasis [CharZero K] (i) : (hb.toBasis i : E) = b i := by simp [toBasis, Basis.span_apply]

variable [Fintype ι]

theorem exists_coords (hx : x ∈ linearSpan Λ K) : ∃ t : ι → K, ∑ i, t i • b i = x :=
  (mem_span_range_iff_exists_fun K).1 (hb.linearSpan_eq ▸ hx)

theorem mem_iff : x ∈ Λ ↔ ∃ z, latticePoint b z = x := hb.spannedLattice_eq ▸ mem_span_iff_latticePoint

theorem latticePoint_mem (z) : latticePoint b z ∈ Λ := hb.mem_iff.2 ⟨z, rfl⟩

theorem range_latticePoint : LinearMap.range (latticePoint b) = Λ :=
  (Fintype.range_linearCombination ℤ b).trans hb.spannedLattice_eq

variable [CharZero K]

theorem latticePoint_injective : Function.Injective (latticePoint b) :=
  (hb.indep.restrict_scalars' ℤ).fintypeLinearCombination_injective

/-- The points of the lattice by their coordinates. -/
@[expose] noncomputable def point : (ι → ℤ) ≃ₗ[ℤ] Λ := hb.toBasis.equivFun.symm

theorem coe_point (z : ι → ℤ) : (hb.point z : E) = latticePoint b z := by simp [point, latticePoint_apply]

theorem latticeRank_eq_card : latticeRank Λ = Fintype.card ι := finrank_eq_card_basis hb.toBasis

end IsBasis

theorem IsBasis.latticeRank_eq [CharZero K] {b : Fin k → E} (hb : IsBasis b Λ K) : latticeRank Λ = k :=
  hb.latticeRank_eq_card.trans (Fintype.card_fin k)

theorem IsBasis.rev {b : Fin k → E} (hb : IsBasis b Λ K) : IsBasis (b ∘ Fin.rev) Λ K := hb.comp_equiv Fin.revPerm

theorem IsBasis.sum {b' : κ → E} (hb : IsBasis b Λ₁ K) (hb' : IsBasis b' Λ₂ K)
    (h : Disjoint (linearSpan Λ₁ K) (linearSpan Λ₂ K)) : IsBasis (Sum.elim b b') (Λ₁ ⊔ Λ₂) K :=
  ⟨hb.indep.sum_type hb'.indep (hb.linearSpan_eq ▸ hb'.linearSpan_eq ▸ h),
    by rw [spannedLattice, Set.Sum.elim_range, span_union, ← hb.spannedLattice_eq, ← hb'.spannedLattice_eq]⟩

theorem IsBasis.span_eq_top {K : Type} [CommRing K] [Module K E] [Λ.IsLattice K] (hb : IsBasis b Λ K) :
    span K (Set.range b) = ⊤ :=
  hb.linearSpan_eq.symm.trans IsLattice.span_eq_top

protected theorem IsBasis.comb {K : Type} [CommRing K] [Module K E] [Fintype ι] [DecidableEq ι] (hb : IsBasis b Λ K)
    {U : Matrix ι ι ℤ} (hU : IsUnit U.det) : IsBasis (U.comb b) Λ K :=
  ⟨U.map_intCast_comb (R := K) b ▸
    Matrix.linearIndependent_comb_of_isUnit (U.det_map_ringHom (Int.castRingHom K) ▸ hU.map _) hb.indep,
    (Matrix.span_comb_of_isUnit hU b).trans hb.spannedLattice_eq⟩

/-! ## Over a field -/

theorem isBasis_single (hx : x ≠ 0) (K : Type := ℝ) [Field K] [Module K E] :
    IsBasis ![x] (span ℤ {x}) K :=
  ⟨linearIndependent_unique_iff.2 hx, by simp [spannedLattice]⟩

theorem latticeRank_span_singleton (hx : x ≠ 0) (K : Type := ℝ) [Field K] [CharZero K] [Module K E] :
    latticeRank (ℤ ∙ x) = 1 := (isBasis_single hx K).latticeRank_eq

/-- A basis with as many members as the dimension spans a lattice of full rank. -/
theorem IsBasis.isLattice {K : Type} [Field K] [Module K E] [Fintype ι] [FiniteDimensional K E] (hb : IsBasis b Λ K)
    (card : Fintype.card ι = finrank K E) : Λ.IsLattice K :=
  ⟨hb.fg, hb.linearSpan_eq.trans (hb.indep.span_eq_top_of_card_eq_finrank' card)⟩

theorem isLattice_linearImage {K : Type} [Field K] [Module K E] [Module K F] {f : E →ₗ[K] F}
    (onto : Function.Surjective f) (Λ : Submodule ℤ E) [Λ.IsLattice K] : (linearImage f Λ).IsLattice K :=
  ⟨IsLattice.fg.map _, linearSpan_linearImage_of_surjective onto IsLattice.span_eq_top⟩

end QL

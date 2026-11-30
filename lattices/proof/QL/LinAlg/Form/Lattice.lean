/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import QL.LinAlg.Form.Dual
public import QL.LinAlg.Integer.Basis

/-! # Subgroups of a module with a bilinear form: complements, orthogonal summands, duals (P01 Definition 1.2) -/

public section

namespace LinearMap.BilinForm

open QL Submodule

section
variable {R R' V V' : Type} [CommRing R] [AddCommGroup V] [Module R V] [CommRing R'] [AddCommGroup V'] [Module R' V']
  {B : LinearMap.BilinForm R V} {B' : LinearMap.BilinForm R' V'} {L P Q : Submodule ℤ V} {f : V →ₗ[ℤ] V'} {y : V}

theorem mem_perp : y ∈ B.perp P ↔ ∀ u ∈ P, B u y = 0 := Iff.rfl

theorem perp_anti (h : P ≤ Q) : B.perp Q ≤ B.perp P := orthogonalBilin_le h

/-- If `P` and `Q` are orthogonal, so are their spans. -/
theorem eq_zero_of_le_perp (h : Q ≤ B.perp P) {x : V} (hx : x ∈ linearSpan P R) (hy : y ∈ linearSpan Q R) : B x y = 0 :=
  mem_orthogonalBilin_span.2 (fun u hu => (span_le (p := ker (B u))).2 (fun _ hv => h hv u hu) hy) x hx

theorem IsSummand.le (h : B.IsSummand P L) : P ≤ L := le_sup_left.trans (Eq.le h)

theorem isSummand_of_le_sup (le : P ≤ L) (h : L ≤ P ⊔ L ⊓ B.perp P) : B.IsSummand P L :=
  le_antisymm (sup_le le inf_le_left) h

theorem isSummand_iff_exists : B.IsSummand P L ↔ P ≤ L ∧ ∀ y ∈ L, ∃ u ∈ P, y - u ∈ B.perp P := by
  constructor
  · refine fun h => ⟨h.le, fun y hy => ?_⟩
    obtain ⟨u, hu, v, ⟨-, orth⟩, rfl⟩ := mem_sup.1 (h.ge hy)
    exact ⟨u, hu, by rwa [add_sub_cancel_left]⟩
  · rintro ⟨le, split⟩
    refine isSummand_of_le_sup le fun y hy => ?_
    obtain ⟨u, hu, orth⟩ := split y hy
    exact mem_sup.2 ⟨u, hu, y - u, ⟨sub_mem hy (le hu), orth⟩, add_sub_cancel ..⟩

/-- The members of an orthogonal decomposition are summands. -/
theorem isSummand_of_mem {D : Set (Submodule ℤ V)} (orth : D.Pairwise fun P Q => P ≤ B.perp Q) (sum : sSup D = L)
    (hP : P ∈ D) : B.IsSummand P L := by
  refine isSummand_of_le_sup (sum ▸ le_sSup hP) (sum.ge.trans (sSup_le fun Q hQ => ?_))
  obtain rfl | ne := eq_or_ne Q P
  · exact le_sup_left
  · exact le_sup_of_le_right (le_inf (sum ▸ le_sSup hQ) (orth hQ hP ne))

/-- A summand of a summand of `L` is a summand of `L`. -/
theorem IsSummand.of_summand (hP : B.IsSummand P L) (hQ : B.IsSummand Q P) : B.IsSummand Q L := by
  refine isSummand_of_le_sup (hQ.le.trans hP.le) ?_
  calc L = Q ⊔ P ⊓ B.perp Q ⊔ L ⊓ B.perp P := by rw [hQ, hP]
    _ ≤ Q ⊔ L ⊓ B.perp Q ⊔ L ⊓ B.perp Q := by
      gcongr
      · exact hP.le
      · exact perp_anti hQ.le
    _ = Q ⊔ L ⊓ B.perp Q := by rw [sup_assoc, sup_idem]

theorem isSummand_sup {Q' : Submodule ℤ V} (orth : Q ≤ B.perp P) (hQ : Q' ≤ (linearSpan Q R).restrictScalars ℤ) :
    B.IsSummand P (P ⊔ Q') :=
  isSummand_of_le_sup le_sup_left (sup_le_sup_left
    (le_inf le_sup_right fun _ hb _ ha => eq_zero_of_le_perp orth (subset_span ha) (hQ hb)) P)

/-! ## Maps that respect orthogonality -/

section
variable (orth : ∀ x y, B' (f x) (f y) = 0 ↔ B x y = 0)
include orth

theorem map_mem_perp : f y ∈ B'.perp (P.map f) ↔ y ∈ B.perp P := by simp [mem_perp, orth]

private theorem map_sup_inf : P.map f ⊔ L.map f ⊓ B'.perp (P.map f) = (P ⊔ L ⊓ B.perp P).map f := by
  rw [map_inf_eq_map_inf_comap, show (B'.perp (P.map f)).comap f = B.perp P from
    Submodule.ext fun _ => map_mem_perp orth, Submodule.map_sup]

theorem IsSummand.map (h : B.IsSummand P L) : B'.IsSummand (P.map f) (L.map f) :=
  (map_sup_inf orth).trans (congrArg (Submodule.map f) h)

variable (inj : Function.Injective f)
include inj

theorem isSummand_map_iff : B'.IsSummand (P.map f) (L.map f) ↔ B.IsSummand P L := by
  rw [IsSummand, map_sup_inf orth, (map_injective_of_injective inj).eq_iff, IsSummand]

theorem isIndecomposable_map_iff : B'.IsIndecomposable (P.map f) ↔ B.IsIndecomposable P := by
  have map_inj {Q Q' : Submodule ℤ V} : Q.map f = Q'.map f ↔ Q = Q' := (map_injective_of_injective inj).eq_iff
  simp only [IsIndecomposable, ← Submodule.map_bot f, Ne, map_inj]
  refine and_congr_right' ⟨fun h Q hQ => ?_, fun h Q' hQ => ?_⟩
  · simpa only [map_inj] using h _ (hQ.map orth)
  · obtain ⟨Q, rfl⟩ : ∃ Q, Submodule.map f Q = Q' := ⟨_, map_comap_eq_self (hQ.le.trans map_le_range)⟩
    simpa only [map_inj] using h Q ((isSummand_map_iff orth inj).1 hQ)

end

variable (hB : IsAnisotropic B)
include hB

theorem le_perp_comm (h : Q ≤ B.perp P) : P ≤ B.perp Q := fun u hu y hy => (hB.symm y u).trans (h hy u hu)

theorem eq_bot_of_le_perp (h : P ≤ Q) (orth : P ≤ B.perp Q) : P = ⊥ :=
  eq_bot_iff.2 fun y hy => hB.eq_zero y (orth hy y (h hy))

end

/-! ## Duals -/

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}
  {Λ P Q P' Q' : Submodule ℤ V} {y : V}

theorem mem_dualSubmodule_int : y ∈ B.dualSubmodule Λ ↔ ∀ u ∈ Λ, ∃ n : ℤ, B y u = n := by
  simp [mem_dualSubmodule, eq_comm]

theorem mem_dualLattice : y ∈ B.dualLattice Λ ↔ y ∈ linearSpan Λ K ∧ ∀ u ∈ Λ, ∃ n : ℤ, B y u = n :=
  and_congr_right' mem_dualSubmodule_int

theorem dualLattice_le : B.dualLattice Λ ≤ (linearSpan Λ K).restrictScalars ℤ := inf_le_left

theorem dualLattice_eq [Λ.IsLattice K] : B.dualLattice Λ = B.dualSubmodule Λ :=
  inf_eq_right.2 fun _ _ => by simp [linearSpan, IsLattice.span_eq_top]

theorem IsIntegralOn.mono (h : B.IsIntegralOn Λ) (le : P ≤ Λ) : B.IsIntegralOn P :=
  fun x hx y hy => h x (le hx) y (le hy)

theorem IsIntegralOn.le_dualLattice (h : B.IsIntegralOn Λ) : Λ ≤ B.dualLattice Λ :=
  fun x hx => mem_dualLattice.2 ⟨subset_span hx, h x hx⟩

theorem IsUnimodular.isIntegralOn (h : B.IsUnimodular Λ) : B.IsIntegralOn Λ :=
  fun _ hx => (mem_dualLattice.1 (h.le hx)).2

private theorem dualLattice_le_sup (orth : Q ≤ B.perp P) : B.dualLattice P ≤ B.dualLattice (P ⊔ Q) := by
  intro y hy
  obtain ⟨mem, dual⟩ := mem_dualLattice.1 hy
  refine mem_dualLattice.2 ⟨span_mono (fun _ => mem_sup_left) mem, fun u hu => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 hu
  rw [map_add, eq_zero_of_le_perp orth mem (subset_span hb), add_zero]
  exact dual a ha

section
variable {V' : Type} [AddCommGroup V'] [Module K V'] {B' : LinearMap.BilinForm K V'} {φ : V →ₗ[K] V'}
  (h : IsFormEmbedding B B' φ)
include h

theorem _root_.QL.IsFormEmbedding.mem_dualLattice : φ y ∈ B'.dualLattice (linearImage φ Λ) ↔ y ∈ B.dualLattice Λ := by
  rw [BilinForm.mem_dualLattice, BilinForm.mem_dualLattice, linearSpan_linearImage]
  refine and_congr ⟨fun ⟨_, hx, same⟩ => h.inj same ▸ hx, mem_map_of_mem⟩ ?_
  simp [linearImage, h.form]

theorem _root_.QL.IsFormEmbedding.dualLattice_eq :
    B'.dualLattice (linearImage φ Λ) = linearImage φ (B.dualLattice Λ) := by
  refine le_antisymm (fun y hy => ?_) (map_le_iff_le_comap.2 fun _ => h.mem_dualLattice.2)
  obtain ⟨x, -, rfl⟩ := (linearSpan_linearImage φ Λ).le hy.1
  exact mem_map_of_mem (h.mem_dualLattice.1 hy)

theorem _root_.QL.IsFormEmbedding.isUnimodular_iff : B'.IsUnimodular (linearImage φ Λ) ↔ B.IsUnimodular Λ := by
  rw [IsUnimodular, h.dualLattice_eq]
  exact (map_injective_of_injective (f := φ.restrictScalars ℤ) h.inj).eq_iff

end

section
variable (hB : IsAnisotropic B)
include hB

/-- If `P' ⊆ P_K` and `Q' ⊆ Q_K`, then `P'` is the part of `P' ⊥ Q'` in `P_K`. -/
theorem sup_inf_span (orth : Q ≤ B.perp P) (hP : P' ≤ (linearSpan P K).restrictScalars ℤ)
    (hQ : Q' ≤ (linearSpan Q K).restrictScalars ℤ) : (P' ⊔ Q') ⊓ (linearSpan P K).restrictScalars ℤ = P' := by
  rw [sup_inf_assoc_of_le _ hP, sup_eq_left]
  exact fun y ⟨mem_Q, mem_P⟩ => hB.eq_zero y (eq_zero_of_le_perp orth mem_P (hQ mem_Q)) ▸ zero_mem _

/-- The dual of `P ⊥ Q` is `P♯ ⊥ Q♯`. -/
theorem dualLattice_sup (orth : Q ≤ B.perp P) : B.dualLattice (P ⊔ Q) = B.dualLattice P ⊔ B.dualLattice Q := by
  have orth' := le_perp_comm hB orth
  refine le_antisymm (fun y hy => ?_) (sup_le (dualLattice_le_sup orth) (sup_comm P Q ▸ dualLattice_le_sup orth'))
  obtain ⟨mem, integral⟩ := mem_dualLattice.1 hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 ((linearSpan_sup P Q).le mem)
  refine add_mem_sup (mem_dualLattice.2 ⟨ha, fun u hu => ?_⟩) (mem_dualLattice.2 ⟨hb, fun u hu => ?_⟩)
  · simpa [eq_zero_of_le_perp orth' hb (subset_span hu)] using integral u (mem_sup_left hu)
  · simpa [eq_zero_of_le_perp orth ha (subset_span hu)] using integral u (mem_sup_right hu)

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → V}

/-- The dual family of a basis is a basis of the dual. -/
theorem isBasis_dualFamily (unit : IsUnit (gramOn B e).det) (he : IsBasis e Λ K) :
    IsBasis (B.dualFamily e) (B.dualLattice Λ) K := by
  refine ⟨linearIndependent_dualFamily unit, le_antisymm (span_le.2 ?_) fun x hx => ?_⟩
  · rintro _ ⟨j, rfl⟩
    refine mem_dualLattice.2 ⟨he.linearSpan_eq ▸ B.dualFamily_mem e j, fun y hy => ?_⟩
    obtain ⟨z, rfl⟩ := he.mem_iff.1 hy
    exact ⟨z j, by simp [latticePoint_apply, apply_dualFamily unit]⟩
  · choose z hz using fun j => (mem_dualLattice.1 hx).2 _ (he.mem j)
    rw [← sum_smul_dualFamily (x := x) unit (he.linearSpan_eq ▸ hx.1)]
    exact sum_mem fun j _ => by rw [hz, Int.cast_smul_eq_zsmul]; exact smul_mem _ _ (subset_span ⟨j, rfl⟩)

omit [DecidableEq ι] in
/-- The dual of the dual. -/
theorem dualLattice_dualLattice (hB : IsAnisotropic B) (he : IsBasis e Λ K) : B.dualLattice (B.dualLattice Λ) = Λ := by
  classical
  have unit := hB.isUnit_gramOn he.indep
  have dual := isBasis_dualFamily unit he
  rw [← (isBasis_dualFamily (hB.isUnit_gramOn dual.indep) dual).spannedLattice_eq,
    dualFamily_dualFamily unit hB.symm, he.spannedLattice_eq]

end LinearMap.BilinForm

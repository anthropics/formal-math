/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Basic
public import Mathlib.Algebra.Module.ZLattice.Basic
public import QL.Tactic.Num.Sign
public import QL.LinAlg.Integer.Basis
import QL.LinAlg.Span.Basic

/-! # Lattices in finite-dimensional normed spaces: bases, rank, span -/

public section

namespace QL.Euclid

open Module Submodule

variable {E : Type} [NormedAddCommGroup E] {Λ Λ' Λ₁ Λ₂ : Submodule ℤ E} {ι : Type} {k : ℕ} {x : E} {b : ι → E}

theorem IsDiscreteLattice.mono [h : IsDiscreteLattice Λ] (hle : Λ' ≤ Λ) : IsDiscreteLattice Λ' :=
  DiscreteTopology.of_subset (s := (Λ : Set E)) h hle

instance [DiscreteTopology Λ] : IsClosed (Λ.toAddSubgroup : Set E) :=
  haveI : DiscreteTopology Λ.toAddSubgroup := ‹_›
  AddSubgroup.isClosed_of_discreteTopology

variable [NormedSpace ℝ E]

/-- A vector of a lattice from its coordinates in a basis. -/
theorem coe_equivFun_symm [Fintype ι] (b : Basis ι ℤ Λ) (z : ι → ℤ) :
    ((b.equivFun.symm z : Λ) : E) = ∑ i, (z i : ℝ) • ((b i : Λ) : E) := by
  simp [Int.cast_smul_eq_zsmul]

theorem mem_spannedLattice [Fintype ι] : x ∈ spannedLattice b ↔ ∃ z : ι → ℤ, ∑ i, (z i : ℝ) • b i = x := by
  simp only [mem_span_iff_latticePoint, latticePoint_eq_sum_cast ℝ]

variable [FiniteDimensional ℝ E]

instance [DiscreteTopology Λ] : Countable Λ := countable_of_Lindelof_of_discrete

theorem IsDiscreteLattice.finite_norm_sub_le (h : IsDiscreteLattice Λ) (t : E) (r : ℝ) :
    {x | x ∈ Λ ∧ ‖x - t‖ ≤ r}.Finite := by
  have : DiscreteTopology Λ.toAddSubgroup := h
  have hf : (Metric.closedBall t r ∩ (Λ.toAddSubgroup : Set E)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete Metric.isBounded_closedBall inferInstance
  exact hf.subset fun x hx => ⟨mem_closedBall_iff_norm.2 hx.2, hx.1⟩

theorem IsDiscreteLattice.finite_norm_le (h : IsDiscreteLattice Λ) (r : ℝ) : {x | x ∈ Λ ∧ ‖x‖ ≤ r}.Finite := by
  simpa using h.finite_norm_sub_le 0 r

/-! ## Bases -/

/-- A `ℤ`-basis of a lattice is linearly independent over `ℝ`. -/
theorem IsDiscreteLattice.isBasis [Fintype ι] (h : IsDiscreteLattice Λ) (e : Basis ι ℤ Λ) :
    IsBasis (fun i => (e i : E)) Λ := by
  have span : span ℤ (Set.range fun i => (e i : E)) = Λ := (isBasis_of_basis e).spannedLattice_eq
  refine ⟨?_, span⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Real.finrank_eq_int_finrank_of_discrete (by rwa [span]),
    Set.finrank, span, finrank_eq_card_basis e]

theorem exists_isBasis (h : IsDiscreteLattice Λ) : ∃ b : Fin (latticeRank Λ) → E, IsBasis b Λ :=
  ⟨_, h.isBasis (finBasis ℤ Λ)⟩

/-- The `ℤ`-span of a family that is linearly independent over `ℝ` is a lattice. -/
theorem isLat_span {ι : Type} {v : ι → E} (hv : LinearIndependent ℝ v) :
    IsDiscreteLattice (Submodule.span ℤ (Set.range v)) := by
  have hs := hv.linearIndepOn_id
  have : Finite (hs.extend (Set.subset_univ _)) := Module.Finite.finite_basis (Basis.extend hs)
  have hd : IsDiscreteLattice (Submodule.span ℤ (Set.range (Basis.extend hs))) := inferInstance
  refine hd.mono (Submodule.span_mono ?_)
  simpa only [Basis.range_extend] using Basis.subset_extend hs

theorem _root_.QL.IsBasis.isLat (hb : IsBasis b Λ) : IsDiscreteLattice Λ := hb.spannedLattice_eq ▸ isLat_span hb.indep

theorem isLat_span_singleton (hx : x ≠ 0) : IsDiscreteLattice (ℤ ∙ x) := (isBasis_single hx).isLat

/-- A lattice of rank one has a generator. -/
theorem IsDiscreteLattice.exists_eq_line (h : IsDiscreteLattice Λ) (e : latticeRank Λ = 1) : ∃ x, x ≠ 0 ∧ Λ = ℤ ∙ x :=
  have hb := h.isBasis (Module.finBasisOfFinrankEq ℤ Λ e)
  ⟨_, hb.indep.ne_zero 0, hb.spannedLattice_eq.symm.trans (by rw [spannedLattice, Set.range_unique]; rfl)⟩

/-- The sum of two lattices with independent spans is a lattice. -/
theorem IsDiscreteLattice.sup (h₁ : IsDiscreteLattice Λ₁) (h₂ : IsDiscreteLattice Λ₂)
    (h : Disjoint (linearSpan Λ₁) (linearSpan Λ₂)) : IsDiscreteLattice (Λ₁ ⊔ Λ₂) :=
  have ⟨_, hb₁⟩ := exists_isBasis h₁
  have ⟨_, hb₂⟩ := exists_isBasis h₂
  (hb₁.sum hb₂ h).isLat

/-- A homomorphism on a lattice extends to a linear map on the space. -/
theorem IsDiscreteLattice.exists_extend {F : Type} [AddCommGroup F] [Module ℝ F] (h : IsDiscreteLattice Λ)
    (g : Λ →ₗ[ℤ] F) : ∃ f : E →ₗ[ℝ] F, ∀ x : Λ, f x = g x := by
  let b := finBasis ℤ Λ
  obtain ⟨f, hf⟩ := LinearIndependent.exists_comp_eq (h.isBasis b).indep fun i => g (b i)
  exact ⟨f, LinearMap.congr_fun (f := f.restrictScalars ℤ ∘ₗ Λ.subtype) (b.ext (congrFun hf))⟩

/-! ## The rank -/

/-- The rank of a lattice is the dimension of its span. -/
theorem IsDiscreteLattice.rk_eq_finrank_linearSpan (Λ : Submodule ℤ E) [h : IsDiscreteLattice Λ] :
    latticeRank Λ = finrank ℝ (linearSpan Λ) := by
  obtain ⟨b, hb⟩ := exists_isBasis h
  rw [hb.linearSpan_eq, finrank_span_eq_card hb.indep, Fintype.card_fin]

/-- Generators that are as many as the rank are a basis. -/
theorem isBasis_of_spannedLattice_eq [Fintype ι] (h : IsDiscreteLattice Λ) (e : spannedLattice b = Λ)
    (hr : latticeRank Λ = Fintype.card ι) : IsBasis b Λ := by
  refine ⟨linearIndependent_iff_card_eq_finrank_span.2 ?_, e⟩
  rw [← hr, h.rk_eq_finrank_linearSpan, ← e, linearSpan_spannedLattice]
  rfl

theorem IsDiscreteLattice.rk_le_fin {n : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (h : IsDiscreteLattice Λ) :
    latticeRank Λ ≤ n :=
  h.rk_eq_finrank_linearSpan.trans_le ((Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin)

theorem IsDiscreteLattice.rk_eq_finrank (h : IsDiscreteLattice Λ) (full : linearSpan Λ = ⊤) :
    latticeRank Λ = finrank ℝ E := by
  rw [h.rk_eq_finrank_linearSpan, full, finrank_top]

theorem IsDiscreteLattice.rk_eq_zero_iff [h : IsDiscreteLattice Λ] : latticeRank Λ = 0 ↔ Λ = ⊥ := by
  rw [h.rk_eq_finrank_linearSpan, Submodule.finrank_eq_zero, Submodule.span_eq_bot, Submodule.eq_bot_iff]
  rfl

theorem IsDiscreteLattice.one_le_rk_iff (h : IsDiscreteLattice Λ) : 1 ≤ latticeRank Λ ↔ Λ ≠ ⊥ :=
  Nat.one_le_iff_ne_zero.trans h.rk_eq_zero_iff.not

@[sign] theorem IsDiscreteLattice.one_le_rk (h : IsDiscreteLattice Λ) (h0 : Λ ≠ ⊥) : 1 ≤ latticeRank Λ :=
  h.one_le_rk_iff.2 h0

theorem IsDiscreteLattice.rk_mono [h : IsDiscreteLattice Λ] (hle : Λ' ≤ Λ) : latticeRank Λ' ≤ latticeRank Λ := by
  rw [h.rk_eq_finrank_linearSpan, (h.mono hle).rk_eq_finrank_linearSpan]
  exact Submodule.finrank_mono (Submodule.span_mono hle)

theorem IsDiscreteLattice.linearSpan_eq_of_rk_eq (h : IsDiscreteLattice Λ) (hle : Λ' ≤ Λ)
    (hrk : latticeRank Λ' = latticeRank Λ) : linearSpan Λ' = linearSpan Λ :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono hle)
    (by rwa [← h.rk_eq_finrank_linearSpan, ← (h.mono hle).rk_eq_finrank_linearSpan])

/-- `rk Λ` independent vectors of `Λ` span the span of `Λ`. -/
theorem IsDiscreteLattice.span_range_eq (h : IsDiscreteLattice Λ) [Fintype ι] {v : ι → E} (mem : ∀ i, v i ∈ Λ)
    (hv : LinearIndependent ℝ v) (hr : latticeRank Λ ≤ Fintype.card ι) :
    Submodule.span ℝ (Set.range v) = linearSpan Λ :=
  Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.range_subset_iff.2 mem))
    (by rwa [← h.rk_eq_finrank_linearSpan, finrank_span_eq_card hv])

theorem _root_.QL.IsFull.span_eq {u : Fin k → E} (hu : IsFull Λ u) (h : IsDiscreteLattice Λ) :
    span ℝ (Set.range u) = linearSpan Λ :=
  h.span_range_eq hu.mem hu.indep (hu.card.ge.trans (Fintype.card_fin k).ge)

theorem IsDiscreteLattice.rk_eq_of_relIndex (h : IsDiscreteLattice Λ) (le : Λ' ≤ Λ)
    (finite : Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup ≠ 0) : latticeRank Λ' = latticeRank Λ := by
  rw [h.rk_eq_finrank_linearSpan, (h.mono le).rk_eq_finrank_linearSpan, linearSpan_eq_of_relIndex le finite]

theorem IsDiscreteLattice.rk_sup_add_rk_inf (h : IsDiscreteLattice Λ) (h₁ : Λ₁ ≤ Λ) (h₂ : Λ₂ ≤ Λ) :
    latticeRank (Λ₁ ⊔ Λ₂) + latticeRank (Λ₁ ⊓ Λ₂) = latticeRank Λ₁ + latticeRank Λ₂ := by
  have : IsDiscreteLattice Λ₁ := h.mono h₁
  have : IsDiscreteLattice Λ₂ := h.mono h₂
  have : IsDiscreteLattice (Λ₁ ⊔ Λ₂) := h.mono (sup_le h₁ h₂)
  have : IsDiscreteLattice (Λ₁ ⊓ Λ₂) := h.mono (inf_le_left.trans h₁)
  have e := Submodule.rank_sup_add_rank_inf_eq Λ₁ Λ₂
  simp only [← finrank_eq_rank] at e
  exact_mod_cast e

/-- Both must lie in one lattice `Λ`: the equality fails for general `ℤ`-submodules. -/
theorem IsDiscreteLattice.linearSpan_inf (h : IsDiscreteLattice Λ) (h₁ : Λ₁ ≤ Λ) (h₂ : Λ₂ ≤ Λ) :
    linearSpan (Λ₁ ⊓ Λ₂) = linearSpan Λ₁ ⊓ linearSpan Λ₂ := by
  refine Submodule.eq_of_le_of_finrank_eq (le_inf (span_mono inf_le_left) (span_mono inf_le_right)) ?_
  have e := h.rk_sup_add_rk_inf h₁ h₂
  rw [(h.mono (sup_le h₁ h₂)).rk_eq_finrank_linearSpan, (h.mono (inf_le_left.trans h₁)).rk_eq_finrank_linearSpan,
    (h.mono h₁).rk_eq_finrank_linearSpan, (h.mono h₂).rk_eq_finrank_linearSpan, linearSpan_sup] at e
  have e' := Submodule.finrank_sup_add_finrank_inf_eq (linearSpan Λ₁) (linearSpan Λ₂)
  omega

end QL.Euclid

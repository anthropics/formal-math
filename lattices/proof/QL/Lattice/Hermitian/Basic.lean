/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Module.Line
public import QL.LinAlg.Saturated.Basic
import QL.LinAlg.Field.Rank
import QL.NumberField.Place.Span
public import QL.LinAlg.Field.Dimension

/-! # Lattices over the ring of integers of a number field and their saturated submodules (P01 Definition 10.3)

A lattice is a finitely generated `𝓞`-submodule of `E^ι`, of any rank, with a metric on `E^ι`. -/

public section

namespace QL.HermitianLattice

open NumberField Module Matrix

variable {E K 𝕜 : Type} [Field E] [Field K] [RCLike 𝕜] {ι κ : Type} (M : HermitianLattice E ι 𝕜)
  {X W : Submodule (𝓞 E) (ι → E)}

/-- The same module with another metric. -/
@[expose] def withMetric (h' : Metric E ι 𝕜) : HermitianLattice E ι 𝕜 := ⟨M.carrierModule, M.finitelyGenerated, h'⟩

theorem mem_intersection {S : Submodule E (ι → E)} {x : ι → E} :
    x ∈ M.intersection S ↔ x ∈ M.carrierModule ∧ x ∈ S := Iff.rfl

theorem isSat_iff : M.IsSaturated W ↔ ∃ S, W = M.intersection S := isSaturated_iff_exists

/-- The line `M ∩ E x`. -/
@[expose] def line (x : ι → E) : M.Saturated := M.saturatedCut (Submodule.span E {x})

theorem mem_span [M.Full] (x : ι → E) : x ∈ M.span := Full.span_eq (M := M) ▸ Submodule.mem_top

/-- The image of a projection of `M` is saturated. -/
theorem isSat_of_proj [Fintype ι] {s : Set (ι → E)} {P : Matrix ι ι E}
    (h : Submodule.span (𝓞 E) s ≤ M.carrierModule) (hP : ∀ x ∈ M.carrierModule, P *ᵥ x ∈ Submodule.span (𝓞 E) s)
    (hs : ∀ x ∈ s, P *ᵥ x = x) :
    M.IsSaturated (Submodule.span (𝓞 E) s) :=
  isSaturated_of_proj (p := P.mulVecLin) h hP
    (LinearMap.eqOn_span (f := P.mulVecLin.restrictScalars (𝓞 E)) (g := .id) hs)

variable {M}

theorem Saturated.saturatedCut_span (W : M.Saturated) : M.saturatedCut W.span = W := W.satOf_coe

theorem Saturated.eq_of_le_of_rk_le [Fintype ι] {a b : M.Saturated} (h : a ≤ b)
    (hr : QL.moduleRank b.1 ≤ QL.moduleRank a.1) : a = b :=
  h.antisymm (Sat.span_le_span.1 (Submodule.eq_of_le_of_finrank_le (Sat.span_le_span.2 h) hr).ge)

@[simp] theorem saturatedCut_bot : M.saturatedCut ⊥ = ⊥ := Sat.ext (inf_bot_eq _)

@[simp] theorem saturatedCut_top : M.saturatedCut ⊤ = ⊤ := Sat.ext (inf_top_eq _)

variable [Fintype ι] (M)

theorem saturatedCut_ker_ne_top {A : Matrix κ ι E} :
    M.saturatedCut (LinearMap.ker A.mulVecLin) ≠ ⊤ ↔ ∃ x ∈ M.carrierModule, A *ᵥ x ≠ 0 := by
  simp only [Ne, ← top_le_iff, ← not_forall, ← exists_prop]
  exact not_congr ⟨fun h x hx => (h hx).2, fun h x hx => ⟨hx, h x hx⟩⟩

theorem rk_eq_card [M.Full] : M.rank = Fintype.card ι :=
  (congrArg (fun S : Submodule E (ι → E) => finrank E S) (Full.span_eq (M := M))).trans (by simp)

theorem rk_fin {δ : ℕ} (U : HermitianLattice E (Fin δ) 𝕜) [U.Full] : U.rank = δ :=
  U.rk_eq_card.trans (Fintype.card_fin δ)

theorem fiber_eq_top [M.Full] (v : E →+* K) : M.fiber v = ⊤ :=
  Submodule.eq_top_of_finrank_eq ((finrank_spanAt _ v).trans (M.rk_eq_card.trans (by simp)))

variable [NumberField E]

/-- Every `𝓞`-linear map of lattices is given by a matrix. -/
theorem exists_matrix (f : M.carrierModule →ₗ[𝓞 E] (κ → E)) :
    ∃ A : Matrix κ ι E, ∀ x : M.carrierModule, f x = A *ᵥ (x : ι → E) := by
  classical
  have := isLocalizedModule_id (nonZeroDivisors (𝓞 E)) (ι → E) E
  have hb := IsLocalizedModule.isBaseChange (nonZeroDivisors (𝓞 E)) E
    (M.carrierModule.toLocalized' E (nonZeroDivisors (𝓞 E)) LinearMap.id)
  obtain ⟨g, hg⟩ := (hb.lift f).exists_extend
  refine ⟨LinearMap.toMatrix' g, fun x => ?_⟩
  rw [LinearMap.toMatrix'_mulVec, ← hb.lift_eq f x, ← hg]
  rfl

section
omit [Fintype ι]

theorem span_intersection (S : Submodule E (ι → E)) :
    Submodule.span E (M.intersection S : Set (ι → E)) = M.span ⊓ S := by
  rw [intersection, span_inf_eq, span]
  congr 1
  exact Submodule.span_eq S

theorem rk_intersection {S : Submodule E (ι → E)} (hS : S ≤ M.span) :
    QL.moduleRank (M.intersection S) = finrank E S := by
  rw [QL.moduleRank, span_intersection, inf_eq_right.2 hS]

theorem span_saturatedCut {U : HermitianLattice E ι 𝕜} [U.Full] (S : Submodule E (ι → E)) :
    (U.saturatedCut S).span = S :=
  (U.span_intersection S).trans (by rw [Full.span_eq, top_inf_eq])

theorem rk_saturatedCut {U : HermitianLattice E ι 𝕜} [U.Full] (S : Submodule E (ι → E)) :
    QL.moduleRank (U.saturatedCut S).1 = finrank E S := U.rk_intersection fun x _ => U.mem_span x

theorem rk_satOf (h : X ≤ M.carrierModule) : QL.moduleRank (M.saturationOf X).1 = QL.moduleRank X :=
  M.rk_intersection (Submodule.span_mono h)

theorem rk_line {x : ι → E} (hx : x ∈ M.span) (h0 : x ≠ 0) : QL.moduleRank (M.line x).1 = 1 :=
  (M.rk_intersection ((Submodule.span_singleton_le_iff_mem _ _).2 hx)).trans (finrank_span_singleton h0)

end

/-- The ranks of the image and of the kernel. -/
theorem rk_imageUnder_add (A : Matrix κ ι E) :
    QL.moduleRank (imageUnder A M.carrierModule) + QL.moduleRank (M.intersection (LinearMap.ker A.mulVecLin)) =
      M.rank := by
  have rank_nullity := A.mulVecLin.finrank_map_add_finrank_inf_ker M.span
  rwa [← M.span_intersection, span, ← span_imageUnder] at rank_nullity

variable {M} [M.Full]

omit [Fintype ι] in
theorem saturatedCut_injective : Function.Injective M.saturatedCut := Function.LeftInverse.injective span_saturatedCut

omit [Fintype ι] in
theorem saturatedCut_eq_bot {S : Submodule E (ι → E)} : M.saturatedCut S = ⊥ ↔ S = ⊥ := by
  rw [← saturatedCut_bot, saturatedCut_injective.eq_iff]

/-! ## Sets of saturated submodules that are given by their spans -/

variable {U : HermitianLattice E ι} {l : List (Submodule E (ι → E))} {S : Submodule E (ι → E)}

omit [NumberField E] [Fintype ι] in
theorem mem_satSet {W : U.Saturated} : W ∈ U.satSet l ↔ ∃ S ∈ l, U.saturatedCut S = W := by simp [satSet]

omit [Fintype ι] in
theorem saturatedCut_mem_satSet [U.Full] : U.saturatedCut S ∈ U.satSet l ↔ S ∈ l :=
  mem_satSet.trans ⟨fun ⟨_, h, e⟩ => saturatedCut_injective e ▸ h, fun h => ⟨S, h, rfl⟩⟩

end QL.HermitianLattice

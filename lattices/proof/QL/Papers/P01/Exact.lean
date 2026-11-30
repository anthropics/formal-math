/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartThree
public import QLStatement.Base.Lattice.Hull
public import QLStatement.Base.Number.Forms
public import QLStatement.Base.Number.Quotients
public import QLStatement.Base.Number.Subspaces
public import QLStatement.Base.Model.Quantum
import QL.Papers.P01.Weyl
import QL.P01.Exact.Modification
import QL.P01.Lemmas.Rational

/-! # Paper 1: Theorem 24.5 and the terms of Corollary 10.8 in the words of `PaperDetails` -/

public section

namespace QL.P01

open NumberField

theorem corollary_10_8_terms : Corollary_10_8_terms := fun _ _ _ _ _ _ _ _ _ _ _ =>
  isTerm_iff_library.trans exists_isCanonicalFiltration_iff.symm

theorem theorem_24_5 : Theorem_24_5 := fun E 𝕜 ι _ _ _ _ _ _ U p _ η 𝒲 rank nonneg small approximates => by
  have determined := HermitianLattice.isDeterminedBy_candidates (𝒲 := 𝒲) rank nonneg small fun S proper proper' =>
    have ⟨bot, top, near⟩ := approximates S proper proper'
    ⟨bot, top, fun g le => (congrFun (canonicalPolygon_eq (M := U.modif p S)) g).ge.trans
      ((near g le).trans_eq (congrArg (· g + η) (polygonOf_coe bot top)))⟩
  refine ⟨fun g le => ?_, fun x inside => ?_, fun W => ?_⟩
  · exact (congrFun canonicalPolygon_eq g).trans (determined.values g le).csSup_eq.symm
  · obtain ⟨y, all, some⟩ := determined.graph x inside
    exact (Set.image_univ ▸ all.csSup_eq :).trans some.csSup_eq.symm
  · have chain : IsCanonicalFiltration U U.degree.term U.degree.len :=
      let ⟨flag, semistable, falls⟩ := U.eq_term_iff.1 ⟨rfl, fun _ _ => rfl⟩
      isCanonicalFiltration_iff.2 ⟨flag, semistable, falls⟩
    refine (isTerm_iff_library.trans U.degree.isTerm_iff).trans
      ((determined.terms _ _ (isCanonicalFiltration_iff.1 chain) W).trans (and_congr_right fun _ => ?_))
    rw [← U.isTerm_iff_isVertex.1, U.upperVertices_plot]
    exact U.degree.isTerm_iff_mem_upperVertices

/-- The hypothesis on the sets `𝒲 S` can be met, with `η = 0`: the terms of the canonical filtrations of the `U_S`. -/
example {E 𝕜 ι : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] [Fintype ι] (U : HermitianLattice E ι 𝕜)
    (p : Ideal (𝓞 E)) : ∃ 𝒲 : ∀ S, Finset (modification U p S).Saturated, ∀ S, ⊥ ∈ 𝒲 S ∧ ⊤ ∈ 𝒲 S ∧
      ∀ g ≤ (modification U p S).rank,
        canonicalPolygon (modification U p S) g ≤
          polygonOf (modification U p S) (𝒲 S : Set (modification U p S).Saturated) g + 0 := by
  classical
  have terms (M : HermitianLattice E ι 𝕜) : ∃ 𝒲 : Finset M.Saturated, ∀ w, M.degree.IsTerm w → w ∈ 𝒲 :=
    ⟨(Finset.range (M.degree.len + 1)).image M.degree.term, fun w term => by
      obtain ⟨i, le, rfl⟩ := (M.isFlag_term.2 w).1 term
      exact Finset.mem_image_of_mem _ (Finset.mem_range_succ_iff.2 le)⟩
  choose 𝒲 all using terms
  refine ⟨fun S => 𝒲 _, fun S => ⟨all _ _ (Degree.isTerm_bot _), all _ _ (Degree.isTerm_top _), fun g le => ?_⟩⟩
  rw [polygonOf_coe (all _ _ (Degree.isTerm_bot _)) (all _ _ (Degree.isTerm_top _))]
  exact (congrFun canonicalPolygon_eq g).le.trans
    (((modification U p S).degree.majorant_eq_polygon (S := ↑(𝒲 (modification U p S))) (all _) le).ge.trans
      (add_zero _).ge)

end QL.P01

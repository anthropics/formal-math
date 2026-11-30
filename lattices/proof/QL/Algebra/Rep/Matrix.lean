/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RepresentationTheory.Irreducible
import QL.Algebra.Rep.Basic
public import QL.Tactic.Small

/-! # Representations by matrices: the theorems of Schur and Burnside in coordinates -/

public section

namespace QL

open Matrix Module

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F Γ : Type*} [Field F] [Monoid Γ] {ρ : Γ →* Matrix ι ι F}
  {X : Submodule F (ι → F)} (inv : ∀ γ, ∀ x ∈ X, ρ γ *ᵥ x ∈ X)

/-- The action of the matrices `ρ γ` on an invariant subspace. -/
@[expose] def matrixRep : Representation F Γ X where
  toFun γ := (ρ γ).mulVecLin.restrict (inv γ)
  map_one' := by ext; simp
  map_mul' _ _ := LinearMap.ext fun _ => Subtype.ext <|
    (congrArg (· *ᵥ _) (map_mul ..)).trans (mulVec_mulVec ..).symm

variable (irr : ∀ W ≤ X, (∀ γ, ∀ x ∈ W, ρ γ *ᵥ x ∈ W) → W = ⊥ ∨ W = X) {M : Matrix ι ι F}
include irr

theorem isIrreducible_matrixRep (h0 : X ≠ ⊥) : (matrixRep inv).IsIrreducible := by
  refine (isIrreducible_iff _).2 ⟨Submodule.nontrivial_iff_ne_bot.2 h0, fun W hW => ?_⟩
  refine (irr _ (X.map_subtype_le W) ?_).imp (fun e => ?_) fun e => ?_
  · rintro γ _ ⟨x, hx, rfl⟩
    exact ⟨_, hW γ x hx, rfl⟩
  · exact Submodule.map_injective_of_injective X.injective_subtype (e.trans (Submodule.map_bot _).symm)
  · exact Submodule.map_injective_of_injective X.injective_subtype (e.trans X.map_subtype_top.symm)

variable [IsAlgClosed F] (hM : ∀ x ∈ X, M *ᵥ x ∈ X)
include inv hM

/-- Schur's lemma: a matrix that preserves an irreducible `X` and commutes with the action is a scalar on `X`. -/
theorem exists_mulVec_eq_smul (hc : ∀ γ, ∀ x ∈ X, M *ᵥ ρ γ *ᵥ x = ρ γ *ᵥ M *ᵥ x) :
    ∃ c : F, ∀ x ∈ X, M *ᵥ x = c • x := by
  obtain rfl | h0 := eq_or_ne X ⊥
  · exact ⟨0, by simp⟩
  have := isIrreducible_matrixRep inv irr h0
  obtain ⟨c, scalar⟩ := exists_eq_smul_one (matrixRep inv) (M.mulVecLin.restrict hM) fun γ =>
    LinearMap.ext fun x => Subtype.ext (hc γ x x.2)
  exact ⟨c, fun x hx => congr(($scalar ⟨x, hx⟩).1)⟩

/-- Burnside's theorem: on an irreducible `X`, a matrix that preserves `X` is a combination of the `ρ γ`. -/
theorem exists_mem_span_mulVec_eq : ∃ M' ∈ Submodule.span F (Set.range ρ), ∀ x ∈ X, M' *ᵥ x = M *ᵥ x := by
  obtain rfl | h0 := eq_or_ne X ⊥
  · exact ⟨0, zero_mem _, by simp⟩
  have := isIrreducible_matrixRep inv irr h0
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (mem_span_range (matrixRep inv) (M.mulVecLin.restrict hM))
  refine ⟨_, Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨c, rfl⟩, fun x hx => ?_⟩
  simpa [Finsupp.sum, matrixRep, sum_mulVec, smul_mulVec] using! congr(($hc ⟨x, hx⟩).1)

end QL

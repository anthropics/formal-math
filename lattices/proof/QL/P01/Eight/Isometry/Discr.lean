/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Pair.Basic
public import QLStatement.P01.Text.Apply.Eight
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! # The Gram determinant `det N` (Definition 39.1) and the order of `N^♯ / N` -/

public section

namespace QL.Eight

open Matrix QL.Pair

variable {ι κ : Type} {S : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)}

private theorem exists_basis [N.IsLattice ℚ] {e : κ → ι → ℚ} (he : IsBasis e N ℚ) :
    ∃ b : Module.Basis κ ℚ (ι → ℚ), ⇑b = e ∧ N.toAddSubgroup = .closure (Set.range b) := by
  refine ⟨.mk he.indep he.span_eq_top.ge, Module.Basis.coe_mk .., ?_⟩
  rw [Module.Basis.coe_mk, ← he.spannedLattice_eq, Submodule.span_int_eq_addSubgroupClosure]

variable [Fintype ι]

/-- The Gram matrix of a basis of `N` expresses it in the dual basis; so its determinant is `[N^♯ : N]`. -/
private theorem det_gram_eq_relIndex [Fintype κ] [DecidableEq κ] (hS : S.PosDef) [N.IsLattice ℚ] (hN : N ≤ sharp S N)
    {e : κ → ι → ℚ} (he : IsBasis e N ℚ) :
    (gramOn S.bilin e).det = N.toAddSubgroup.relIndex (sharp S N).toAddSubgroup := by
  obtain ⟨b, rfl, hb⟩ := exists_basis he
  have hB : S.bilin.Nondegenerate := hS.isInner.isAnisotropic.nondegenerate
  have hG := hS.isInner.posDef he.indep
  rw [AddSubgroup.relIndex_eq_abs_det _ _ hN b (S.bilin |>.dualBasis hB b) hb, ← abs_of_pos hG.det_pos,
    ← det_transpose, Module.Basis.det_apply]
  · congr 2
    ext i j
    simp [Module.Basis.toMatrix_apply, gramOn, bilin_apply]
  · rw [sharp, ← he.spannedLattice_eq, LinearMap.BilinForm.dualSubmodule_span_of_basis _ hB,
      Submodule.span_int_eq_addSubgroupClosure]

/-- PAPER. Lemma 39.2, first sentence of the proof: the group `N^♯ / N` has order `det N`. -/
theorem relIndex_eq_discr (hS : S.PosDef) [N.IsLattice ℚ] (hN : N ≤ sharp S N) :
    N.toAddSubgroup.relIndex (sharp S N).toAddSubgroup = discr S N := by
  have basis := exists_isBasis (L := N) rfl
  rw [discr, dite_eq_left basis, det_gram_eq_relIndex hS hN basis.choose_spec, Rat.num_natCast, Int.natAbs_natCast]

/-- The Gram determinant does not depend on the basis. -/
theorem det_gram [Fintype κ] [DecidableEq κ] (hS : S.PosDef) [N.IsLattice ℚ] (hN : N ≤ sharp S N) {e : κ → ι → ℚ}
    (he : IsBasis e N ℚ) : (gramOn S.bilin e).det = discr S N :=
  relIndex_eq_discr hS hN ▸ det_gram_eq_relIndex hS hN he

theorem discr_pos (hS : S.PosDef) [N.IsLattice ℚ] : 0 < discr S N := by
  have basis := exists_isBasis (L := N) rfl
  rw [discr, dite_eq_left basis]
  exact Int.natAbs_pos.2 (Rat.num_ne_zero.2 (hS.isInner.posDef basis.choose_spec.indep).det_pos.ne')

end QL.Eight

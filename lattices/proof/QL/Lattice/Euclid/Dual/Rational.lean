/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Modules
public import QL.Lattice.Euclid.Dual.Basic

/-! # Lattices with rational inner products -/

public section

namespace QL.Euclid

open scoped InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Λ W : Submodule ℤ F}

/-- PAPER. After P01 Definition 9.3: rational inner products pass to sublattices. -/
theorem IsRational.mono (h : IsRational Λ) (hW : W ≤ Λ) : IsRational W := fun x hx y hy => h x (hW hx) y (hW hy)

variable [FiniteDimensional ℝ F]

open Matrix in
/-- Two vectors with rational products with `Λ`, one of them in `Λ_ℝ`, have a rational product. -/
theorem IsRational.inner_of_mem_linearSpan (h : IsRational Λ) (hl : IsDiscreteLattice Λ) {z u : F}
    (hz : z ∈ linearSpan Λ)
    (hz' : ∀ w ∈ Λ, ∃ q : ℚ, ⟪z, w⟫_ℝ = q) (hu : ∀ w ∈ Λ, ∃ q : ℚ, ⟪u, w⟫_ℝ = q) : ∃ q : ℚ, ⟪z, u⟫_ℝ = q := by
  obtain ⟨b, hb⟩ := exists_isBasis hl
  choose G hG using fun i j => h _ (hb.mem i) _ (hb.mem j)
  choose r hr using fun j => hz' _ (hb.mem j)
  choose s hs using fun j => hu _ (hb.mem j)
  have gram : (gramOn (innerₗ F) b)⁻¹ = (of G)⁻¹.map (Rat.castHom ℝ) :=
    (congrArg _ (Matrix.ext hG)).trans (Matrix.inv_map_ringHom (Rat.castHom ℝ) (of G))
  refine ⟨∑ i, r i * ∑ j, (of G)⁻¹ i j * s j, ?_⟩
  rw [eq_sum_inner_smul_dualFamily hb.indep (hb.linearSpan_eq.le hz)]
  simp [dualFamily, LinearMap.BilinForm.dualFamily, gram, sum_inner, inner_smul_left, hr, ← hs, real_inner_comm]

/-- PAPER. After P01 Definition 9.3: rational inner products pass to quotients. -/
theorem IsRational.along (h : IsRational Λ) (hl : IsDiscreteLattice Λ) (hW : W ≤ Λ) :
    IsRational (quotientLattice W Λ) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨p, hp⟩ := h y hy x hx
  obtain ⟨q, hq⟩ := (h.mono hW).inner_of_mem_linearSpan (hl.mono hW)
    (Submodule.starProjection_apply_mem (linearSpan W) y)
    (fun w hw => by
      rw [Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span hw)]
      exact h y hy w (hW hw)) fun w hw => h x hx w (hW hw)
  refine ⟨p - q, ?_⟩
  change ⟪(linearSpan W)ᗮ.starProjection x, (linearSpan W)ᗮ.starProjection y⟫_ℝ = _
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ y), real_inner_comm,
    Submodule.starProjection_orthogonal_val, inner_sub_left, hp, hq, Rat.cast_sub]

/-- PAPER. After P01 Definition 9.3: rational inner products pass to the dual. -/
theorem IsRational.dual (h : IsRational Λ) (hl : IsDiscreteLattice Λ) : IsRational (dual Λ) := fun _ hx _ hy =>
  h.inner_of_mem_linearSpan hl hx.1 (fun w hw => ((mem_dual.1 hx).2 w hw).elim fun z e => ⟨z, by simpa using e⟩)
    fun w hw => ((mem_dual.1 hy).2 w hw).elim fun z e => ⟨z, by simpa using e⟩

end QL.Euclid

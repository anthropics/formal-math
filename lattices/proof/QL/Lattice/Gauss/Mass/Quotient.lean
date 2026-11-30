/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Mass.Coset
import QL.Prob.Distance.Fibers
import QL.Lattice.Euclid.Sub.Quot

/-! # Gaussian masses along projections -/

public section

namespace QL.Euclid

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {L M : Submodule ℤ F} {s : ℝ}

/-- The partition of `L` according to the projections onto a subspace `K`. -/
theorem IsDiscreteLattice.exists_hasSum_proj (h : IsDiscreteLattice L) (hs : 0 < s) (K : Submodule ℝ F) :
    ∃ c : linearImage (K.starProjection : F →ₗ[ℝ] F) L → F, (∀ q, c q ∈ Kᗮ) ∧
      HasSum (fun q => rhoCoset s (L ⊓ Kᗮ.restrictScalars ℤ) (c q) * gaussianWeight s (q : F))
      (gaussianMass s (L : Set F)) := by
  set M := L ⊓ Kᗮ.restrictScalars ℤ
  choose σ hσ hσ' using fun q : linearImage (K.starProjection : F →ₗ[ℝ] F) L => q.2
  replace hσ' (q) : K.starProjection (σ q) = q := hσ' q
  have cosets : Fibers (↑) (fun x : L => (⟨_, x, x.2, rfl⟩ : linearImage (K.starProjection : F →ₗ[ℝ] F) L)) M := by
    refine .of_le inf_le_left fun x y => ?_
    refine .trans ?_ ((Submodule.starProjection_apply_eq_zero_iff K).trans (and_iff_right (sub_mem x.2 y.2)).symm)
    rw [map_sub, sub_eq_zero, Subtype.ext_iff]
    rfl
  have hc (q) : σ q - q ∈ Kᗮ := hσ' q ▸ K.sub_starProjection_mem_orthogonal _
  have split (q) (m : M) :
      gaussianWeight s (m + σ q) = gaussianWeight s (m + (σ q - q)) * gaussianWeight s (q : F) := by
    rw [← gaussianWeight_add_of_inner_eq_zero
      (Submodule.inner_left_of_mem_orthogonal (hσ' q ▸ K.starProjection_apply_mem _) (add_mem m.2.2 (hc q))),
      add_assoc, sub_add_cancel]
  have total := cosets.hasSum (summable_gaussianWeight_subset h hs subset_rfl).hasSum (σ := fun q => ⟨σ q, hσ q⟩)
    fun q => Subtype.ext (hσ' q)
  exact ⟨_, hc, by simpa only [split, tsum_mul_right] using! total⟩

/-- The mass of a lattice, by the fibers of an orthogonal projection. -/
theorem IsDiscreteLattice.gaussianMass_le_mul_proj (h : IsDiscreteLattice L) (hs : 0 < s) (K : Submodule ℝ F)
    (h' : IsDiscreteLattice (linearImage (K.starProjection : F →ₗ[ℝ] F) L)) :
    gaussianMass s (L : Set F) ≤ gaussianMass s (linearImage (K.starProjection : F →ₗ[ℝ] F) L : Set F) *
      gaussianMass s ((L ⊓ Kᗮ.restrictScalars ℤ : Submodule ℤ F) : Set F) := by
  obtain ⟨c, -, sum⟩ := h.exists_hasSum_proj hs K
  rw [mul_comm]
  refine hasSum_le (fun q => ?_) sum ((summable_gaussianWeight_subset h' hs subset_rfl).hasSum.mul_left _)
  exact mul_le_mul_of_nonneg_right (rhoCoset_le_rhoSet (h.mono inf_le_left) hs _) (gaussianWeight_pos ..).le

/-- `ρ_s(L) ≤ ρ_s(M) ρ_s(L/M)` for a primitive sublattice `M` (RS24, Lemma 2.3). -/
theorem _root_.QL.IsSaturated.gaussianMass_le_mul (hM : IsSaturated M L) (h : IsDiscreteLattice L) (hs : 0 < s) :
    gaussianMass s (L : Set F) ≤ gaussianMass s (M : Set F) * gaussianMass s (quotientLattice M L : Set F) := by
  simpa only [Submodule.orthogonal_orthogonal, show L ⊓ _ = M from hM.satOf_eq, mul_comm] using!
    h.gaussianMass_le_mul_proj hs (linearSpan M)ᗮ (hM.isLat_along h)

/-- `ρ_{1/s}(L^*) ≤ ρ_{1/s}(M^*) ρ_{1/s}((L/M)^*)` for a primitive sublattice `M` (MP13, Lemma 2.6). -/
theorem _root_.QL.IsSaturated.gaussianMass_dual_le_mul (hM : IsSaturated M L) (h : IsDiscreteLattice L) (hs : 0 < s) :
    gaussianMass s⁻¹ (dual L : Set F) ≤
      gaussianMass s⁻¹ (dual M : Set F) * gaussianMass s⁻¹ (dual (quotientLattice M L) : Set F) := by
  have sub := h.mono hM.le
  have quot := hM.isLat_along h
  have := hM.gaussianMass_le_mul h hs
  rw [gaussianMass_eq_dual h hs, gaussianMass_eq_dual sub hs, gaussianMass_eq_dual quot hs, mul_mul_mul_comm,
    div_mul_div_comm, ← pow_add, add_comm, hM.rk_along_add h, ← hM.covol_eq_mul h] at this
  exact le_of_mul_le_mul_left this (div_pos (pow_pos hs _) h.covol_pos)

end QL.Euclid

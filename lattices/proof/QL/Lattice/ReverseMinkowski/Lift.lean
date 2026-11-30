/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.ReverseMinkowski.Density
import QL.Lattice.Euclid.Section
import QL.Lattice.ReverseMinkowski.Subspace

/-! # The lift of a weakly stable lattice

The induction on the dimension in the proof of [LRR26, Theorem 1.1]. It carries the properties `IsLift` in place of the
density, and is written for the lattice `L = Λ*`, of any rank: `(Π_{U^⊥} Λ)* = L ∩ U^⊥`. -/

public section

namespace QL.ReverseMinkowski

open Real MeasureTheory Euclid
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {L : Submodule ℤ V}

omit [MeasurableSpace V] [BorelSpace V] in
/-- A linear form splits along `V = U ⊕ U^⊥`. -/
private theorem inner_add_orthogonal {U : Submodule ℝ V} (a : V) (x : U) (y : Uᗮ) :
    ⟪a, x + y⟫_ℝ = ⟪U.orthogonalProjectionOnto a, x⟫_ℝ + ⟪Uᗮ.orthogonalProjectionOnto a, y⟫_ℝ := by
  simp only [inner_add_right, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

/-- The sum of independent vectors in `U` and in `U^⊥`. Moment generating functions and characters are products; for
`w ≠ 0` in `L` the first factor vanishes unless `w` lies in `U^⊥`, and then the second one does. -/
private theorem IsLift.add_orthogonal {U : Submodule ℝ V} {M : Submodule ℤ U} {μ : Measure U} {ν : Measure Uᗮ}
    (hμ : IsLift M μ) (hν : IsLift (cut Uᗮ L) ν) (proj_mem : ∀ w ∈ L, U.orthogonalProjectionOnto w ∈ M) :
    IsLift L ((μ.prod ν).map fun p => (p.1 + p.2 : V)) := by
  have := hμ.prob
  have := hν.prob
  have sum_meas : Measurable fun p : U × Uᗮ => (p.1 + p.2 : V) := by fun_prop
  refine ⟨inferInstance, fun a => ?_, fun w hw h0 => ?_⟩
  · rw [lintegral_map (by fun_prop) sum_meas, U.norm_sq_eq_add_norm_sq_projection a]
    simp only [id, inner_add_orthogonal, mul_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
    exact (lintegral_prod_mul (by fun_prop) (by fun_prop)).trans_le (mul_le_mul' (hμ.subgauss _) (hν.subgauss _))
  · have continuous : Continuous fun x => ee ⟪w, x⟫_ℝ := by
      simp only [ee_eq_exp]
      fun_prop
    rw [integral_map sum_meas.aemeasurable continuous.aestronglyMeasurable]
    simp only [inner_add_orthogonal, AddChar.map_add_eq_mul]
    rw [integral_prod_mul (fun x : U => ee ⟪_, x⟫_ℝ) fun y : Uᗮ => ee ⟪_, y⟫_ℝ, mul_eq_zero]
    by_cases perp : w ∈ Uᗮ
    · rw [Uᗮ.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w, perp⟩]
      exact .inr (hν.integral_ee ⟨w, perp⟩ hw (by simpa using h0))
    · exact .inl (hμ.integral_ee _ (proj_mem w hw) (Submodule.orthogonalProjectionOnto_eq_zero_iff.not.2 perp))

omit [MeasurableSpace V] [BorelSpace V] in
/-- The projection of `L` to a lattice subspace `U` of `L*` lies in `(L* ∩ U)*`. -/
private theorem proj_mem_dual_cut {U : Submodule ℝ V} (full : linearSpan (cut U (dual L)) = ⊤) {w : V} (hw : w ∈ L) :
    U.orthogonalProjectionOnto w ∈ dual (cut U (dual L)) :=
  mem_dual.2 ⟨full.ge trivial, fun v hv => by
    rw [U.inner_orthogonalProjectionOnto_eq_of_mem_right, real_inner_comm]
    exact (mem_dual.1 hv).2 w hw⟩

omit [MeasurableSpace V] [BorelSpace V] in
/-- A section of a weakly stable lattice is weakly stable. -/
private theorem stable_cut (h : IsDiscreteLattice L) (stable : ∀ W ≤ L, 1 ≤ covolume W) (U : Submodule ℝ V) :
    ∀ W ≤ cut U L, 1 ≤ covolume W := fun W hW => by
  rw [← (isometric_subtype (IsDiscreteLattice.mono hW)).covol_eq]
  exact stable _ (by rintro _ ⟨x, hx, rfl⟩; exact hW hx)

/-- [LRR26, Theorem 1.1 and Corollary 1.5], for the dual of the weakly stable lattice `L`. -/
theorem exists_isLift (h : IsDiscreteLattice L) (stable : ∀ W ≤ L, 1 ≤ covolume W) : ∃ μ, IsLift L μ := by
  induction dim : Module.finrank ℝ V using Nat.strong_induction_on generalizing V with | _ n ih => ?_
  rcases eq_or_ne L ⊥ with rfl | h0
  · exact ⟨.dirac 0, inferInstance, fun a => by simp; positivity, fun w hw ne => absurd hw ne⟩
  have dense : covolume (dual L) ≤ 1 := by
    rw [IsDiscreteLattice.covol_dual_eq]
    exact div_le_one_of_le₀ (stable L le_rfl) h.covol_pos.le
  obtain ⟨U, U_ne, full, A, hA, cov⟩ := exists_subspace h.isLat_dual (h.dual_ne_bot h0) dense
  obtain ⟨μ, hμ⟩ := exists_isLift_dual inferInstance full hA cov
  have smaller : Module.finrank ℝ Uᗮ < n := by
    have := U.finrank_add_finrank_orthogonal
    have := Submodule.finrank_eq_zero.not.2 U_ne
    omega
  obtain ⟨ν, hν⟩ := ih _ smaller (L := cut Uᗮ L) inferInstance (stable_cut h stable _) rfl
  exact ⟨_, hμ.add_orthogonal hν fun _ => proj_mem_dual_cut full⟩

end QL.ReverseMinkowski

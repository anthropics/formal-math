/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Lattice.Data.Basis
import QL.Lattice.Gauss.Law.Basic
public import PaperDetails.Common.NearGaussian
public import PaperDetails.Common.Laws

/-! # Discrete Gaussians on the lattice of the columns of a rational matrix -/

public section

namespace QL.Common

open Matrix Euclid

variable {d n : ℕ} {B : RatMatrix d n}

/-- The law of a sample `v ∈ L + c` of `D_(L+c,s)`, for a basis `B`. -/
noncomputable def cosetLaw (B : RatMatrix d n) (c : RatVector d) (s : ℝ) : PMF (RatVector d) :=
  (gaussianLaw fun z : Fin n → ℤ => ‖toSpace (B *ᵥ ratV z + c)‖ ^ 2 / s ^ 2).map fun z => B *ᵥ ratV z + c

variable {c : RatVector d} {s ε : ℝ}

theorem HasIndependentColumns.cosetLaw_map_pt (h : HasIndependentColumns B) (hs : 0 < s) (c : RatVector d) :
    (cosetLaw B c s).map toSpace = QL.cosetLaw (latticeOf B) s (toSpace c) := by
  simpa only [cosetLaw, PMF.map_comp, Function.comp_def, map_add toSpace] using
    map_gaussianLaw_listed_add (isLat_latP B) hs (h.isBasis).toBasis.equivFun.symm.toEquiv h.coe_basis_symm
      (toSpace c)

theorem HasIndependentColumns.gaussPr_eq (h : HasIndependentColumns B) (hs : 0 < s) (c : RatVector d)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    gaussianProbability s {y | y - toSpace c ∈ latticeOf B} A = (cosetLaw B c s).prob {v | toSpace v ∈ A} := by
  rw [gaussianProbability, gaussianMass_sub_mem, ← pr_cosetLaw_eq_div (isLat_latP B) hs]
  exact (congrArg (·.prob A) (h.cosetLaw_map_pt hs c).symm).trans (PMF.pr_map ..)

theorem HasIndependentColumns.nearGauss_iff (h : HasIndependentColumns B) (hs : 0 < s)
    {μ : PMF (Option (RatVector d))} :
    NearGaussian B c s ε μ ↔ μ.totalVariation ((cosetLaw B c s).map some) ≤ ε := by
  simp only [NearGaussian, h.gaussPr_eq hs]
  refine ⟨fun H => PMF.tv_le_of_pr _ _ fun E => ?_, fun H A => (le_of_eq ?_).trans ((μ.abs_pr_sub_le_tv _
    {a | ∃ v ∈ a, toSpace v ∈ A}).trans H)⟩
  · have key (E : Set (Option (RatVector d))) (hE : none ∉ E) :
        |μ.prob E - ((cosetLaw B c s).map some).prob E| ≤ ε := by
      convert H (toSpace '' (some ⁻¹' E)) using 3
      · congr 1
        ext (_ | v) <;> simp [hE]
      · simp [Set.preimage]
    by_cases hE : none ∈ E
    · linarith [(abs_le.1 (key Eᶜ fun e => e hE)).1, μ.pr_compl E, ((cosetLaw B c s).map some).pr_compl E]
    · linarith [(abs_le.1 (key E hE)).2]
  · simp [Set.preimage]

end QL.Common

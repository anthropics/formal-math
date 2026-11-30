/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Ideal.Basic
public import QL.Lattice.Gauss.Op.Conv
import QL.NumberField.Real.Span

/-! # The discrete Gaussians `D_{I,r}` on ideals -/

public section

namespace QL.NumberFields

open NumberField Module MeasureTheory Euclid

variable {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} {r : ℝ}

theorem map_idealAt (hr : 0 < r) (w : RealAlgebra K) :
    (idealAt I r w).map ι₀ = (cosetLaw (lat I) r (-w)).map (w + ·) := by
  rw [idealAt, PMF.map_comp, Function.comp_def, map_gaussianLaw_listed (isLat_lat I) hr (latEquiv I) coe_latEquiv,
    cosetLaw, neg_neg, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun a => (add_add_neg_cancel'_right w _).symm)

/-! ## Samples in the coordinates of a basis -/

variable {n : ℕ}

omit [NumberField K] in
theorem emb_sum_zsmul (b : Fin n → K) (z : Fin n → ℤ) :
    (ι₀ (∑ i, z i • b i) : RealAlgebra K) = ∑ i, z i • ι₀ (b i) := by simp

theorem spanAt_eq (b : Fin n → K) (r : ℝ) (w : RealAlgebra K) :
    spanAt b r w = (coordLaw (fun i => (ι₀ (b i) : RealAlgebra K)) r w).map fun z => ∑ i, z i • b i := by
  simp only [spanAt, coordLaw, emb_sum_zsmul]

variable {b : Fin (finrank ℚ K) → K}

private theorem map_emb_spanAt (hb : LinearIndependent ℚ b) (hr : 0 < r) (w : RealAlgebra K) :
    (spanAt b r w).map ι₀ =
      (latticeGaussian (Submodule.span ℤ (Set.range fun i => (ι₀ (b i) : RealAlgebra K))) r w).map Subtype.val := by
  have indep := linearIndependent_emb.2 hb
  rw [spanAt_eq, PMF.map_comp, Function.comp_def, funext (emb_sum_zsmul b)]
  exact map_gaussianLaw_listed (Euclid.isLat_span indep) hr (isBasis_spannedLattice indep).point
    (isBasis_spannedLattice indep).coe_point w

theorem idealAt_eq_spanAt (hb : IsIdealBasis I b) (hr : 0 < r) (w : RealAlgebra K) : idealAt I r w = spanAt b r w := by
  refine PMF.ext_real fun x => ?_
  rw [← PMF.real_map_of_injective _ emb_injective, ← PMF.real_map_of_injective (spanAt ..) emb_injective,
    map_emb_spanAt hb.indep hr, map_idealAt hr, cosetLaw_eq, PMF.map_comp, neg_neg,
    ← spannedLattice, (IsIdealBasis.isBasis_lat hb).spannedLattice_eq]
  congr 2
  exact funext fun y => add_add_neg_cancel'_right ..

end QL.NumberFields

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Filtration.Degree
public import QL.Lattice.Slope.Scale
import QL.Lattice.Euclid.Sub.Submodular

/-! # The parts of P01 Theorem 10.7 on maps and on sublattices that are not primitive, for `𝓞 = ℤ` -/

public section

namespace QL.Euclid

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X W Y : Submodule ℤ F}
  {t : ℝ}

/-- P01 Theorem 10.7 (b) for `𝓞 = ℤ`, first assertion: it holds for the saturation of `Y`. -/
theorem le_ge (h : IsDiscreteLattice X) (hY : Y ≤ X) (ht : (t : EReal) ≤ (degree (h.mono hY)).muMin) :
    Y ≤ ((degree h).ge t).1 := by
  refine (le_satOf hY).trans ((degree h).le_ge ((degree h).le_muMinOn_iff_deg.2 fun W _ le => ?_))
  have between : Y ⊔ W.1 ≤ (satOf X Y).1 := sup_le (le_satOf hY) le
  have lat := h.mono (satOf X Y).2.le
  have rank : latticeRank (Y ⊔ W.1) = latticeRank (satOf X Y).1 :=
    (lat.rk_mono between).antisymm ((h.rk_satOf hY).trans_le ((lat.mono between).rk_mono le_sup_left))
  have index := lat.deg_eq_sub_log_relIndex between rank
  have quotient : t * ((latticeRank Y : ℝ) - latticeRank (Y ⊓ W.1)) ≤ deg Y - deg (Y ⊓ W.1) :=
    (degree (h.mono hY)).le_muMinOn_iff_deg.1 ht ⟨_, W.2.inf_left hY⟩ bot_le le_top
  have submodular := h.log_covol_inf_add_sup_le hY W.2 (-t)
  simp only [degree_rk, degree_deg, deg, rank] at *
  linarith [Real.log_natCast_nonneg ((Y ⊔ W.1).toAddSubgroup.relIndex (satOf X Y).1.toAddSubgroup)]

/-- P01 Theorem 10.7 (b) for `𝓞 = ℤ`: `deg W - t rk W` is maximal at `X^{≥ t}` among all sublattices. -/
theorem deg_sub_le_ge (h : IsDiscreteLattice X) (hW : W ≤ X) (t : ℝ) :
    deg W - t * latticeRank W ≤ deg ((degree h).ge t).1 - t * latticeRank ((degree h).ge t).1 := by
  have saturated := (degree h).deg_sub_le_ge t (satOf X W)
  simp only [degree_rk, degree_deg, h.rk_satOf hW] at saturated
  linarith [h.deg_le_satOf hW]

/-- P01 Theorem 10.7 (b) for `𝓞 = ℤ`: `X^{≥ t}` is the largest point of maximum. -/
theorem le_ge_of_deg_sub_eq (h : IsDiscreteLattice X) (hW : W ≤ X)
    (ht : deg ((degree h).ge t).1 - t * latticeRank ((degree h).ge t).1 ≤ deg W - t * latticeRank W) :
    W ≤ ((degree h).ge t).1 := by
  refine (le_satOf hW).trans ((degree h).le_ge_of_deg_sub_eq (w := satOf X W) ?_)
  simp only [degree_rk, degree_deg, h.rk_satOf hW]
  linarith [h.deg_le_satOf hW]

/-- An isometry of `X` onto itself keeps `X^{≥ t}`, by transport of ranks and degrees. -/
theorem linearImage_ge_eq (h : IsDiscreteLattice X) (f : F →ₗ[ℝ] F) (hm : linearImage f X = X)
    (hf : ∀ x ∈ linearSpan X, ‖f x‖ = ‖x‖) (t : ℝ) :
    linearImage f ((degree h).ge t).1 = ((degree h).ge t).1 := by
  have image {Y} (hY : IsDiscreteLattice Y) (onto : linearImage f X = Y) :
      linearImage f ((degree h).ge t).1 = ((degree hY).ge t).1 := by
    subst onto
    exact congrArg Subtype.val ((isoLinearImage h hf hY).map_ge t)
  exact image h hm

end QL.Euclid

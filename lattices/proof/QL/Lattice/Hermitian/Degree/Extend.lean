/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Extension
public import QL.Lattice.Hermitian.Degree.TopPower
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import QL.Lattice.Hermitian.Module.Adapted
import QL.NumberField.Place.Above
import QL.NumberField.Place.Span
import QL.NumberField.Ideal.Basic

/-! # Extension of scalars (P01, text after Definition 10.4) -/

public section

namespace QL

open Matrix NumberField Module

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] (E' : Type) [Field E'] [Algebra E E'] {ι κ : Type}

private theorem extendMod_iSup {σ : Sort*} (X : σ → Submodule (𝓞 E) (ι → E)) :
    extendMod E' (⨆ i, X i) = ⨆ i, extendMod E' (X i) := by
  rw [Submodule.iSup_eq_span, extendMod_span, Set.image_iUnion, Submodule.span_iUnion]
  rfl

variable {E'} [Fintype ι] {X : Submodule (𝓞 E) (ι → E)}

/-- PAPER. After P01 Definition 10.4: the metric at a place above `v` extends `h_v`. -/
theorem Metric.sqAt_extend (h : Metric E ι 𝕜) (w : Place E' 𝕜) (x : ι → E) :
    (h.extend E').squaredNormAt w (fun i => algebraMap E E' (x i)) = h.squaredNormAt (w.below E) x := rfl

theorem rk_extendMod : moduleRank (extendMod E' X) = moduleRank X := by
  rw [moduleRank, extendMod, Submodule.span_span_of_tower]
  exact finrank_spanAt X (algebraMap E E')

instance (M : HermitianLattice E ι 𝕜) [M.Full] : (M.extend E').Full :=
  ⟨Submodule.eq_top_of_finrank_eq (rk_extendMod.trans (M.rk_eq_card.trans (finrank_fintype_fun_eq_card E').symm))⟩

variable [NumberField E] [NumberField E']

omit [Fintype ι] in
private theorem extendMod_idealLine (𝔞 : FractionalIdealOf E) (x : ι → E) :
    extendMod E' (idealLine 𝔞 x) = idealLine (𝔞.extendedHom E' (𝓞 E')) fun i => algebraMap E E' (x i) := by
  rw [idealLine, idealLine, FractionalIdeal.coe_extendedHom_eq_span, Submodule.map_span, extendMod, Submodule.map_coe,
    Set.image_image, Set.image_image]
  congr 2
  ext
  simp

private theorem IsPseudoBasis.extend {𝔞 : κ → FractionalIdealOf E} {e : κ → ι → E} (b : IsPseudoBasis X 𝔞 e) :
    IsPseudoBasis (extendMod E' X) (fun k => (𝔞 k).extendedHom E' (𝓞 E')) fun k i => algebraMap E E' (e k i) :=
  ⟨fun k => (FractionalIdeal.extendedHom_eq_zero_iff ..).not.2 (b.ne k),
    linearIndependent_algebraMap_comp_iff.2 b.indep, by simp only [b.eq, extendMod_iSup, extendMod_idealLine]⟩

/-- After P01 Definition 10.4: the degree is invariant under extension of scalars. -/
theorem Metric.deg_extend [AllPlaces E 𝕜] [AllPlaces E' 𝕜] (h : Metric E ι 𝕜) (hX : X.FG) :
    (h.extend E').degree (extendMod E' X) = h.degree X := by
  obtain ⟨𝔞, e, b⟩ := exists_isPseudoBasis hX
  have hd (w) : (h.extend E').gramDeterminant w (fun k i => algebraMap E E' (e k i)) =
      h.gramDeterminant (w.below E) e := rfl
  rw [b.extend.deg_eq, b.deg_eq, ← finrank_mul_finrank ℚ E E']
  simp only [hd, mean_below fun v => Real.log (h.gramDeterminant v e), absNorm_extend, Rat.cast_pow, Real.log_pow,
    ← Finset.mul_sum, Nat.cast_mul]
  rw [← mul_neg, mul_comm (finrank ℚ E : ℝ), mul_div_mul_left _ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]

/-- PAPER. After P01 Definition 10.4: the degree of a lattice is invariant under extension of scalars. -/
theorem HermitianLattice.deg_extend [AllPlaces E 𝕜] [AllPlaces E' 𝕜] (M : HermitianLattice E ι 𝕜) :
    (M.extend E').deg = M.deg :=
  M.metric.deg_extend M.finitelyGenerated

/-- The extension of a saturated submodule is saturated. -/
theorem HermitianLattice.isSat_extend (M : HermitianLattice E ι 𝕜) (W : M.Saturated) :
    (M.extend E').IsSaturated (extendMod E' W.1) := by
  obtain ⟨𝔞, e, b, h⟩ := M.exists_isPseudoBasis_chain (IsChain.singleton (a := W))
  rw [h W rfl]
  simp only [extendMod_iSup, extendMod_idealLine]
  exact IsPseudoBasis.isSat_iSup (M := (M.extend E')) b.extend _

theorem extendMod_directSumOfIdeals_one :
    extendMod E' (directSumOfIdeals fun _ : ι => (1 : FractionalIdealOf E)) = directSumOfIdeals fun _ => 1 := by
  classical
  rw [(isPseudoBasis_directSumOfIdeals fun _ => one_ne_zero).extend.eq,
    (isPseudoBasis_directSumOfIdeals fun _ => one_ne_zero).eq]
  exact iSup_congr fun i => congrArg₂ _ (map_one _)
    (funext fun j => Pi.apply_single (fun _ => algebraMap E E') (fun _ => map_zero _) i 1 j |>.trans (by rw [map_one]))

end QL

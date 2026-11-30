/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Pair.Reduced
public import QL.Gauss.Form.Basic
import QL.Gauss.Form.Tail
import QL.Gauss.Int.Basic
import QL.Num.Logs.Basic
import QL.Gauss.Schmidt.Mass
import QL.Gauss.Form.Hyperplane
import QL.LinAlg.Form.Rational
import QL.Gauss.Form.Moment
import QL.Prob.Tail.Span
import QL.LinAlg.Matrix.Inverse

/-! # The Gaussian distribution on a lattice: the lemmas of Appendix A without coordinates

In the coordinates of a basis, `𝒟_{L,s}` is the distribution `formLaw` of the form `s⁻² b` on `ℤ^r` (`law_eq_map`), and
the dual form is `s² b` (`pair_coordForm_inv`). -/

public section

namespace QL.Pair

open Matrix Real LinearMap.BilinForm

variable {ι : Type} {r ν d : ℕ} {S : Matrix ι ι ℚ} {L : Submodule ℤ (ι → ℚ)} {e : Fin r → ι → ℚ} {sSq : ℚ}

variable [Fintype ι]

/-- The form `s⁻² b` in the coordinates of the basis `e`. -/
noncomputable abbrev coordForm (S : Matrix ι ι ℚ) (e : Fin r → ι → ℚ) (sSq : ℚ) : Matrix (Fin r) (Fin r) ℝ :=
  (sSq : ℝ)⁻¹ • (gramOn S.bilin e).map (Rat.cast : ℚ → ℝ)

/-- The coordinates `b(e_k, v)` of `v` with respect to the dual basis. -/
@[expose] def co (S : Matrix ι ι ℚ) (e : Fin r → ι → ℚ) (v : ι → ℚ) (k : Fin r) : ℝ := (S.bilin (e k) v : ℚ)

/-! ## Coordinates -/

theorem quad_coordForm (z : Fin r → ℤ) :
    quad (coordForm S e sSq) (fun i => (z i : ℝ) - (0 : Fin r → ℝ) i) = (quad S (latticePoint e z) : ℚ) / sSq := by
  simp only [Pi.zero_apply, sub_zero, map_smul, Pi.smul_apply, ← quad_gram, div_eq_inv_mul]
  exact congrArg _ ((congrArg _ (castVec_intCast (Rat.castHom ℝ) z).symm).trans (quad_map (Rat.castHom ℝ) ..))

theorem dotProduct_co (z : Fin r → ℤ) (v : ι → ℚ) :
    (fun i => (z i : ℝ)) ⬝ᵥ co S e v = (S.bilin (latticePoint e z) v : ℚ) := by
  simp only [bilin_apply, latticePoint_apply, sum_dotProduct, smul_dotProduct]
  simp [dotProduct, co, bilin_apply]

theorem co_sub (v w : ι → ℚ) : co S e (v - w) = co S e v - co S e w := by
  ext
  simp [co, bilin_apply, mulVec_sub]

/-- `co` gives the coordinates with respect to the dual basis. -/
theorem co_latPoint_dualFam (hS : S.PosDef) (he : IsBasis e L ℚ) (w : Fin r → ℤ) :
    co S e (latticePoint (S.bilin.dualFamily e) w) = fun i => (w i : ℝ) := by
  ext k
  rw [co, hS.isSymm.bilin_comm, ← dotProduct_co]
  simp [co, pair_dualFam hS he.indep, dotProduct, apply_ite]

theorem posDef_coordForm (hS : S.PosDef) (he : IsBasis e L ℚ) (hs : 0 < sSq) : (coordForm S e sSq).PosDef :=
  (Matrix.posDef_map_ratCast_iff.2 (hS.isInner.posDef he.indep)).smul (by positivity)

section Dual

variable (hS : S.PosDef) [L.IsLattice ℚ] (he : IsBasis e L ℚ)
include hS he

/-- The inverse of the Gram matrix is the form `b` in the coordinates `b(e_k, ·)`. -/
private theorem pair_gram_inv (v w : ι → ℚ) :
    (gramOn S.bilin e)⁻¹.bilin (fun k => S.bilin (e k) v) (fun k => S.bilin (e k) w) = S.bilin v w := by
  have unit : IsUnit (gramOn S.bilin e).det := (hS.isInner.posDef he.indep).isUnit_det
  conv_rhs => rw [← sum_coords unit (he.span_eq_top.ge trivial : w ∈ _), hS.isSymm.bilin_comm, apply_sum_smul]
  exact dotProduct_comm (fun k => S.bilin (e k) v) _

private theorem pair_co (v w : ι → ℚ) :
    ((gramOn S.bilin e).map (Rat.cast : ℚ → ℝ))⁻¹.bilin (co S e v) (co S e w) = (S.bilin v w : ℚ) := by
  rw [← Rat.coe_castHom, Matrix.inv_map_ringHom, ← pair_gram_inv hS he]
  exact Matrix.bilin_map (Rat.castHom ℝ) _ (fun k => S.bilin (e k) v) fun k => S.bilin (e k) w

/-- The dual of `s⁻² b`, in the coordinates `co`. -/
theorem pair_coordForm_inv (hs : 0 < sSq) (v w : ι → ℚ) :
    (coordForm S e sSq)⁻¹.bilin (co S e v) (co S e w) = sSq * (S.bilin v w : ℚ) := by
  rw [Matrix.inv_smul_of_ne (by positivity), inv_inv, ← pair_co hS he, bilin_apply, smul_mulVec, dotProduct_smul]
  rfl

theorem quad_coordForm_inv (hs : 0 < sSq) (v : ι → ℚ) :
    quad (coordForm S e sSq)⁻¹ (co S e v) = sSq * (quad S v : ℚ) :=
  pair_coordForm_inv hS he hs v v

variable [DecidableEq ι]

/-- `ρ_{2/s}(L^♯ ∖ 0)` in the coordinates of the dual basis. -/
theorem dualMass_eq (hs : 0 < sSq) : dualMass S L sSq = formMass ((4 : ℝ)⁻¹ • (coordForm S e sSq)⁻¹) 0 - 1 := by
  have dual : IsBasis (S.bilin.dualFamily e) (sharp S L) ℚ := isBasis_sharp_dualFam hS he
  have ne_zero_iff (w : Fin r → ℤ) : w ≠ 0 ↔ (dual.point w).1 ≠ 0 := by simp
  let nonzero : {w : Fin r → ℤ // w ≠ 0} ≃ {y // y ∈ sharp S L ∧ y ≠ 0} :=
    (dual.point.toEquiv.subtypeEquiv ne_zero_iff).trans (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ sharp S L) (· ≠ 0))
  have posDef : ((4 : ℝ)⁻¹ • (coordForm S e sSq)⁻¹).PosDef := (posDef_coordForm hS he hs).inv.smul (by norm_num)
  rw [formMass_zero_sub_one posDef, dualMass, ← gaussianSum_equiv nonzero]
  refine congrArg _ (funext fun w => ?_)
  rw [map_smul, Pi.smul_apply, smul_eq_mul, ← co_latPoint_dualFam hS he, quad_coordForm_inv hS he hs,
    mul_comm (sSq : ℝ), inv_mul_eq_div, ← dual.coe_point]
  rfl

/-- Lemma A.6 (a) for the width `s/2`, where `s² = a² R` and `R` bounds the squared Gram-Schmidt norms of a basis. -/
theorem one_add_dualMass_le {aSq RSq : ℚ} (ha : (4 : ℝ) ≤ aSq) (hR : 0 < RSq)
    (le : ∀ i, gsSq (gramOn S.bilin e) i ≤ RSq) :
    1 + dualMass S L (aSq * RSq) ≤ (1 + 2.01 * exp (-π * aSq / 4)) ^ r := by
  have a_pos : 0 < aSq := Rat.cast_pos.1 (four_pos.trans_le ha)
  have half_sq : √(aSq / 4 : ℝ) ^ 2 = aSq / 4 := sq_sqrt (by positivity)
  have narrow : ((4 : ℝ) • coordForm S e (aSq * RSq)).PosDef := (posDef_coordForm hS he (by positivity)).smul four_pos
  have smooth (i : Fin r) : √(aSq / 4 : ℝ) ^ 2 * gsSq ((4 : ℝ) • coordForm S e (aSq * RSq)) i ≤ 1 :=
    calc √(aSq / 4 : ℝ) ^ 2 * gsSq ((4 : ℝ) • coordForm S e (aSq * RSq)) i
        = (gsSq (gramOn S.bilin e) i : ℚ) / RSq := by
          rw [half_sq, gsSq_smul four_ne_zero, gsSq_smul (by positivity), ← Rat.coe_castHom, gsSq_map]
          simp only [Rat.coe_castHom, Rat.cast_mul]
          field_simp
      _ ≤ 1 := div_le_one_of_le₀ (Rat.cast_le.2 (le i)) (by positivity)
  calc 1 + dualMass S L (aSq * RSq) = formMass ((4 : ℝ) • coordForm S e (aSq * RSq))⁻¹ 0 := by
        rw [dualMass_eq hS he (by positivity), add_sub_cancel, Matrix.inv_smul_of_ne four_ne_zero]
    _ ≤ (1 + 2.01 * exp (-π * √(aSq / 4 : ℝ) ^ 2)) ^ r :=
        formMass_inv_le_of_gsSq narrow (one_le_sqrt.2 (by linarith)) smooth
    _ = (1 + 2.01 * exp (-π * aSq / 4)) ^ r := by rw [half_sq, mul_div_assoc]

end Dual

/-! ## The distribution -/

variable (hS : S.PosDef) (he : IsBasis e L ℚ) (hs : 0 < sSq)
include hS he hs

theorem gaussSummable_law : GaussSummable fun y : L => ((quad S y : ℚ) / sSq : ℝ) := by
  rw [← gaussSummable_equiv he.point.toEquiv]
  simpa only [quad_coordForm, LinearEquiv.coe_toEquiv, he.coe_point] using
    gaussSummable_form (posDef_coordForm hS he hs) 0

/-- `𝒟_{L,s}` in the coordinates of a basis. -/
theorem law_eq_map : law S L sSq = (formLaw (coordForm S e sSq) 0).map he.point := by
  simp only [formLaw, quad_coordForm, ← he.coe_point]
  exact (gaussianLaw_map_equiv he.point.toEquiv (gaussSummable_law hS he hs)).symm

theorem law_real_equiv (z : Fin r → ℤ) : (law S L sSq).real (he.point z) = (formLaw (coordForm S e sSq) 0).real z := by
  rw [law_eq_map hS he hs, PMF.real_map_of_injective _ he.point.injective]

/-- `𝒟_{L,s}` is symmetric. -/
theorem map_neg_law : (law S L sSq).map Neg.neg = law S L sSq := by
  simpa only [law, Equiv.neg_apply, Submodule.coe_neg, quad_neg] using
    gaussianLaw_map_equiv (Equiv.neg L) (gaussSummable_law hS he hs)

/-- Norms: Lemma A.2 (b) for `A = 1` and `x = d` in the form of Remark A.3, as `s² (r + 2d) / π ≤ s_*²`. -/
private theorem pr_long_le : (law S L sSq).prob {y | radius r d sSq < len S y} ≤ exp (-d) := by
  have posDef : (coordForm S e sSq).PosDef := posDef_coordForm hS he hs
  have threshold : sSq / π * (r + 2 * d) ≤ sSq * (r + 2 * d) / 3 := by field_simp; nlinarith [pi_gt_three]
  have long (z : Fin r → ℤ) (hz : radius r d sSq < len S (latticePoint e z)) :
      (r + 2 * d) / π ≤ (quad S (latticePoint e z) : ℚ) / (sSq : ℝ) := by
    rw [le_div_iff₀ (by positivity), div_mul_comm, mul_comm]
    exact (mul_comm ..).trans_le (threshold.trans ((sqrt_lt_sqrt_iff (by positivity)).1 hz).le)
  rw [law_eq_map hS he hs, PMF.pr_map]
  calc _ ≤ (formLaw (coordForm S e sSq) 0).prob
          {z | (Fintype.card (Fin r) + 2 * d) / π ≤ quad (coordForm S e sSq) fun i => z i - (0 : Fin r → ℝ) i} := by
        simp only [quad_coordForm, Fintype.card_fin]
        exact PMF.pr_mono _ fun z hz => long z (he.coe_point z ▸ hz)
    _ ≤ formMass (coordForm S e sSq) 0 / formMass (coordForm S e sSq) 0 * exp (-d) :=
        formLaw_norm_tail_weak posDef d.cast_nonneg 0
    _ = exp (-d) := by rw [div_self (formMass_pos posDef 0).ne', one_mul]

/-- One of `ν` samples is long. -/
private theorem pr_exists_long_le :
    (PMF.pi fun _ : Fin ν => law S L sSq).prob {Y | ∃ j, radius r d sSq < len S (Y j)} ≤ ν * exp (-d) := by
  simpa only [Fintype.card_fin, Set.mem_ofPred_eq] using
    PMF.pr_pi_exists_le_card_mul fun _ : Fin ν => pr_long_le (d := d) hS he hs

variable [L.IsLattice ℚ]

/-- Lemma A.4 for `L`, `c = 0` and `v = θ u`. -/
theorem law_ex_exp (u : ι → ℚ) (θ : ℝ) : ((law S L sSq).HasEx fun y => exp (θ * (S.bilin y u : ℚ))) ∧
    (law S L sSq).expectation (fun y => exp (θ * (S.bilin y u : ℚ))) ≤
      exp (θ ^ 2 * (sSq * (quad S u : ℚ)) / (4 * π)) := by
  have posDef : (coordForm S e sSq).PosDef := posDef_coordForm hS he hs
  have linear (z : Fin r → ℤ) : (θ • co S e u) ⬝ᵥ (fun i => (z i : ℝ)) = θ * (S.bilin (he.point z) u : ℚ) := by
    rw [smul_dotProduct, dotProduct_comm, dotProduct_co, he.coe_point, smul_eq_mul]
  rw [law_eq_map hS he hs, PMF.HasEx.map_iff, PMF.ex_map_eq, ← quad_coordForm_inv hS he hs, ← quad_smul_vec]
  simpa only [PMF.HasEx, Pi.zero_apply, sub_zero, linear, mul_div_cancel_right₀ _ (formMass_pos posDef 0).ne'] using
    formLaw_ex_exp posDef (θ • co S e u) 0

/-- Inner products: Lemma A.2 (b) for the functional `b(·, χ)` with `‖χ‖² ≤ R`. -/
theorem pr_pair_ge {χ : ι → ℚ} {RSq : ℚ} (hR : 0 < RSq) (hχ : quad S χ ≤ RSq) : (law S L sSq).prob
    {y | (1 + √(2 * d)) ^ 2 / (2 * π) * (sSq * RSq) ≤ (S.bilin y χ : ℚ) ^ 2} ≤ exp (-d) := by
  have posDef : (coordForm S e sSq).PosDef := posDef_coordForm hS he hs
  have norm_le : quad (coordForm S e sSq)⁻¹ (co S e χ) ≤ sSq * RSq := by
    rw [quad_coordForm_inv hS he hs]
    gcongr
  rw [law_eq_map hS he hs, PMF.pr_map]
  simpa only [div_self (formMass_pos posDef 0).ne', one_mul, Pi.zero_apply, sub_zero, dotProduct_comm (co S e χ),
    dotProduct_co, Set.preimage_ofPred_eq, he.coe_point] using
      formLaw_linear_tail posDef (by positivity) norm_le d.cast_nonneg 0

variable [DecidableEq ι]

/-- Lemma A.6 (b) for `L`. -/
private theorem pr_subspace_le {W : Submodule ℚ (ι → ℚ)} (hW : W ≠ ⊤) :
    (law S L sSq).prob {y | y.1 ∈ W} ≤ (1 + dualMass S L sSq) / 2 := by
  obtain ⟨f, f_ne, le_ker⟩ := W.exists_le_ker_of_lt_top hW.lt_top
  let real : (Fin r → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ fun i => f (e i)
  have real_ne : real ≠ 0 := fun zero =>
    f_ne (LinearMap.ext_on_range he.span_eq_top fun i => by simpa [real] using LinearMap.congr_fun zero (Pi.single i 1))
  have in_ker (z : Fin r → ℤ) (hz : latticePoint e z ∈ W) : (fun i => (z i : ℝ)) ∈ LinearMap.ker real := by
    have value : ∑ i, z i • f (e i) = 0 := by
      simpa only [LinearMap.mem_ker, latticePoint_apply, map_sum, map_zsmul] using le_ker hz
    simp only [zsmul_eq_mul] at value
    simp only [real, LinearMap.mem_ker, Fintype.linearCombination_apply, smul_eq_mul]
    exact_mod_cast value
  rw [law_eq_map hS he hs, PMF.pr_map]
  calc _ ≤ (formLaw (coordForm S e sSq) 0).prob {z | (fun i => (z i : ℝ)) ∈ LinearMap.ker real} :=
        PMF.pr_mono _ fun z hz => in_ker z (he.coe_point z ▸ hz)
    _ ≤ 1 / 2 * formMass ((4 : ℝ)⁻¹ • (coordForm S e sSq)⁻¹) 0 :=
        formLaw_subspace_le (posDef_coordForm hS he hs) (mt LinearMap.ker_eq_top.1 real_ne)
    _ = (1 + dualMass S L sSq) / 2 := by rw [dualMass_eq hS he hs, add_sub_cancel, one_div, inv_mul_eq_div]

/-- Rank: a sample lies in a given proper subspace with probability at most `3/4`; there are `r` blocks of `4 d`
samples, and `(3/4)^(4d) ≤ e^(-d)`. -/
private theorem pr_not_spans (card : Fintype.card ι = r) (mass : dualMass S L sSq ≤ 1 / 2) (hν : r * (4 * d) ≤ ν) :
    (PMF.pi fun _ : Fin ν => law S L sSq).prob {Y | ¬ Spans Y} ≤ r * exp (-d) := by
  have rank : Module.finrank ℚ (ι → ℚ) = r := (Module.finrank_fintype_fun_eq_card ℚ).trans card
  have proper (W : Submodule ℚ (ι → ℚ)) (hW : W ≠ ⊤) : (law S L sSq).prob {y | y.1 ∈ W} ≤ 3 / 4 :=
    calc _ ≤ (1 + dualMass S L sSq) / 2 := pr_subspace_le hS he hs hW
      _ ≤ 3 / 4 := by linarith
  have block : (3 / 4 : ℝ) ^ (4 * d) ≤ exp (-d) := by logs
  calc _ ≤ Module.finrank ℚ (ι → ℚ) * (3 / 4 : ℝ) ^ (4 * d) :=
        PMF.pr_pi_span_ne_top_le _ (by norm_num) (fun _ => proper) (rank ▸ hν)
    _ ≤ r * exp (-d) := by rw [rank]; gcongr

/-- Proofs of 3.8 and 34.3: a tuple outside `𝒴 ∩ 𝒴'` has a long member, does not span, or lies in `bad`. -/
theorem one_sub_pr_tuples_le (card : Fintype.card ι = r) (mass : dualMass S L sSq ≤ 1 / 2) (hν : r * (4 * d) ≤ ν)
    {good bad : Set (Fin ν → L)} (cover : ∀ Y ∉ bad, (∀ j, len S (Y j) ≤ radius r d sSq) → Y ∈ good) :
    1 - (PMF.pi fun _ => law S L sSq).prob (tuples L S (radius r d sSq) ν ∩ good) ≤
      ν * exp (-d) + r * exp (-d) + (PMF.pi fun _ => law S L sSq).prob bad := by
  rw [← PMF.pr_compl]
  refine (PMF.pr_mono _ fun Y hY => ?_).trans ((PMF.pr_union_le ..).trans (add_le_add_left ((PMF.pr_union_le ..).trans
    (add_le_add (pr_exists_long_le hS he hs) (pr_not_spans hS he hs card mass hν))) _))
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_lt, not_not] at hn
  exact hY ⟨⟨hn.1.2, hn.1.1⟩, cover Y hn.2 hn.1.1⟩

end QL.Pair

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Degree.Additivity
public import QL.Lattice.Hermitian.Degree.Index
public import QL.Lattice.Hermitian.Degree.Covolume
public import QL.Lattice.Slope.Polygon
import QL.Lattice.Hermitian.Euclid.Quotient
import QL.Lattice.Reduce.Finite
import QL.NumberField.Ideal.Basic

/-! # The `Degree` of a lattice: P01 Lemma 10.10 and (Finiteness) of Lemma 10.5 -/

public section

namespace QL.HermitianLattice

open NumberField Module Matrix

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] {ι κ : Type} [Fintype ι] [Fintype κ]
  {X : Submodule (𝓞 E) (ι → E)} (M : HermitianLattice E ι 𝕜)

omit [AllPlaces E 𝕜] in
/-- The canonical map from `w / a` to `d / b`, for `a ⊆ w ∩ b`: its operator norm is at most one at every place. -/
private theorem exists_canonical [DecidableEq ι] {a w b : M.Saturated} (hw : a ≤ w) (hb : a ≤ b) (d : M.Saturated) :
    ∃ C : Matrix _ _ E, C * quotientMatrix a.span = quotientMatrix b.span ∧
      (M.subquotient a w).OpLe C (M.subquotient b d).metric fun _ => 1 :=
  (w.asLattice.opLe_pushForward (quotientMatrix_surjective b.span)).exists_pushForward (fun _ => zero_le_one)
    (quotientMatrix_surjective a.span) ((ker_quotientMatrix _).trans_le (Sat.span_le_span.2 hw))
    ((ker_quotientMatrix _).trans_le ((Sat.span_le_span.2 hb).trans (ker_quotientMatrix _).ge))

/-- Proof of P01 Lemma 10.10 (a): `deg (W / (W ∩ W')) ≤ deg (Y / W')`, by (Images) and (Index). -/
private theorem deg_subquotient_le [DecidableEq ι] {W W' : M.Saturated} (hW : ¬W ≤ W') :
    (M.subquotient (W ⊓ W') W).deg ≤ (M.subquotient W' (W ⊔ W')).deg := by
  obtain ⟨C, hC, h⟩ := M.exists_canonical (inf_le_left : W ⊓ W' ≤ W) inf_le_right (W ⊔ W')
  have injective : ∀ y ∈ (M.subquotient (W ⊓ W') W).carrierModule, C *ᵥ y = 0 → y = 0 :=
    eq_zero_of_mem_imageUnder hC fun x hx e =>
      (ker_quotientMatrix _).ge (Submodule.subset_span ⟨hx, W'.2.mem x (W.2.le hx) ((ker_quotientMatrix _).le e)⟩)
  set Q := M.subquotient (W ⊓ W') W
  set Q' := M.subquotient W' (W ⊔ W')
  have rk_left : Q.rank + QL.moduleRank (W.1 ⊓ W'.1) = _ := M.rk_subquotient_add inf_le_left
  have rk_right : Q'.rank + _ = _ := M.rk_subquotient_add le_sup_right
  have modular : QL.moduleRank (W.1 ⊓ W'.1) + QL.moduleRank (W ⊔ W').1 = QL.moduleRank W.1 + QL.moduleRank W'.1 :=
    M.rk_satOf (sup_le W.2.le W'.2.le) ▸ moduleRank_inf_add_sup W.1 W'.1
  have same_rk : QL.moduleRank (imageUnder C Q.carrierModule) = Q'.rank :=
    (rk_imageUnder injective).trans (show Q.rank = Q'.rank by omega)
  have ker_eq : Q.saturatedCut (LinearMap.ker C.mulVecLin) = ⊥ := le_bot_iff.1 fun y hy => injective y hy.1 hy.2
  have ne_top : (⊥ : Q.Saturated) ≠ ⊤ := fun e => hW fun x hx =>
    W'.2.mem x (W.2.le hx) (Sat.span_le_span.2 inf_le_right
      ((ker_quotientMatrix (W ⊓ W').span).le ((congrArg Subtype.val e).ge ⟨x, hx, rfl⟩)))
  have rk_pos : (0 : ℝ) < Q.rank :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero fun e => ne_top (Subtype.ext (moduleRank_eq_zero_iff.1 e).symm))
  have by_images : Q.deg ≤ Q'.metric.degree (imageUnder C Q.carrierModule) := by
    have slopes := Q.mu_quotient_le_mu_imageUnder (fun _ => one_pos) h (ker_eq ▸ ne_top)
    have rk_quot : (Q.quotient ⊥).rank = Q.rank := ((Q.rk_eq_add_quotient ⊥).trans (add_eq_right.2 moduleRank_bot)).symm
    have deg_quot : (Q.quotient ⊥).deg = Q.deg :=
      ((Q.deg_eq_add_quotient ⊥).trans (add_eq_right.2 Q.metric.deg_bot)).symm
    rw [ker_eq] at slopes
    change (Q.quotient ⊥).deg / (Q.quotient ⊥).rank ≤ _ at slopes
    rw [rk_quot, deg_quot, Metric.submoduleSlope, rk_imageUnder injective, Real.log_one, mean_const, add_zero] at slopes
    exact (div_le_div_iff_of_pos_right rk_pos).1 slopes
  have image_le : imageUnder C Q.carrierModule ≤ Q'.carrierModule :=
    ((imageUnder_imageUnder ..).trans (congrArg (imageUnder · W.1) hC)).trans_le
      (imageUnder_mono _ (le_sup_left (a := W) (b := W')))
  have by_index : Q'.metric.degree (imageUnder C Q.carrierModule) ≤ Q'.deg :=
    Q'.metric.deg_le_of_rk_eq Q'.finitelyGenerated image_le same_rk
  exact by_images.trans by_index

/-- P01 Lemma 10.10 (a); `W ⊔ W'` is the saturation of `W + W'`. -/
theorem deg_add_deg_le {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) (W W' : M.Saturated) :
    M.metric.degree W.1 + M.metric.degree W'.1 ≤ M.metric.degree (W ⊓ W').1 + M.metric.degree (W ⊔ W').1 := by
  classical
  by_cases hW : W ≤ W'
  · rw [inf_eq_left.2 hW, sup_eq_right.2 hW]
  linarith [M.deg_subquotient_le hW, M.deg_subquotient_add (inf_le_left : W ⊓ W' ≤ W),
    M.deg_subquotient_add (le_sup_right : W' ≤ W ⊔ W')]

/-- P01 Lemma 10.10 (b). -/
theorem neg_mean_log_le_deg_line {x : ι → E} (hx : x ∈ M.carrierModule) (h0 : x ≠ 0) :
    -(mean fun v => Real.log (M.metric.normAt v x)) ≤ M.metric.degree (M.line x).1 := by
  obtain ⟨𝔞, p, one_le⟩ := M.exists_isPair_line hx h0
  have norm_le : (FractionalIdeal.absNorm 𝔞 : ℝ) ≤ 1 :=
    mod_cast (absNorm_le_of_le one_ne_zero one_le).trans_eq (map_one _)
  have deg_eq : M.metric.degree (M.line x).1 = _ := (congrArg _ p.eq).trans (M.metric.deg_idealLine p.ne h0)
  have ideal_part : 0 ≤ -Real.log (FractionalIdeal.absNorm 𝔞) / finrank ℚ E :=
    div_nonneg (neg_nonneg.2 (Real.log_nonpos (absNorm_pos p.ne).le norm_le)) degree_pos.le
  linarith

/-- (Finiteness) of P01 Lemma 10.5 [Gra84, Lemma 1.15], for degrees at least `c`. -/
theorem finite_le_deg {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) (c : ℝ) :
    {W : M.Saturated | c ≤ M.metric.degree W.1}.Finite := by
  refine Set.Finite.of_injOn (f := fun W : M.Saturated => M.metric.euclid W.1) (fun W hW => ?_)
    (fun W _ W' _ e => le_antisymm (M.metric.realizes_emb.imageZ_le_iff.1 e.le)
      (M.metric.realizes_emb.imageZ_le_iff.1 e.ge))
    ((M.metric.realizes_emb.isLat M.finitelyGenerated).finite_covol_le
      (Real.exp (Fintype.card ι * |Real.log (intCovol E)| - c * finrank ℚ E)))
  refine ⟨(M.isSat_euclid W).le, (Real.log_le_iff_le_exp (M.metric.covol_pos (M.fg_of_le W.2.le))).1 ?_⟩
  have deg_ge := (le_div_iff₀ degree_pos).1 (hW.trans_eq (M.metric.deg_eq_covol (M.fg_of_le W.2.le)))
  have ring_part : (QL.moduleRank W.1 : ℝ) * Real.log (intCovol E) ≤ Fintype.card ι * |Real.log (intCovol E)| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _) |>.trans
      (mul_le_mul_of_nonneg_right (mod_cast moduleRank_le_card W.1) (abs_nonneg _))
  linarith

theorem degreeLaws : M.DegreeLaws where
  rk_bot := moduleRank_bot
  deg_bot := M.metric.deg_bot
  rk_strictMono _ _ h := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (Sat.span_le_span.2 h.le) fun h' => h.not_ge (Sat.span_le_span.1 h'))
  rk_modular a b := by
    rw [Sat.sup_eq, M.rk_satOf (sup_le a.2.le b.2.le), Sat.coe_inf, moduleRank_inf_add_sup]
  supermodular := M.deg_add_deg_le
  finite_le := M.finite_le_deg
  exists_rk g hg := by
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (hg : g ≤ finrank E M.span)
    refine ⟨M.saturatedCut (Submodule.span E (Set.range (M.span.subtype ∘ v))), (M.rk_intersection ?_).trans ?_⟩
    · exact Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (v i).2)
    · exact (finrank_span_eq_card (hv.map' _ M.span.ker_subtype)).trans (Fintype.card_fin g)

instance : DegreeFacts := ⟨degreeLaws⟩

@[simp] theorem degree_rk (W : M.Saturated) : M.degree.rk W = QL.moduleRank W.1 := rfl

@[simp] theorem degree_deg (W : M.Saturated) : M.degree.deg W = M.metric.degree W.1 := rfl

theorem degree_rk_top : M.degree.rk ⊤ = M.rank := rfl

theorem degree_deg_top : M.degree.deg ⊤ = M.deg := rfl

theorem degree_mu : M.degree.mu = M.slopeOfLattice := M.degree.mu_eq

theorem degree_slope_bot (W : M.Saturated) : M.degree.slope ⊥ W = M.metric.submoduleSlope W.1 := M.degree.slope_bot W

/-- Proof of P01 Lemma 10.6: by (Index) the slope of a nonzero sublattice is at most that of its saturation, so at most
`μ_max`. -/
theorem mu_le_muMax (hX : X ≤ M.carrierModule) (h0 : X ≠ ⊥) : (M.metric.submoduleSlope X : EReal) ≤ M.muMax := by
  have sat_ne : M.saturationOf X ≠ ⊥ :=
    fun e => h0 (le_bot_iff.1 ((le_satOf hX).trans_eq (congrArg Subtype.val e)))
  refine le_trans ?_ (M.degree.slope_le_muMaxOn (bot_lt_iff_ne_bot.2 sat_ne) le_top)
  rw [degree_slope_bot, EReal.coe_le_coe_iff, Metric.submoduleSlope, Metric.submoduleSlope, M.rk_satOf hX]
  exact div_le_div_of_nonneg_right (M.deg_le_satOf hX) (Nat.cast_nonneg _)

theorem deg_line_le_muMax {Y : M.Saturated} (hY : QL.moduleRank Y.1 = 1) : (M.metric.degree Y.1 : ℝ) ≤ M.muMax := by
  simpa [Metric.submoduleSlope, hY] using M.mu_le_muMax Y.2.le (moduleRank_eq_zero_iff.not.1 (hY.trans_ne one_ne_zero))

theorem deg_le_polygon (hX : X ≤ M.carrierModule) : M.metric.degree X ≤ M.polygon (QL.moduleRank X) :=
  (M.deg_le_satOf hX).trans (M.rk_satOf hX ▸ M.degree.deg_le_polygon (M.saturationOf X))

end QL.HermitianLattice

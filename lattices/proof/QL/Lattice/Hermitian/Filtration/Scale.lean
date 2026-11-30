/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Degree.Transport
import QL.Lattice.Hermitian.Metric.Quotient
import QL.NumberField.Place.Span

/-! # The slope inequality and the slope filtration (P01 Lemma 10.6, Theorem 10.7)

The steps that speak of ranks and degrees of saturated submodules only stand in `QL/Lattice/Slope`. -/

public section

namespace QL.HermitianLattice

open NumberField Matrix

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : HermitianLattice E ι 𝕜) {M' : HermitianLattice E κ 𝕜} {X : Submodule (𝓞 E) (ι → E)} {A : Matrix κ ι E}
  {u : Place E 𝕜 → ℝ} {t c : ℝ}

/-! ## Definition 10.4: maximal and minimal slope, semistability -/

/-- P01 Definition 10.4: `μ_max` is the greatest slope of a nonzero saturated submodule. -/
theorem muMax_eq_iSup : M.muMax = ⨆ W : M.Saturated, ⨆ (_ : W ≠ ⊥), (W.asLattice.slopeOfLattice : EReal) :=
  iSup_congr fun W => iSup_congr_Prop (by simp [bot_lt_iff_ne_bot]) fun _ => congrArg _ (M.degree_slope_bot W)

/-- P01 Definition 10.4: `μ_min` is the least slope of a nonzero quotient. -/
theorem muMin_eq_iInf [DecidableEq ι] :
    M.muMin = ⨅ W : M.Saturated, ⨅ (_ : W ≠ ⊤), ((M.quotient W).slopeOfLattice : EReal) :=
  iInf_congr fun W => iInf_congr_Prop (by simp [lt_top_iff_ne_top]) fun _ => congrArg _ (M.mu_quotient W).symm

/-- P01 Definition 10.4: semistability. -/
theorem semistable_iff : M.Semistable ↔ M.carrierModule ≠ ⊥ ∧ M.muMax = M.slopeOfLattice :=
  M.degree.semistableOn_iff_muMaxOn.trans
    (and_congr (bot_lt_iff_ne_bot.trans Sat.eq_bot_iff.not) (by rw [← degree_mu]; rfl))

/-- PAPER. P01, with Definition 10.4: the maximal slope of a nonzero lattice is a real number. -/
theorem exists_muMax_eq {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) (h : 1 ≤ M.rank) :
    ∃ t : ℝ, M.muMax = t := ⟨_, (M.degree.polygon_one h).symm⟩

variable {M} in
theorem muMax_of_rk_one (h : M.rank = 1) : M.muMax = M.deg := by
  rw [muMax, ← M.degree.polygon_one h.ge, ← degree_deg_top, ← Degree.polygon_top, degree_rk_top, h]

variable {M} in
/-- The polygon of a semistable lattice is a segment. -/
theorem Semistable.polygon_eq (h : M.Semistable) {g : ℕ} (hg : g ≤ M.rank) : M.polygon g = g * M.slopeOfLattice :=
  M.degree_mu ▸ Degree.Semistable.polygon_eq h hg

/-! ## P01 Lemma 10.6 -/

/-- PAPER. P01 Lemma 10.6. For the zero map `log ‖f‖_v = -∞`, and nothing is asked of `c`. -/
theorem eq_zero_of_slopes_mapNorm {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜)
    {M' : HermitianLattice E κ 𝕜} (hm : M.MapsTo A M') (h₁ : (t : EReal) ≤ M.muMin) (h₂ : M'.muMax < (t - c : ℝ))
    (hc : (∃ x ∈ M.carrierModule, A *ᵥ x ≠ 0) → (mean fun v => Real.log (M.operatorNorm A M'.metric v)) ≤ c) :
    ∀ x ∈ M.carrierModule, A *ᵥ x = 0 := by
  classical
  by_contra hne
  have hZ := M.saturatedCut_ker_ne_top (A := A).2 (by simpa using hne)
  have le_mu_quot : t ≤ (M.quotient (M.saturatedCut (LinearMap.ker A.mulVecLin))).slopeOfLattice :=
    (M.degree.le_muMinOn_iff.1 h₁ _ bot_le hZ.lt_top).trans_eq (M.mu_subquotient le_top).symm
  have by_images := M.mu_quotient_le_mu_imageUnder_operatorNorm A M'.metric hZ
  have image_le : imageUnder A M.carrierModule ≤ M'.carrierModule :=
    fun _ ⟨x, hx, e⟩ => (congrArg (· ∈ M'.carrierModule) e).mp (hm x hx)
  have by_index : M'.metric.submoduleSlope (imageUnder A M.carrierModule) < t - c :=
    EReal.coe_lt_coe_iff.1 ((M'.mu_le_muMax image_le fun e => hne fun x hx => (e.le ⟨x, hx, rfl⟩ :)).trans_lt h₂)
  linarith [hc (by simpa using hne)]

/-- P01 Lemma 10.6 with any bounds `u_v > 0` for the norms `‖f‖_v`. -/
theorem eq_zero_of_slopes (hm : M.MapsTo A M') (hu : ∀ v, 0 < u v) (hA : M.OpLe A M'.metric u)
    (h₁ : (t : EReal) ≤ M.muMin) (h₂ : M'.muMax < (t - c : ℝ)) (hc : (mean fun v => Real.log (u v)) ≤ c) :
    ∀ x ∈ M.carrierModule, A *ᵥ x = 0 :=
  M.eq_zero_of_slopes_mapNorm hm h₁ h₂ fun h0 => (hA.mean_log_operatorNorm_le hu h0).trans hc

/-! ## Theorem 10.7 (a), (b) -/

/-- `M^{≥ t}`. -/
noncomputable abbrev ge (t : ℝ) : M.Saturated := M.degree.ge t

section Scale

variable [DecidableEq ι]

/-- P01 Theorem 10.7 (a). -/
theorem existsUnique_ge (t : ℝ) : ∃! F : M.Saturated, (t : EReal) ≤ F.asLattice.muMin ∧ (M.quotient F).muMax < t := by
  simpa only [muMin_asLattice, muMax_quotient] using M.degree.existsUnique_ge t

/-- P01 Theorem 10.7 (a): `M^{≥ t}` is the submodule with the two properties. -/
theorem eq_ge_iff (W : M.Saturated) : W = M.ge t ↔ (t : EReal) ≤ W.asLattice.muMin ∧ (M.quotient W).muMax < t :=
  have ge : (t : EReal) ≤ (M.ge t).asLattice.muMin ∧ (M.quotient (M.ge t)).muMax < t :=
    ⟨M.muMin_asLattice _ ▸ M.degree.le_muMinOn_ge t, M.muMax_quotient _ ▸ M.degree.muMaxOn_ge_lt t⟩
  ⟨fun e => e ▸ ge, fun h => (M.existsUnique_ge t).unique h ge⟩

/-- P01 Theorem 10.7 (b), second assertion. -/
theorem ge_le {B : M.Saturated} (h : (M.quotient B).muMax < t) : M.ge t ≤ B := M.degree.ge_le (M.muMax_quotient B ▸ h)

end Scale

/-- P01 Theorem 10.7 (b), first assertion: the map `X → M / M^{≥ t}` has norm at most one at every place; by Lemma 10.6
with `c = 0` it is zero. -/
theorem le_ge (hX : X ≤ M.carrierModule) (ht : (t : EReal) ≤ (M.sublattice X hX).muMin) : X ≤ (M.ge t).1 := by
  classical
  have max_lt : (M.quotient (M.ge t)).muMax < (t - 0 : ℝ) := by
    rw [sub_zero]
    exact ((M.eq_ge_iff _).1 rfl).2
  have zero := (M.sublattice X hX).eq_zero_of_slopes (M' := M.quotient (M.ge t)) (fun y hy => ⟨y, hX hy, rfl⟩)
    (fun _ => one_pos) ((M.sublattice X hX).opLe_pushForward (quotientMatrix_surjective _)) ht max_lt (by simp)
  exact fun x hx => (M.ge t).2.mem x (hX hx) ((ker_quotientMatrix _).le (zero x hx))

/-- P01 Theorem 10.7 (b), third assertion: `deg W - t rk W` is maximal at `M^{≥ t}` among all sublattices. -/
theorem deg_sub_le_ge (hX : X ≤ M.carrierModule) (t : ℝ) :
    M.metric.degree X - t * QL.moduleRank X ≤ M.metric.degree (M.ge t).1 - t * QL.moduleRank (M.ge t).1 := by
  have saturated : M.metric.degree (M.saturationOf X).1 - t * QL.moduleRank (M.saturationOf X).1 ≤
      M.metric.degree (M.ge t).1 - t * QL.moduleRank (M.ge t).1 :=
    M.degree.deg_sub_le_ge t (M.saturationOf X)
  rw [M.rk_satOf hX] at saturated
  linarith [M.deg_le_satOf hX]

/-- P01 Theorem 10.7 (b), third assertion: `M^{≥ t}` is the largest point of maximum. -/
theorem le_ge_of_deg_sub_eq (hX : X ≤ M.carrierModule)
    (ht : M.metric.degree (M.ge t).1 - t * QL.moduleRank (M.ge t).1 ≤ M.metric.degree X - t * QL.moduleRank X) :
    X ≤ (M.ge t).1 := by
  have sat_by_index : M.IsSaturated X := by_contra fun hs => by
    have maximal := M.deg_sub_le_ge (M.saturationOf X).2.le t
    rw [M.rk_satOf hX] at maximal
    linarith [M.deg_lt_satOf hX hs]
  exact M.degree.le_ge_of_deg_sub_eq (w := ⟨X, sat_by_index⟩) ht

/-! ## Theorem 10.7 (c) -/

/-- P01 Theorem 10.7 (c), first assertion: Lemma 10.6 for the map `M^{≥ t} → M' / M'^{≥ t - c}`. For the zero map
`log ‖f‖_v = -∞`, and nothing is asked of `c`. -/
theorem imageUnder_ge_le_operatorNorm (hm : M.MapsTo A M')
    (hc : (∃ x ∈ M.carrierModule, A *ᵥ x ≠ 0) → (mean fun v => Real.log (M.operatorNorm A M'.metric v)) ≤ c) (t : ℝ) :
    imageUnder A (M.ge t).1 ≤ (M'.ge (t - c)).1 := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  have le := (M.ge t).2.le
  rcases em' (∃ x ∈ M.carrierModule, A *ᵥ x ≠ 0) with h0 | h0
  · exact Set.mem_of_eq_of_mem (by_contra fun h => h0 ⟨x, le hx, h⟩) (M'.ge (t - c)).1.zero_mem
  have zero := (M.ge t).asLattice.eq_zero_of_slopes (M' := M'.quotient (M'.ge (t - c)))
    (A := quotientMatrix (M'.ge (t - c)).span * A) (fun y hy => ⟨_, hm y (le hy), mulVec_mulVec _ _ _⟩)
    (M.operatorNorm_pos h0) (fun v y hy => ?_) ((M.eq_ge_iff _).1 rfl).1 ((M'.eq_ge_iff _).1 rfl).2 (hc h0) x hx
  · rw [← mulVec_mulVec] at zero
    exact (M'.ge (t - c)).2.mem _ (hm x (le hx)) ((ker_quotientMatrix _).le zero)
  · rw [Matrix.map_mul, ← mulVec_mulVec]
    exact (M'.metric.normOver_pushForward_le (quotientMatrix_surjective _) v _).trans
      (M.opLe_operatorNorm v y (spanAt_mono le v hy))

/-- P01 Theorem 10.7 (c) with any bounds `u_v > 0` for the norms `‖f‖_v`. -/
theorem imageUnder_ge_le (hm : M.MapsTo A M') (hu : ∀ v, 0 < u v) (hA : M.OpLe A M'.metric u)
    (hc : (mean fun v => Real.log (u v)) ≤ c) (t : ℝ) : imageUnder A (M.ge t).1 ≤ (M'.ge (t - c)).1 :=
  M.imageUnder_ge_le_operatorNorm hm (fun h0 => (hA.mean_log_operatorNorm_le hu h0).trans hc) t

/-- Proof of P01 Theorem 10.7 (c): an isometry, with `c = 0`. -/
private theorem imageUnder_ge_le_of_isometry {A : Matrix ι ι E} (hm : M.MapsTo A M)
    (hi : ∀ v, ∀ x ∈ M.carrierModule, M.metric.squaredNormAt v (A *ᵥ x) = M.metric.squaredNormAt v x) (t : ℝ) :
    imageUnder A (M.ge t).1 ≤ (M.ge t).1 := by
  simpa only [sub_zero] using M.imageUnder_ge_le (u := fun _ => 1) (c := 0) hm (fun _ => one_pos)
    ((M.opLe_iff fun _ => zero_le_one).2 fun v x hx => by rw [hi v x hx, one_pow, one_mul]) (by simp) t

/-- P01 Theorem 10.7 (c), last assertion. -/
theorem imageUnder_ge_eq {A : Matrix ι ι E} (hm : imageUnder A M.carrierModule = M.carrierModule)
    (hi : ∀ v, ∀ x ∈ M.carrierModule, M.metric.squaredNormAt v (A *ᵥ x) = M.metric.squaredNormAt v x) (t : ℝ) :
    imageUnder A (M.ge t).1 = (M.ge t).1 := by
  have hA : M.MapsTo A M := fun x hx => hm.le ⟨x, hx, rfl⟩
  obtain ⟨B, -, hB⟩ := exists_mulVec_mulVec_eq (Metric.eq_zero_of_squaredNormAt_eq hi)
  have hBm : M.MapsTo B M := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hm.ge hx
    exact Set.mem_of_eq_of_mem (hB y hy) hy
  have inverse (x) (hx : x ∈ M.carrierModule) : A *ᵥ B *ᵥ x = x := by
    obtain ⟨y, hy, rfl⟩ := hm.ge hx
    exact congrArg A.mulVec (hB y hy)
  refine le_antisymm (M.imageUnder_ge_le_of_isometry hA hi t) fun x hx => ⟨B *ᵥ x, ?_, inverse x ((M.ge t).2.le hx)⟩
  exact M.imageUnder_ge_le_of_isometry hBm (fun v y hy => by rw [← hi v _ (hBm y hy), inverse y hy]) t ⟨x, hx, rfl⟩

/-! ## Theorem 10.7 (d) -/

/-- P01 Theorem 10.7 (d). -/
theorem muMax_le_of_isFlag [DecidableEq ι] {Y : ℕ → M.Saturated} {p : ℕ} (hY : IsFlag Y p) :
    M.muMax ≤ ⨆ i ∈ Set.Iio p, (M.subquotient (Y i) (Y (i + 1))).muMax ∧
      ⨅ i ∈ Set.Iio p, (M.subquotient (Y i) (Y (i + 1))).muMin ≤ M.muMin := by
  have max_le := M.degree.muMaxOn_le_iSup (fun l _ hl => (hY.lt l hl).le) p.zero_le
  have le_min := M.degree.iInf_le_muMinOn (fun l _ hl => (hY.lt l hl).le) p.zero_le
  rw [hY.zero, hY.last, show Set.Ico 0 p = Set.Iio p from Set.Ico_bot] at max_le le_min
  exact ⟨max_le.trans_eq (biSup_congr fun i hi => (M.muMax_subquotient (hY.lt i hi).le).symm),
    (biInf_congr fun i hi => M.muMin_subquotient (hY.lt i hi).le).trans_le le_min⟩

end QL.HermitianLattice

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Haar.Lattice
import QL.Lattice.Euclid.Flag.Basic
import QL.Lattice.Euclid.Integer.Columns

/-! # Lattices that are Haar-random up to scaling (P02 Definitions 13.3 and 16.5; P03 Definitions 4.2 and 4.3)

`mean μ W v F` is the integral of `F` against `μ_(W,v)`. A function of a lattice is measurable if it is so as a function
of a basis. -/

public section

namespace QL.Haar

open MeasureTheory Module Euclid
open scoped ENNReal Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}
  {μ : ∀ k, Measure (LatticeSpace k)} {W : Submodule ℝ E} {v : ℝ} {F G : Submodule ℤ E → ℝ≥0∞}

local notation:max "𝔼" k:max => EuclideanSpace ℝ (Fin k)

omit [FiniteDimensional ℝ E] in
private theorem similar_place (ι : 𝔼 k →ₗᵢ[ℝ] E) (hv : 0 < v) (x : LatticeSpace k) :
    BiLipschitz (v ^ (k : ℝ)⁻¹) (v ^ (k : ℝ)⁻¹) (lattice x) (place ι v x) :=
  (isLat_lattice x).similar_linearImage
  (by positivity) fun y _ => by simp [norm_smul, abs_of_pos (Real.rpow_pos_of_pos hv _)]

theorem isLat_place (ι : 𝔼 k →ₗᵢ[ℝ] E) (hv : 0 < v) (x : LatticeSpace k) : IsDiscreteLattice (place ι v x) :=
  (similar_place ι hv x).isLat

omit [FiniteDimensional ℝ E] in
theorem rk_place (ι : 𝔼 k →ₗᵢ[ℝ] E) (hv : 0 < v) (x : LatticeSpace k) : latticeRank (place ι v x) = k :=
  (similar_place ι hv x).rk_eq.trans (rk_lattice x)

theorem covol_place (hk : 1 ≤ k) (ι : 𝔼 k →ₗᵢ[ℝ] E) (hv : 0 < v) (x : LatticeSpace k) :
    covolume (place ι v x) = v := by
  rw [(similar_place ι hv x).covol_eq, rk_lattice, covol_lattice, mul_one, Real.rpow_inv_natCast_pow hv.le (by omega)]

theorem range_frame (W : Submodule ℝ E) : (frame W).toLinearMap.range = W := by
  refine le_antisymm ?_ fun y hy => ⟨(stdOrthonormalBasis ℝ W).repr ⟨y, hy⟩, by simp [frame]⟩
  rintro _ ⟨u, rfl⟩
  exact Subtype.prop _

omit [FiniteDimensional ℝ E] in
theorem ker_smul_isometry (ι : 𝔼 k →ₗᵢ[ℝ] E) {c : ℝ} (hc : c ≠ 0) : (c • ι.toLinearMap).ker = ⊥ := by
  rw [LinearMap.ker_smul _ _ hc, LinearMap.ker_eq_bot.2 ι.injective]

theorem linearSpan_place_frame (hv : 0 < v) (x) : linearSpan (place (frame W) v x) = W := by
  rw [place, linearSpan_linearImage, linearSpan_lattice, Submodule.map_top, LinearMap.range_smul _ _ (by positivity),
    range_frame]

theorem mean_mono (hv : 0 < v) (hW : 1 ≤ finrank ℝ W)
    (h : ∀ M, IsDiscreteLattice M → linearSpan M = W → covolume M = v → F M ≤ G M) :
    mean μ W v F ≤ mean μ W v G :=
  lintegral_mono fun x => h _ (isLat_place _ hv x) (linearSpan_place_frame hv x) (covol_place hW _ hv x)

theorem mean_const (hμ : Family μ) (hW : 1 ≤ finrank ℝ W) (c : ℝ≥0∞) : mean μ W v (fun _ => c) = c := by
  have := (hμ _ hW).isProbability
  simp [mean]

omit [FiniteDimensional ℝ E] in
private theorem dual_linearImage_smul (ι : 𝔼 k →ₗᵢ[ℝ] E) {c : ℝ} (hc : c ≠ 0) (M : Submodule ℤ (𝔼 k)) :
    dual (linearImage (c • ι.toLinearMap) M) = linearImage (c⁻¹ • ι.toLinearMap) (dual M) := by
  have scale (a : ℝ) (N : Submodule ℤ (𝔼 k)) : linearImage (a • ι.toLinearMap) N = a • linearImage ι.toLinearMap N :=
    linearImage_comp (.lsmul ℝ E a) ι.toLinearMap N
  rw [scale, scale, dual_smul hc, dual_linearImage]

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem LatMeas.comp {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {F : α → Submodule ℤ E → ℝ≥0∞}
    (hF : LatMeas F) {a : β → α} (ha : Measurable a) {b : β → Fin k → E} (hb : Measurable b)
    (hi : ∀ y, LinearIndependent ℝ (b y)) :
    Measurable fun y => F (a y) (spannedLattice (b y)) :=
  (hF k).comp (ha.prodMk (hb.subtype_mk (h := hi)))

omit [FiniteDimensional ℝ E] in
theorem measurable_map_vecs (L : 𝔼 k →ₗ[ℝ] E) : Measurable fun (B : SL k) j => L (vecs B j) :=
  .of_eval fun _ => L.continuous_of_finiteDimensional.measurable.comp measurable_vecs.eval

omit [FiniteDimensional ℝ E] in
theorem LatMeas.measurable_linearImage {α : Type} [MeasurableSpace α] {F : α → Submodule ℤ E → ℝ≥0∞} (hF : LatMeas F)
    (a : α) {L : 𝔼 k →ₗ[ℝ] E} (hL : L.ker = ⊥) :
    Measurable fun x : LatticeSpace k => F a (linearImage L (lattice x)) := by
  simp only [measurable_iff_mk, linearImage_lattice_mk]
  exact hF.comp measurable_const (measurable_map_vecs L) fun B => (linearIndependent_vecs B).map' _ hL

/-- The successive minima are measurable functions of a basis. -/
theorem measurable_lam (j : ℕ) :
    Measurable fun b : {b : Fin k → E // LinearIndependent ℝ b} => successiveMinimum (spannedLattice b.1) j := by
  rcases j.eq_zero_or_pos with rfl | pos
  · simp [successiveMinimum]
  rcases lt_or_ge k j with lt | le
  · simp [fun b : {b : Fin k → E // LinearIndependent ℝ b} =>
      lam_of_rk_lt (isBasis_spannedLattice b.2).isLat ((isBasis_spannedLattice b.2).latticeRank_eq.trans_lt lt)]
  refine measurable_of_Iic fun t => ?_
  have preimage :
      (fun b : {b : Fin k → E // LinearIndependent ℝ b} => successiveMinimum (spannedLattice b.1) j) ⁻¹' Set.Iic t =
      ⋃ z : Fin j → Fin k → ℤ, {b | LinearIndependent ℝ fun i => ∑ l, z i l • b.1 l} ∩ ⋂ i,
        {b | ‖∑ l, z i l • b.1 l‖ ≤ t} := by
    ext b
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [lam_le_iff_exists (isBasis_spannedLattice b.2).isLat pos
      ((isBasis_spannedLattice b.2).latticeRank_eq.symm ▸ le)]
    constructor
    · rintro ⟨u, indep, short⟩
      choose z hz using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).1 (short i).1
      exact ⟨z, funext hz ▸ indep, fun i => hz i ▸ (short i).2⟩
    · rintro ⟨z, indep, short⟩
      exact ⟨_, indep, fun i => ⟨(Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨_, rfl⟩, short i⟩⟩
  have point (c : Fin k → ℤ) : Measurable fun b : {b : Fin k → E // LinearIndependent ℝ b} => ∑ l, c l • b.1 l :=
    Finset.measurable_sum _ fun l _ => measurable_subtype_coe.eval.fun_const_smul _
  rw [preimage]
  exact .iUnion fun z => .inter (isOpen_setOfPred_linearIndependent.measurableSet.preimage (.of_eval fun _ => point _))
    (.iInter fun i => measurableSet_le (point _).norm measurable_const)

theorem measurable_lam_lattice (j : ℕ) : Measurable fun x : LatticeSpace k => successiveMinimum (lattice x) j := by
  have basis := (measurable_lam j).comp (measurable_vecs.subtype_mk (h := linearIndependent_vecs (n := k)))
  simpa only [measurable_iff_mk, lattice_mk, Function.comp_def, spannedLattice] using basis

/-- The image of a lattice with the distribution `μ_k` under an injective linear map onto `W` that multiplies volumes by
`v` has the distribution `μ_(W,v)`. -/
theorem mean_eq_linearImage (hμ : Family μ) (hk : 1 ≤ k) (hF : LatMeas fun _ : Unit => F) (L : 𝔼 k →ₗ[ℝ] E)
    (hL : L.ker = ⊥) (hW : L.range = W) (hv : covolume (linearImage L (lattice (1 : SL k))) = v) :
    mean μ W v F = ∫⁻ x, F (linearImage L (lattice x)) ∂μ k := by
  obtain rfl : finrank ℝ W = k := by
    rw [← hW, LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 hL)]
    simp
  have hv0 : 0 < v := hv ▸ ((isLat_lattice _).isLat_linearImage (by simp [hL])).covol_pos
  have hc : 0 < v ^ (finrank ℝ W : ℝ)⁻¹ := by positivity
  have ker_eq := ker_smul_isometry (frame W) hc.ne'
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ ker_eq
  obtain ⟨T, hT⟩ := Matrix.toEuclideanLin.surjective (g ∘ₗ L)
  have e : (v ^ (finrank ℝ W : ℝ)⁻¹ • (frame W).toLinearMap) ∘ₗ Matrix.lin T = L := LinearMap.ext fun u => by
    obtain ⟨y, hy⟩ : L u ∈ (v ^ (finrank ℝ W : ℝ)⁻¹ • (frame W).toLinearMap).range := by
      rw [LinearMap.range_smul _ _ hc.ne', range_frame]
      exact hW.le ⟨u, rfl⟩
    rw [Matrix.lin, hT, LinearMap.comp_apply, LinearMap.comp_apply, ← hy,
      ← LinearMap.comp_apply g, hg, LinearMap.id_apply]
  have e' (M : Submodule ℤ _) :
      linearImage L M = linearImage (v ^ (finrank ℝ W : ℝ)⁻¹ • (frame W).toLinearMap)
        (linearImage (Matrix.lin T) M) := by
    rw [← e, linearImage_comp]
  have hk0 : (Matrix.lin T).ker = ⊥ := le_bot_iff.1 (hL ▸ e ▸ LinearMap.ker_le_ker_comp _ _)
  have hl := (isLat_lattice (1 : SL (finrank ℝ W))).isLat_linearImage (f := Matrix.lin T) (by simp [hk0])
  have unimodular := (hl.similar_linearImage (f := v ^ (finrank ℝ W : ℝ)⁻¹ • (frame W).toLinearMap) hc fun y _ => by
    simp [norm_smul, abs_of_pos hc]).covol_eq
  rw [← e', hv, (isLat_lattice _).rk_linearImage (by simp [hk0]), rk_lattice, Real.rpow_inv_natCast_pow hv0.le
    (by omega), left_eq_mul₀ hv0.ne'] at unimodular
  have det : T.det ≠ 0 := LinearMap.det_toLpLin 2 T ▸ mt LinearMap.det_eq_zero_iff_ker_ne_bot.1 (not_not.2 hk0)
  obtain ⟨τ, hτ, h⟩ := (hμ _ hk).exists_linearImage (T := T) (by
    rwa [((isFullRankLattice_lattice _).linearImage_lin det).2, covol_lattice, mul_one] at unimodular)
  simp only [e', ← h]
  exact (hτ.lintegral_comp (hF.measurable_linearImage () ker_eq)).symm

/-- The measure `μ_(W,v)` does not depend on the isometry. -/
theorem mean_eq (hμ : Family μ) (hk : 1 ≤ k) (hv : 0 < v) (hF : LatMeas fun _ : Unit => F) (ι : 𝔼 k →ₗᵢ[ℝ] E)
    (hι : ι.toLinearMap.range = W) : mean μ W v F = ∫⁻ x, F (place ι v x) ∂μ k :=
  mean_eq_linearImage hμ hk hF _ (ker_smul_isometry ι (by positivity))
    (by rwa [LinearMap.range_smul _ _ (by positivity)])
    (covol_place hk ι hv _)

/-- The dual of a lattice with the distribution `μ_(W,v)` has the distribution `μ_(W,1/v)`. -/
theorem mean_dual (hμ : Family μ) (hW : 1 ≤ finrank ℝ W) (hv : 0 < v) (hF : LatMeas fun _ : Unit => F) :
    mean μ W v (fun M => F (dual M)) = mean μ W v⁻¹ F := by
  obtain ⟨τ, hτ, h⟩ := (hμ _ hW).exists_dual
  have hc : v ^ (finrank ℝ W : ℝ)⁻¹ ≠ 0 := by positivity
  simp only [mean, place, dual_linearImage_smul _ hc, ← h, Real.inv_rpow hv.le]
  exact hτ.lintegral_comp (hF.measurable_linearImage () (ker_smul_isometry _ (inv_ne_zero hc)))

/-- The map that places the lattices multiplies volumes by `v`. -/
theorem lintegral_frame (hW : 1 ≤ finrank ℝ W) (hv : 0 < v) (f : E → ℝ≥0∞) :
    ∫⁻ u, f ((v ^ (finrank ℝ W : ℝ)⁻¹ • (frame W).toLinearMap) u) = ENNReal.ofReal v⁻¹ * ∫⁻ y : W, f y := by
  have hc : v ^ (finrank ℝ W : ℝ)⁻¹ ≠ 0 := by positivity
  let e := (stdOrthonormalBasis ℝ W).repr.symm
  rw [← e.measurePreserving.lintegral_comp_emb e.toHomeomorph.measurableEmbedding, ← smul_eq_mul,
    ← lintegral_smul_measure]
  have h := Measure.map_addHaar_smul (volume : Measure (𝔼 (finrank ℝ W))) hc
  rw [finrank_euclideanSpace_fin, Real.rpow_inv_natCast_pow hv.le (by omega), abs_of_pos (inv_pos.2 hv)] at h
  rw [← h, (measurableEmbedding_const_smul₀ hc).lintegral_map]
  simp [e, frame]

/-- A mixture of the measures `μ_(E,v)`. -/
theorem UpToScaling.lintegral_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Submodule ℤ E} (h : UpToScaling P Y) (hμ : Family μ) (hE : 1 ≤ finrank ℝ E)
    (hF : LatMeas fun _ : Unit => F) {c : ℝ≥0∞} (hc : ∀ v, 0 < v → mean μ ⊤ v F ≤ c) : ∫⁻ ω, F (Y ω) ∂P ≤ c := by
  obtain ⟨μ', ι, v, x, h', hv, hx, hY, hP⟩ := h
  obtain rfl := (hμ _ hE).unique h'
  have := h'.isProbability
  obtain ⟨σ, hσ, lifts⟩ := exists_section (finrank ℝ E)
  have hm : Measurable fun p : ℝ × LatticeSpace (finrank ℝ E) => F (place ι (Real.exp (Real.log p.1)) p.2) := by
    have (p : ℝ × LatticeSpace (finrank ℝ E)) : place ι (Real.exp (Real.log p.1)) p.2 = _ :=
      (congrArg _ (lifts p.2).symm).trans (linearImage_lattice_mk _ _)
    simp only [this]
    refine hF.comp (measurable_const (a := ())) (.of_eval fun j => ?_) fun p =>
      (linearIndependent_vecs _).map' _ (ker_smul_isometry ι (by positivity))
    exact (Measurable.pow_const (by fun_prop) _).smul
      ((measurable_map_vecs ι.toLinearMap).eval.comp (hσ.comp measurable_snd))
  calc _ = ∫⁻ ω, F (place ι (Real.exp (Real.log (v ω))) (x ω)) ∂P :=
        lintegral_congr fun ω => by rw [Real.exp_log (hY ω).1, (hY ω).2]
    _ = _ := (lintegral_map hm (hv.prodMk hx)).symm
    _ = _ := by rw [hP, lintegral_prod _ hm.aemeasurable]
    _ ≤ ∫⁻ _, c ∂P.map v := lintegral_mono fun w => (mean_eq hμ hE (Real.exp_pos _) hF ι
        (Submodule.eq_top_of_finrank_eq (by rw [LinearMap.finrank_range_of_inj ι.injective]; simp))).ge.trans
        (hc _ (Real.exp_pos _))
    _ = c := by simp [Measure.map_apply hv]

end QL.Haar

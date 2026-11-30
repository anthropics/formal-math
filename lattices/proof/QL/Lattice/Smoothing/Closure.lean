/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P02
public import QL.Lattice.Euclid.Tensor
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Group.Tannery
import QL.Lattice.Gauss.Mass.Quotient
import QL.Lattice.Smoothing.Bounds
import QL.Lattice.Euclid.Flag.DualBasis
import QL.Lattice.Euclid.Dual.Duality

/-! # Smooth lattices and their closure properties (paper 2, Definition 3.1 and Lemma 3.2)

`IsSmooth` is P02 Definition 3.1 and P03 Definition 4.8. -/

public section

namespace QL.Euclid

open Module InnerProductSpace Real Submodule

variable {F F' : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F']
  [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] {Λ Λ₁ Λ₂ : Submodule ℤ F} {ε s s' μ ϑ : ℝ} {k : ℕ}

omit [FiniteDimensional ℝ F] in
theorem isSmooth_bot (ε s : ℝ) : IsSmooth ε s (⊥ : Submodule ℤ F) := fun W hW => by
  obtain rfl : W = ⊥ := le_bot_iff.1 (hW.trans_eq dual_bot)
  rw [bot_coe, gaussianMass_singleton, gaussianWeight_zero, latticeRank_bot, pow_zero]

omit [FiniteDimensional ℝ F] in
theorem IsSmooth.mono_eps {ε' : ℝ} (h : IsSmooth ε s Λ) (h₀ : 0 ≤ ε) (le : ε ≤ ε') : IsSmooth ε' s Λ :=
  fun W hW => (h W hW).trans (by gcongr)

/-- PAPER. P02 Lemma 3.2 (Rank one). -/
theorem isSmooth_line (hε : 0 < ε) (_hε' : ε < 1) (hs : 0 < s) {x : F} (hx : x ≠ 0) :
    IsSmooth ε s (span ℤ {x}) ↔ integerSmoothing ε * ‖x‖ ≤ s := by
  have n0 := norm_pos_iff.2 hx
  have h := isLat_span_singleton hx
  have y0 : (‖x‖ ^ 2)⁻¹ • x ≠ 0 := by simp [hx]
  have mass (a : ℝ) (ha : a ≠ 0) :
      gaussianMass s⁻¹ (span ℤ {a • (‖x‖ ^ 2)⁻¹ • x} : Set F) = intMass ((s / ‖x‖)⁻¹ / |a|) 0 := by
    rw [gaussianMass_span_singleton (smul_ne_zero ha y0), norm_smul, norm_smul, norm_eq_abs,
      norm_of_nonneg (by positivity)]
    congr 1
    field_simp
  have one : intMass (s / ‖x‖)⁻¹ 0 ≤ 1 + ε ↔ integerSmoothing ε * ‖x‖ ≤ s := by
    rw [← le_div_iff₀ n0, etaZ_le_iff hε (by positivity), sub_le_iff_le_add']
  refine ⟨fun hS => one.1 ?_, fun le W hW => ?_⟩
  · have := hS _ le_rfl
    rwa [h.rk_dual, latticeRank_span_singleton hx, pow_one, dual_span_singleton hx, ← one_smul ℝ ((‖x‖ ^ 2)⁻¹ • x),
      mass 1 one_ne_zero, abs_one, div_one] at this
  rw [dual_span_singleton hx] at hW
  have integer_multiple : ∃ z : ℤ, W = span ℤ {z • (‖x‖ ^ 2)⁻¹ • x} := by
    obtain ⟨z, e⟩ :=
      (IsPrincipalIdealRing.principal (W.comap (LinearMap.toSpanSingleton ℤ F ((‖x‖ ^ 2)⁻¹ • x)))).principal
    refine ⟨z, (map_comap_eq_self (hW.trans_eq (LinearMap.span_singleton_eq_range ..))).symm.trans ?_⟩
    rw [e, map_span, Set.image_singleton, LinearMap.toSpanSingleton_apply]
  obtain ⟨z, rfl⟩ := integer_multiple
  rcases eq_or_ne z 0 with rfl | z0
  · rw [zero_smul, span_zero_singleton]
    exact isSmooth_bot ε s ⊥ bot_le
  have z1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs z0
  rw [← Int.cast_smul_eq_zsmul ℝ, latticeRank_span_singleton (smul_ne_zero (by exact_mod_cast z0) y0), pow_one,
    mass z (by exact_mod_cast z0)]
  exact (intMass_mono (by positivity) (div_le_self (by positivity) z1) 0).trans (one.2 le)

/-- PAPER. P02 Lemma 3.2 (Linear images); only the values of `A` on the span of `Λ` matter. -/
theorem IsSmooth.of_img (_hε : 0 < ε) (hs : 0 < s) (hμ : 0 < μ) (h : IsDiscreteLattice Λ) (hΛ : IsSmooth ε s Λ)
    {A : F →ₗ[ℝ] F'} (hA : ∀ x ∈ linearSpan Λ, ‖A x‖ ≤ μ * ‖x‖) {Λ' : Submodule ℤ F'} (h' : IsDiscreteLattice Λ')
    (le : linearImage A Λ ≤ Λ') (le' : ∀ y ∈ Λ', y ∈ linearSpan (linearImage A Λ)) : IsSmooth ε (μ * s) Λ' := by
  intro W hW
  obtain ⟨into, injective, mass_le⟩ := adjoint_dual h hs hμ hA h' le le'
  have disjoint : Disjoint (linearSpan W) _ := injective.mono_left ((span_mono hW).trans h'.linearSpan_dual.le)
  have smooth := hΛ _ ((map_mono hW).trans into)
  rw [show latticeRank (W.map _) = latticeRank W from (h'.isLat_dual.mono hW).rk_linearImage disjoint] at smooth
  exact (mass_le W hW).trans smooth

/-- PAPER. P02 Lemma 3.2 (Extensions). -/
theorem IsSmooth.extend (hε : 0 < ε) (hs : 0 < s) (h : IsDiscreteLattice Λ) (h₁ : IsSaturated Λ₁ Λ)
    (hΛ₁ : IsSmooth ε s Λ₁) (hq : IsSmooth ε s (quotientLattice Λ₁ Λ)) : IsSmooth ε s Λ := by
  intro W hW
  have hW' := h.isLat_dual.mono hW
  let f : F →ₗ[ℝ] F := (linearSpan Λ₁).starProjection
  let W₀ := W ⊓ (linearSpan Λ₁)ᗮ.restrictScalars ℤ
  have le₁ : linearImage f W ≤ dual Λ₁ := (map_mono hW).trans (img_starProjection_dual h h₁).le
  have le₀ : W₀ ≤ dual (Euclid.quotientLattice Λ₁ Λ) := (inf_le_inf_right _ hW).trans (dual_along h₁.le).ge
  have ranks : latticeRank (linearImage f W) + latticeRank W₀ = latticeRank W := by
    simpa only [f, W₀, ker_starProjection] using hW'.rk_linearImage_add f
  calc _ ≤ _ := hW'.gaussianMass_le_mul_proj (by positivity) (linearSpan Λ₁) ((h.mono h₁.le).isLat_dual.mono le₁)
    _ ≤ _ := mul_le_mul (hΛ₁ _ le₁) (hq _ le₀) (gaussianMass_nonneg ..) (by positivity)
    _ = _ := by rw [← pow_add, ranks]

/-- PAPER. P02 Lemma 3.2 (Right continuity). -/
theorem IsSmooth.of_forall_gt (hs : 0 < s) (h : IsDiscreteLattice Λ) (hΛ : ∀ s' > s, IsSmooth ε s' Λ) :
    IsSmooth ε s Λ := by
  intro W hW
  have hW' := h.isLat_dual.mono hW
  have S {s'} (hs' : 0 < s') := summable_gaussianWeight_subset hW' (inv_pos.2 hs') (Z := W) subset_rfl
  have lim : Filter.Tendsto (fun s' : ℝ => gaussianMass s'⁻¹ (W : Set F)) (nhdsWithin s (Set.Ioi s))
      (nhds (gaussianMass s⁻¹ (W : Set F))) := by
    refine tendsto_tsum_of_dominated_convergence (S hs) (fun y => ?_) ?_
    · have c : ContinuousAt (fun s : ℝ => gaussianWeight s⁻¹ (y : F)) s := by
        simp only [gaussianWeight, inv_pow, div_inv_eq_mul]
        fun_prop
      exact c.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s' (lt : s < s') y
      rw [norm_of_nonneg (gaussianWeight_pos ..).le]
      simp only [gaussianWeight, inv_pow, div_inv_eq_mul, neg_mul]
      gcongr
  refine le_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with s' lt using hΛ s' lt W hW

/-- P02 Lemma 3.2 (a), with the rank in place of the finite index. -/
theorem IsSmooth.of_rk_eq (hε : 0 < ε) (hs : 0 < s) (hΛ : IsSmooth ε s Λ) (h₂ : IsDiscreteLattice Λ₂) (le : Λ ≤ Λ₂)
    (e : latticeRank Λ = latticeRank Λ₂) : IsSmooth ε s Λ₂ := by
  simpa using hΛ.of_img (A := .id) hε hs one_pos (h₂.mono le) (by simp) h₂ (by simpa [linearImage] using le)
    fun y hy => by simpa [linearImage, h₂.linearSpan_eq_of_rk_eq le e] using subset_span hy

/-- PAPER. P02 Lemma 3.2 (a). -/
theorem IsSmooth.inherited (hε : 0 < ε) (hs : 0 < s) (h : IsDiscreteLattice Λ) (hΛ : IsSmooth ε s Λ) :
    (∀ Λ₁, IsSaturated Λ₁ Λ → IsSmooth ε s (quotientLattice Λ₁ Λ)) ∧
      (∀ Λ₂, IsDiscreteLattice Λ₂ → Λ ≤ Λ₂ → Λ.toAddSubgroup.relIndex Λ₂.toAddSubgroup ≠ 0 → IsSmooth ε s Λ₂) ∧
      ∀ s' ≥ s, IsSmooth ε s' Λ := by
  refine ⟨fun Λ₁ h₁ => ?_, fun Λ₂ h₂ le finite => hΛ.of_rk_eq hε hs h₂ le (h₂.rk_eq_of_relIndex le finite),
    fun s' le => ?_⟩
  · simpa using hΛ.of_img hε hs one_pos h (fun x _ => by simpa using (linearSpan Λ₁)ᗮ.norm_starProjection_apply_le x)
      (h₁.isLat_along h) le_rfl fun _ hy => subset_span hy
  · have wider := hΛ.of_img (A := .id) (μ := s' / s) hε hs (by positivity [hs.trans_le le]) h
      (fun x _ => le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hs).2 le)) h (by simp [linearImage]) fun y hy => by
        simpa [linearImage] using subset_span hy
    rwa [div_mul_cancel₀ _ hs.ne'] at wider

/-- P02 Lemma 3.2 (a): quotients. -/
theorem IsSmooth.along (hε : 0 < ε) (hs : 0 < s) (h : IsDiscreteLattice Λ) (hΛ : IsSmooth ε s Λ)
    (h₁ : IsSaturated Λ₁ Λ) :
    IsSmooth ε s (quotientLattice Λ₁ Λ) := (hΛ.inherited hε hs h).1 Λ₁ h₁

/-- P02 Lemma 3.2 (a): larger widths. -/
theorem IsSmooth.mono (hε : 0 < ε) (hs : 0 < s) (h : IsDiscreteLattice Λ) (hΛ : IsSmooth ε s Λ) (le : s ≤ s') :
    IsSmooth ε s' Λ := (hΛ.inherited hε hs h).2.2 s' le

/-- PAPER. P02 Lemma 3.2 (b). -/
theorem IsSmooth.sup (hε : 0 < ε) (hs : 0 < s) (h : IsDiscreteLattice Λ) (le₁ : Λ₁ ≤ Λ) (le₂ : Λ₂ ≤ Λ)
    (h₁ : IsSmooth ε s Λ₁) (h₂ : IsSmooth ε s Λ₂) : IsSmooth ε s (Λ₁ ⊔ Λ₂) := by
  have hS : IsDiscreteLattice (Λ₁ ⊔ Λ₂) := h.mono (sup_le le₁ le₂)
  have sat := (satOf (Λ₁ ⊔ Λ₂) Λ₁).2
  refine .extend hε hs hS sat
    (h₁.of_rk_eq hε hs (hS.mono sat.le) (le_satOf le_sup_left) (hS.rk_satOf le_sup_left).symm) ?_
  rw [along_satOf le_sup_left, along_sup_left]
  simpa using h₂.of_img hε hs one_pos (h.mono le₂)
    (fun x _ => by simpa using (linearSpan Λ₁)ᗮ.norm_starProjection_apply_le x)
    (Λ' := quotientLattice Λ₁ Λ₂) (along_sup_left Λ₁ Λ₂ ▸ hS.isLat_along le_sup_left) le_rfl fun _ hy => subset_span hy

/-- P02 Lemma 3.2 (d), general form (as printed: `IsSmooth.tensor_maps`): in any model `t` of `⊗`. -/
theorem IsSmooth.tensorBy {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    {t : F →ₗ[ℝ] F' →ₗ[ℝ] T} (ht : IsTensor t) (hε : 0 < ε) (hs : 0 < s) (hϑ : 0 < ϑ) (h : IsDiscreteLattice Λ)
    (hΛ : IsSmooth ε s Λ) {P : Submodule ℤ F'} {p : Fin k → F'} (hp : IsBasis p P) (le : maxGramSchmidtNorm p ≤ ϑ) :
    IsSmooth ε (ϑ * s) (tensorBy t Λ P) := by
  induction k generalizing P with
  | zero =>
    rw [← hp.spannedLattice_eq, ← Submodule.span_eq Λ, spannedLattice, tensorBy_span]
    simpa using isSmooth_bot (F := T) ε (ϑ * s)
  | succ k ih =>
    obtain ⟨hp₁, -, same_gs⟩ := hp.isSat_take k.le_succ
    obtain ⟨primitive, quotient⟩ := ht.along_tensorBy (L := Λ) hp
    have hT := ht.isLat_tensorBy h hp.isLat
    have short (i) : ‖gramSchmidt ℝ p i‖ ≤ ϑ := (norm_gramSchmidtVector_le_maxGramSchmidtNorm ..).trans le
    have norm_le (x : F) (_ : x ∈ linearSpan Λ) : ‖t.flip (gramSchmidt ℝ p (.last k)) x‖ ≤ ϑ * ‖x‖ := by
      grw [LinearMap.flip_apply, ht.norm_apply, short, mul_comm]
    refine .extend hε (by positivity) hT primitive
      (ih hp₁ (maxGramSchmidtNorm_le hϑ.le fun i => same_gs i ▸ short _)) ?_
    exact hΛ.of_img hε hs hϑ h norm_le (primitive.isLat_along hT) quotient.ge fun _ hy => subset_span (quotient.le hy)

/-- PAPER. P02 Lemma 3.2 (d), as printed: `φ` identifies `T` with the space `V ⊗ E` of Section 2.1 (`exists_tensMap`),
and `Λ ⊗ Π` is generated by the maps `v xᵀ`. -/
theorem IsSmooth.tensor_maps {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    (φ : T ≃ₗ[ℝ] F' →ₗ[ℝ] F) (trace : ∀ Y Y', ⟪Y, Y'⟫_ℝ = ((φ Y).adjoint ∘ₗ φ Y').trace ℝ F') (hε : 0 < ε)
    (hs : 0 < s) (hϑ : 0 < ϑ) (h : IsDiscreteLattice Λ) (hΛ : IsSmooth ε s Λ) {P : Submodule ℤ F'} {p : Fin k → F'}
    (hp : IsBasis p P) (le : maxGramSchmidtNorm p ≤ ϑ) :
    IsSmooth ε (ϑ * s) (span ℤ {Y | ∃ v ∈ Λ, ∃ x ∈ P, ∀ ζ, φ Y ζ = ⟪x, ζ⟫_ℝ • v}) := by
  let outer : (F' →ₗ[ℝ] ℝ) →ₗ[ℝ] F →ₗ[ℝ] F' →ₗ[ℝ] F := LinearMap.smulRightₗ
  let t : F →ₗ[ℝ] F' →ₗ[ℝ] T := (outer.flip.compl₂ (innerₗ F')).compr₂ φ.symm.toLinearMap
  have value (v x ζ) : φ (t v x) ζ = ⟪x, ζ⟫_ℝ • v := by simp [t, outer]
  have tensor : IsTensor t := fun v x w y => by
    let u := stdOrthonormalBasis ℝ F'
    simp only [trace, LinearMap.trace_eq_sum_inner _ u, LinearMap.comp_apply, LinearMap.adjoint_inner_right, value,
      real_inner_smul_left, real_inner_smul_right, ← u.sum_inner_mul_inner x y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm y]; ring
  have products (Y v x) : (∀ ζ, φ Y ζ = ⟪x, ζ⟫_ℝ • v) ↔ Y = t v x := by
    simp only [← value, ← LinearMap.ext_iff, EmbeddingLike.apply_eq_iff_eq]
  simpa only [products] using! hΛ.tensorBy tensor hε hs hϑ h hp le

/-- P02 Lemma 3.2 (d), for `E = ℝ^ι`. -/
theorem IsSmooth.tensor {ι : Type} [Fintype ι] (hε : 0 < ε) (hs : 0 < s) (hϑ : 0 < ϑ) (h : IsDiscreteLattice Λ)
    (hΛ : IsSmooth ε s Λ) {P : Submodule ℤ (EuclideanSpace ℝ ι)} {p : Fin k → EuclideanSpace ℝ ι} (hp : IsBasis p P)
    (le : maxGramSchmidtNorm p ≤ ϑ) :
    IsSmooth ε (ϑ * s) (latTensor Λ P) := hΛ.tensorBy isTensor_tmul hε hs hϑ h hp le

/-- PAPER. P02 Lemma 3.2 (c). -/
theorem _root_.QL.IsBasis.isSmooth (hε : 0 < ε) (hε' : ε < 1) (hs : 0 < s) {b : Fin k → F} (hb : IsBasis b Λ)
    (le : integerSmoothing ε * maxGramSchmidtNorm b ≤ s) : IsSmooth ε s Λ := by
  have hη := etaZ_pos hε
  have integers : IsSmooth ε (integerSmoothing ε) (span ℤ {(1 : ℝ)}) :=
    (isSmooth_line hε hε' hη one_ne_zero).2 (by simp)
  have scalars : IsTensor (LinearMap.lsmul ℝ F) := fun x y x' y' => by
    simp [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have product :=
    integers.tensorBy scalars hε hη (div_pos hs hη) (isLat_span_singleton one_ne_zero) hb ((le_div_iff₀' hη).2 le)
  rw [← Submodule.span_eq Λ, tensorBy_span, div_mul_cancel₀ _ hη.ne'] at product
  simpa using product

/-- P02 Lemma 3.2 (e), second claim, as a bound for the mass of the nonzero points of the dual lattice. -/
theorem IsSmooth.gaussianMass_dual_le (hs : 0 < s) (h : IsDiscreteLattice Λ) (hΛ : IsSmooth ε s Λ) :
    gaussianMass s⁻¹ ((dual Λ : Set F) \ {0}) ≤ (1 + ε) ^ latticeRank Λ - 1 := by
  have := hΛ _ le_rfl
  rw [gaussianMass_diff_zero h.isLat_dual (by positivity), ← h.rk_dual]
  linarith

/-- PAPER. P02 Lemma 3.2 (e), with `1 + ε' = (1 + ε)^(rk Λ)`. -/
theorem isSmooth_smoothing (hε : 0 < ε) (hs : 0 < s) (h : IsDiscreteLattice Λ) (h0 : Λ ≠ ⊥) :
    (smoothingParameter ε Λ ≤ s → IsSmooth ε s Λ) ∧
    (IsSmooth ε s Λ → smoothingParameter ((1 + ε) ^ latticeRank Λ - 1) Λ ≤ s ∧ normalizedDet Λ ≤ (1 + ε) * s) := by
  have hd := h.isLat_dual
  have hr := h.rk_eq_zero_iff.not.2 h0
  refine ⟨fun le W hW => ?_, fun hΛ => ⟨?_, ?_⟩⟩
  · rcases eq_or_ne W ⊥ with rfl | ne
    · exact isSmooth_bot ε s ⊥ bot_le
    calc gaussianMass s⁻¹ (W : Set F)
        ≤ gaussianMass s⁻¹ (dual Λ : Set F) := gaussianMass_mono hd (by positivity) hW subset_rfl
      _ ≤ 1 + ε := one_add_flatness h hs ▸ add_le_add_right ((flatness_le_iff h hs hε).2 le) 1
      _ ≤ (1 + ε) ^ latticeRank W := le_self_pow₀ (by linarith) ((hd.mono hW).rk_eq_zero_iff.not.2 ne)
  · exact eta_le_of_flatness_le hs (flatness_eq Λ s ▸ hΛ.gaussianMass_dual_le hs h)
  · have mass : gaussianMass s⁻¹ (dual Λ : Set F) ≤ (1 + ε) ^ latticeRank Λ := h.rk_dual ▸ hΛ _ le_rfl
    have det_le : covolume Λ / s ^ latticeRank Λ ≤ gaussianMass s⁻¹ (dual Λ : Set F) := by
      refine le_of_eq_of_le ?_ (pow_div_covol_le_gaussianMass hd (inv_pos.2 hs))
      rw [h.rk_dual, h.covol_dual_eq, div_div_eq_mul_div, div_one, inv_pow, div_eq_inv_mul]
    have pow_le := det_le.trans mass
    rwa [← h.nd_pow, ← div_pow, pow_le_pow_iff_left₀ (by positivity [h.nd_pos]) (by positivity) hr,
      div_le_iff₀ hs] at pow_le

/-- P02 Lemma 3.2 (e), first claim. -/
theorem isSmooth_of_smoothing_le (hε : 0 < ε) (h : IsDiscreteLattice Λ) (h0 : Λ ≠ ⊥) (le : smoothingParameter ε Λ ≤ s) :
    IsSmooth ε s Λ :=
  (isSmooth_smoothing hε ((eta_pos h h0 hε).trans_le le) h h0).1 le

/-- P02 Lemma 3.2 (e), second claim. -/
theorem IsSmooth.smoothing_le (hε : 0 < ε) (hs : 0 < s) (h : IsDiscreteLattice Λ) (h0 : Λ ≠ ⊥) (hΛ : IsSmooth ε s Λ) :
    smoothingParameter ((1 + ε) ^ latticeRank Λ - 1) Λ ≤ s ∧ normalizedDet Λ ≤ (1 + ε) * s :=
  (isSmooth_smoothing hε hs h h0).2 hΛ

end QL.Euclid

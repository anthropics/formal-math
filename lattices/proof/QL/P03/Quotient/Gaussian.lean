/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Quotient.Frame
import QL.Prob.Pmf.Basic
import QL.Lattice.Torus.Character
import QL.Lattice.Euclid.Flag.Blocks

/-! # Paper 3, Definitions 8.1 and 8.2: quotient Gaussians, their representations, (Queries) -/

public section

namespace QL.P03

/-! ## Quotient Gaussians -/

section
open P02 Euclid Real MeasureTheory Matrix
open scoped InnerProductSpace

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {L : Submodule ℤ V} {τ : ℝ}

omit [FiniteDimensional ℝ V] in
theorem measCoef_map_pr (μ : Measure V) {d : V} (hd : d ∈ dual L) : measCoef (μ.map (pr L)) d = ∫ x, chr d x ∂μ :=
  (periodic_chr hd).integral_map_pr (by fun_prop) μ

/-- A measure on the torus is determined by its Fourier coefficients. -/
theorem ext_measCoef (hL : IsFullRankLattice L) {μ ν : Measure (Torus L)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ d ∈ dual L, measCoef μ d = measCoef ν d) : μ = ν := by
  obtain ⟨_, _⟩ := hL.isZLattice
  exact ext_character fun w => by
    simpa only [measCoef, chr_eq_cexp, neg_neg, character_apply] using h (-w) (neg_mem w.2)

private theorem integral_cube {l : ℕ} {y : Fin l → ℤ} (hy : y ≠ 0) :
    ∫ z, chr (WithLp.toLp 2 fun j => (y j : ℝ)) (WithLp.toLp 2 z) ∂cube l = 0 := by
  obtain ⟨b, hb, e⟩ := exists_basis_latM (B := (1 : Matrix (Fin l) (Fin l) ℝ)) (by simp)
  have mem : (WithLp.toLp 2 fun j => (y j : ℝ)) ∈ dual (spannedLattice b) := by
    rw [hb, dual_latM (by simp)]
    exact mem_latM_iff_mulVec.2 ⟨y, by simp⟩
  have zero := (spans_lat b).integral_chr mem fun h => hy (by simpa [PiLp.ext_iff, funext_iff] using h)
  simpa only [integral_unif_eq_cube b (continuous_chr _).measurable (periodic_chr mem), e, one_mulVec] using zero

omit [FiniteDimensional ℝ V] in
/-- The associated measure is the law modulo `L` of a point whose coordinates `⟪d_j, ·⟫` have the distribution `ν_1` on
`V_ψ` and whose other coordinates are uniform. -/
private theorem assoc_map {g : QuotGauss L τ} {k l : ℕ} {Γ : Matrix (Fin k) (Fin k) ℝ} (hΓ : Γ.PosDef) {d : Fin k → V}
    (hq : ∀ (x : Fin k → ℝ) (e : linearSpan g.sub), (e : V) = ∑ j, x j • d j → g.q e = quad Γ x)
    (hs : g.sub = spannedLattice d) {c : Fin l → V}
    (gen : ∀ e ∈ dual L, ∃ (y : Fin k → ℤ) (y' : Fin l → ℤ), e = ∑ j, (y j : ℝ) • d j + ∑ j, (y' j : ℝ) • c j)
    {pt : (Fin k → ℝ) → (Fin l → ℝ) → V} (hpt : Continuous pt.uncurry) (hd : ∀ x z j, ⟪d j, pt x z⟫_ℝ = x j)
    (hc : ∀ x z j, ⟪c j, pt x z⟫_ℝ = z j) :
    g.Assoc ((((gaussianMeasure (Sp Γ) 1).prod (cube l)).map fun p => pt (Sp.co p.1) p.2).map (pr L)) := by
  have mem {e} : e ∈ g.sub ↔ ∃ y : Fin k → ℤ, ∑ j, (y j : ℝ) • d j = e := by
    simp only [hs, spannedLattice, Submodule.mem_span_range_iff_exists_fun, Int.cast_smul_eq_zsmul]
  have hm : Measurable fun p : Sp Γ × (Fin l → ℝ) => pt (Sp.co p.1) p.2 :=
    (hpt.comp (Sp.continuous_co.prodMap continuous_id)).measurable
  have split (y : Fin k → ℤ) (y' : Fin l → ℤ) (x z) :
      chr (∑ j, (y j : ℝ) • d j + ∑ j, (y' j : ℝ) • c j) (pt (Sp.co x) z) =
        chr (Sp.row Γ fun j => y j) x * chr (WithLp.toLp 2 fun j => (y' j : ℝ)) (WithLp.toLp 2 z) := by
    rw [chr_add_left]
    simp only [chr, sum_inner, real_inner_smul_left, hd, hc, Sp.inner_row hΓ, dotProduct, PiLp.inner_apply]
    simp [mul_comm]
  refine ⟨inferInstance, fun e he => ?_, fun e he ne => ?_⟩
  · obtain ⟨y, rfl⟩ := mem.1 he
    have on := split y 0
    simp only [Pi.zero_apply, Int.cast_zero, zero_smul, Finset.sum_const_zero, add_zero] at on
    rw [measCoef_map_pr _ (g.sat.le he), integral_map hm.aemeasurable (by fun_prop), hq _ _ rfl, ← Sp.normSq_row hΓ]
    simp only [on]
    rw [integral_prod_mul (chr _) fun z => chr _ (WithLp.toLp 2 z), integral_chr_gaussianMeasure]
    simp [← Pi.zero_def]
  · obtain ⟨y, y', rfl⟩ := gen e he
    have y0 : y' ≠ 0 := fun h0 => ne (mem.2 ⟨y, by simp [h0]⟩)
    rw [measCoef_map_pr _ he, integral_map hm.aemeasurable (by fun_prop)]
    simp only [split]
    rw [integral_prod_mul (chr _) fun z => chr _ (WithLp.toLp 2 z), integral_cube y0, mul_zero]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The Gram matrix of the norm in a basis of `L'`. -/
private theorem exists_gram (g : QuotGauss L τ) {k : ℕ} {d : Fin k → V} (hd : IsBasis d g.sub) :
    ∃ Γ : Matrix (Fin k) (Fin k) ℝ, Γ.IsSymm ∧ (∀ x, τ ^ 2 * ‖∑ j, x j • d j‖ ^ 2 ≤ quad Γ x) ∧
      ∀ (x : Fin k → ℝ) (e : linearSpan g.sub), (e : V) = ∑ j, x j • d j → g.q e = quad Γ x := by
  let d' (j) : linearSpan g.sub := ⟨d j, Submodule.subset_span (hd.mem j)⟩
  have key (x : Fin k → ℝ) : g.q (∑ j, x j • d' j) = quad (of fun i j => g.q.associated (d' i) (d' j)) x := by
    rw [← g.q.associated_eq_self_apply ℝ]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, quad_apply, dotProduct,
      mulVec, of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨of fun i j => g.q.associated (d' i) (d' j), .ext fun i j => (g.q.associated_isSymm ℝ).eq .., fun x => ?_,
    fun x e he => ?_⟩
  · simpa [← key, d'] using g.le (∑ j, x j • d' j)
  · rw [← key]
    congr 1
    ext
    simp [he, d']

/-- PAPER. P03 Definition 8.1: there is exactly one associated measure. -/
theorem QuotGauss.existsUnique_assoc (hL : IsFullRankLattice L) (hτ : 0 < τ) (g : QuotGauss L τ) : ∃! μ, g.Assoc μ := by
  refine existsUnique_of_exists_of_unique ?_ fun μ ν h h' => ?_
  · obtain ⟨d, hd⟩ := exists_isBasis (hL.dual.isLattice.mono g.sat.le)
    obtain ⟨l, c, hb⟩ := hd.exists_append hL.dual.isLattice g.sat
    obtain ⟨Γ, sy, le, hq⟩ := exists_gram g hd
    have pd : Γ.PosDef := by
      refine posDef_iff_quad.2 ⟨sy, fun x hx => lt_of_lt_of_le ?_ (le x)⟩
      have ne : ∑ j, x j • d j ≠ 0 := fun e => hx (funext (Fintype.linearIndependent_iff.1 hd.indep x e))
      positivity
    have inn (x z i) : ⟪Fin.append d c i, ∑ j, Fin.append x z j • dualFamily (Fin.append d c) j⟫_ℝ =
        Fin.append x z i := by
      simp [inner_sum, real_inner_smul_right, real_inner_comm (dualFamily ..), inner_dualFamily hb.indep]
    refine ⟨_, assoc_map pd hq hd.spannedLattice_eq.symm (c := c) (fun e he => ?_)
      (pt := fun x z => ∑ i, Fin.append x z i • dualFamily (Fin.append d c) i)
      (by simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]; fun_prop)
      (fun x z j => by simpa using inn x z (j.castAdd l)) fun x z j => by simpa using inn x z (j.natAdd _)⟩
    obtain ⟨y, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hb.spannedLattice_eq.ge he)
    exact ⟨fun j => y (j.castAdd l), fun j => y (j.natAdd _), by simp [Fin.sum_univ_add, Int.cast_smul_eq_zsmul]⟩
  · have := h.prob
    have := h'.prob
    refine ext_measCoef hL fun d hd => ?_
    by_cases e : d ∈ g.sub
    exacts [(h.on d e).trans (h'.on d e).symm, (h.off d hd e).trans (h'.off d hd e).symm]

variable {g : QuotGauss L τ} {μ : Measure (Torus L)}

/-- PAPER. P03 Definition 8.1, the text after it: the associated measure is invariant under the kernel of the
homomorphism onto the torus with dual group `L'`. -/
theorem QuotGauss.Assoc.map_add (hL : IsFullRankLattice L) (h : g.Assoc μ) {y : V}
    (hy : ∀ d ∈ g.sub, ∃ z : ℤ, ⟪d, y⟫_ℝ = z) :
    μ.map (· + (y : Torus L)) = μ := by
  have := h.prob
  obtain ⟨_, _⟩ := hL.isZLattice
  refine ext_measCoef hL fun d hd => ?_
  have e (z : Torus L) : chr d (z + y).out = chr d z.out * chr d y := by
    conv_lhs => rw [← z.out_eq', ← QuotientAddGroup.mk_add, (periodic_chr hd).out, chr_add_right]
  rw [measCoef, integral_map (by fun_prop) ((periodic_chr hd).measurable_out (by fun_prop)).aestronglyMeasurable]
  simp only [e, integral_mul_const]
  by_cases hs : d ∈ g.sub
  · rw [chr_eq_one (hy d hs).choose_spec, mul_one, measCoef]
  · rw [← measCoef, h.off d hd hs, zero_mul]

/-- PAPER. P03 Definition 8.1, the text after it: the measure associated with `(L*, τ ‖·‖)` is the image of `ν_τ`. -/
theorem QuotGauss.assoc_top (_hτ : 0 < τ) (h : g.sub = dual L) (hq : ∀ d, g.q d = τ ^ 2 * ‖d‖ ^ 2) :
    g.Assoc ((gaussianMeasure V τ).map (↑)) := by
  refine ⟨inferInstance, fun d hd => ?_, fun d hd ne => (ne (h ▸ hd)).elim⟩
  rw [measCoef_map_pr _ (h ▸ hd), hq, integral_chr_gaussianMeasure, mul_assoc]
  rfl

/-- PAPER. P03 Definition 8.1, the text after it: the measure associated with `L' = 0` is the uniform distribution. -/
theorem QuotGauss.assoc_bot (hL : IsFullRankLattice L) (h : g.sub = ⊥) : g.Assoc (haar L) := by
  obtain ⟨_, _⟩ := hL.isZLattice
  refine ⟨inferInstance, fun d hd => ?_, fun d hd ne => ?_⟩
  · obtain rfl : d = 0 := by simpa [h] using hd
    rw [show (⟨0, _⟩ : linearSpan g.sub) = 0 from rfl]
    simp [measCoef]
  · rw [← hL.map_pr_unif, measCoef_map_pr _ hd, hL.integral_chr hd fun e => ne (e ▸ zero_mem _)]

end

variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [Emb K] {B : Matrix (Fin n) (Fin n) K} {τ2 : K}
  {ψ : Rep K n}

/-- PAPER. P03 Definition 8.2, the text after it: `‖d‖_Γ² = τ² (‖d‖² + ‖W x‖²)`. -/
theorem Rep.quad_G (x : Fin ψ.k → ℝ) : quad (ψ.G B τ2) x =
    re τ2 * (‖∑ j, x j • ψ.d B j‖ ^ 2 + ‖(WithLp.toLp 2 (ψ.Wm.map re *ᵥ x) : Vec _)‖ ^ 2) := by
  rw [Rep.G_eq, map_smul, map_add, Pi.smul_apply, Pi.add_apply, quad_gram, quad_transpose_mul,
    EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (_ *ᵥ x))]
  simp [dotProduct, sq]

/-- PAPER. P03 Definition 8.2: every pair represents a quotient Gaussian. -/
theorem Rep.exists_represents (hd : Data B τ2) (h : ψ.Valid) : ∃ g, ψ.Represents B τ2 g := by
  have hb : IsBasis (ψ.d B) (ψ.sub B) := ⟨Rep.linearIndependent_d hd h, rfl⟩
  let A : linearSpan (ψ.sub B) →ₗ[ℝ] Fin ψ.k → ℝ :=
    .pi fun j => innerₗ _ (dualFamily (ψ.d B) j) ∘ₗ (linearSpan (ψ.sub B)).subtype
  have key (x : Fin ψ.k → ℝ) (e : linearSpan (ψ.sub B)) (he : (e : Vec (Fin n)) = ∑ j, x j • ψ.d B j) :
      (ψ.G B τ2).toQuadraticForm'.comp A e = quad (ψ.G B τ2) x := by
    have coords : A e = x := funext fun j => by simp [A, he, inner_dualFamily hb.indep]
    rw [QuadraticMap.comp_apply, coords]
    exact toLinearMap₂'_apply' (ψ.G B τ2) x x
  refine ⟨⟨ψ.sub B, Rep.isSat_sub hd h, (ψ.G B τ2).toQuadraticForm'.comp A, fun e => ?_⟩, h, rfl, key⟩
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hb.linearSpan_eq.le e.2)
  rw [key x e hx.symm, Rep.quad_G, sq_sqrt hd.re_pos.le, hx]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hd.re_pos.le

/-- A basis of `L*` consists of the columns of `B^(-T) U` for a unimodular matrix `U`. -/
private theorem exists_unimodular {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) {b : Fin n → Vec (Fin n)}
    (hb : IsBasis b (dual (latM B))) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ B⁻¹ᵀ * U.map (↑) = of fun i j => b j i := by
  rw [dual_latM hB.ne_zero] at hb
  obtain ⟨U, unit, columns⟩ := (latM_eq_iff (by simp [hB.ne_zero]) (indep_col_iff.1 hb.indep)).1 hb.spannedLattice_eq
  exact ⟨U, unit, columns.symm⟩

/-- A form that dominates `τ² ‖·‖²` has the matrix `τ² (Dᵀ D + Rᵀ R)`. -/
private theorem exists_rows {k : ℕ} {τ2 : ℝ} (hτ : 0 < τ2) {d : Fin k → Vec (Fin n)} {Γ : Matrix (Fin k) (Fin k) ℝ}
    (symm : Γ.IsSymm) (le : ∀ x, τ2 * ‖∑ j, x j • d j‖ ^ 2 ≤ quad Γ x) :
    ∃ R : Matrix (Fin k) (Fin k) ℝ, Γ = τ2 • (Matrix.gram ℝ d + Rᵀ * R) := by
  have psd : (τ2⁻¹ • Γ - Matrix.gram ℝ d).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg ((symm.smul _).sub (isHermitian_gram ℝ d)) fun x => ?_
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, sub_nonneg, ← quad_apply, quad_gram]
    exact (le_inv_mul_iff₀ hτ).2 (le x)
  open scoped MatrixOrder in obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 psd.nonneg
  exact ⟨R, by rw [show Rᵀ * R = _ from hR.symm, add_sub_cancel, smul_inv_smul₀ hτ.ne']⟩

/-- PAPER. P03 Definition 8.2, the text after it: every quotient Gaussian of rank `k ≥ 1` is represented by a pair. -/
theorem QuotGauss.exists_rep {B : Matrix (Fin n) (Fin n) ℝ} {τ2 : ℝ} (hd : Data B τ2)
    (g : QuotGauss (latK B) √(re τ2)) (hk : 1 ≤ latticeRank g.sub) :
    ∃ ψ : Rep ℝ n, ψ.k = latticeRank g.sub ∧ ψ.Represents B τ2 g := by
  obtain ⟨d, hb⟩ := exists_isBasis (hd.spans.dual.isLattice.mono g.sat.le)
  obtain ⟨l, c, hc⟩ := hb.exists_append hd.spans.dual.isLattice g.sat
  obtain ⟨Γ, symm, le, hq⟩ := exists_gram g hb
  generalize latticeRank g.sub = k at *
  obtain rfl : k + l = n := by rw [← hc.latticeRank_eq, hd.spans.dual.rk_eq, finrank_euclideanSpace_fin]
  obtain ⟨U, hU, eU⟩ := exists_unimodular hd.unit hc
  obtain ⟨R, hR⟩ := exists_rows hd.pos symm fun x => by simpa only [re_real, sq_sqrt hd.pos.le] using le x
  let ψ : Rep ℝ (k + l) := ⟨k, hk, Nat.le_add_right .., U, List.ofFn R⟩
  have basis : ψ.d B = d := by
    ext j i
    exact (congrFun₂ eU i _).trans (congrArg (· i) (Fin.append_left d c j))
  have rows : ψ.Wmᵀ * ψ.Wm = Rᵀ * R := by
    ext i j
    simp only [mul_apply, Rep.Wm, ψ]
    refine Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun a => ?_
    exact congrArg₂ _ (congrFun (List.getElem_ofFn _) i) (congrFun (List.getElem_ofFn _) j)
  have gram : ψ.G B τ2 = Γ := by
    rw [Rep.G_eq, basis, hR, ← rows]
    rfl
  exact ⟨ψ, rfl, hU, by rw [Rep.sub, basis, hb.spannedLattice_eq], by rwa [basis, gram]⟩

/-- PAPER. P03 Definition 8.2, the text before it: in the coordinates `⟪d_j, z⟫` modulo 1, the associated measure is the
image of `ν_1` on `V_ψ`; and `A(ψ)` is the mean of `a` under it. -/
theorem Rep.Represents.assoc (hd : Data B τ2) {g} (h : ψ.Represents B τ2 g) {μ} (hμ : g.Assoc μ) :
    μ = ((gaussianMeasure (ψ.V B τ2) 1).prod (cube (n - ψ.k))).map (fun p => pr _ (ψ.point B (Sp.co p.1) p.2)) ∧
      (∀ x z j, ⟪ψ.d B j, ψ.point B x z⟫_ℝ = x j) ∧
      ∀ a, IsAcceptOn (latK B) a → ψ.A B τ2 a = ∫ z, a z.out ∂μ := by
  have valid : ψ.Valid := h.valid
  have hm := Rep.measurable_point (ψ := ψ) (B := B) (τ2 := τ2)
  let c (j) : Vec (Fin n) := WithLp.toLp 2 (((ψ.dAll B).map re).col (split ψ.le (.inr j)))
  have inn (x z j) : ⟪ψ.d B j, ψ.point B x z⟫_ℝ = x j := Rep.inner_d_point hd valid j x z
  have rest (x z j) : ⟪c j, ψ.point B x z⟫_ℝ = z j := by rw [Rep.point_eq, Rep.inner_dAll hd valid, glue_inr]
  have gen (e) (he : e ∈ dual (latK B)) : ∃ (y : Fin ψ.k → ℤ) (y' : Fin (n - ψ.k) → ℤ),
      e = ∑ j, (y j : ℝ) • ψ.d B j + ∑ j, (y' j : ℝ) • c j := by
    obtain ⟨y, hy⟩ := mem_latM_iff_mulVec.1 ((Rep.isBasis_dAll hd valid).spannedLattice_eq.ge he)
    refine ⟨fun j => y (split ψ.le (.inl j)), fun j => y (split ψ.le (.inr j)), ?_⟩
    ext i
    rw [hy, mulVec, dotProduct, ← (split ψ.le).sum_comp, Fintype.sum_sum_type]
    simp [c, Rep.d, Rep.D, split_inl, mul_comm]
  have e := (g.existsUnique_assoc hd.spans hd.sqrt_pos).unique hμ
    (assoc_map (Rep.posDef_G hd valid) h.q h.sub gen Rep.continuous_point inn rest)
  refine ⟨e.trans (Measure.map_map measurable_pr hm), inn, fun a ha => ?_⟩
  rw [e, ha.per.integral_map_pr ha.measurable, integral_map hm.aemeasurable ha.measurable.aestronglyMeasurable]
  exact (integral_prod _ (ha.comp hm).integrable).symm

end

/-! ## Queries: a query at `z` is answered by a bit that is `1` with probability `a z` -/

open P02 MeasureTheory Matrix

variable {n p : ℕ}

/-- PAPER. P03 Definition 6.1, the text after it: a run of the distinguisher on `⌊B⁻¹ z⌉_p` is a query to its acceptance
function at `z`. -/
theorem toMeasure_run (B : Matrix (Fin n) (Fin n) ℝ) (a : Grid p n → PMF Bool) (z : Vec (Fin n)) :
    (a (roundP p (B⁻¹ *ᵥ z.ofLp))).toMeasure = answerLaw (accFn B p fun y => (a y).real true) z := by
  simp only [answerLaw, accFn]
  generalize a _ = μ
  have e : 1 - μ.real true = μ.real false := by simpa [sub_eq_iff_eq_add'] using μ.hasSum_real.tsum_eq.symm
  rw [e]
  refine Measure.ext_of_singleton fun b => ?_
  cases b <;> simp [PMF.real, μ.apply_ne_top]

/-- PAPER. P03 (Queries, after Definition 8.2). -/
theorem Rep.bind_query {K : Type} [Field K] [LinearOrder K] [Emb K] {B : Matrix (Fin n) (Fin n) K} {τ2 : K}
    {ψ : Rep K n} {a : Vec (Fin n) → ℝ} (ha : IsAcceptanceFunction a) (x : ψ.V B τ2) :
    (cube (n - ψ.k)).bind (fun z => answerLaw a (ψ.point B (Sp.co x) z)) = answerLaw (ψ.acc B τ2 a) x := by
  have hm : Measurable fun z => a (ψ.point B (Sp.co x) z) := (Rep.isAccept_point ha x).measurable
  have hi : Integrable (fun z => a (ψ.point B (Sp.co x) z)) (cube _) := (Rep.isAccept_point ha x).integrable
  have kernel : Measurable fun z => answerLaw a (ψ.point B (Sp.co x) z) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [answerLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact (hm.ennreal_ofReal.mul_const _).add ((hm.const_sub 1).ennreal_ofReal.mul_const _)
  refine Measure.ext_of_singleton fun b => ?_
  rw [Measure.bind_apply (.singleton _) kernel.aemeasurable]
  cases b <;> simp [answerLaw]
  · rw [← ofReal_integral_eq_lintegral_ofReal (f := fun z => 1 - a _) ((integrable_const 1).sub hi)
      (.of_forall fun z => sub_nonneg.2 (ha.le_one _)), integral_sub (integrable_const 1) hi]
    simp [Rep.acc]
  · exact (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun z => ha.nonneg _)).symm

end QL.P03

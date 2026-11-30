/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Hermitian.Isometry
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import QL.Lattice.Hermitian.Degree.Extend
import QL.LinAlg.Tensor.Exterior
public import QL.Lattice.Hermitian.Basic
public import QLStatement.Base.Number.Extension
import QL.NumberField.Place.Span
import QL.LinAlg.Positive.Hermitian
public import QL.LinAlg.Positive.Complex
public import QL.LinAlg.Form.Proj
import QL.LinAlg.Matrix.Dot

/-! # The words of Definition 10.3: Archimedean places, means, the spaces `M_v`, metrics, operator norms, modules

A family over the embeddings in `ℂ` that is invariant under conjugation is a family over the Archimedean places. -/

public section

namespace QL

open NumberField Module Matrix
open scoped ComplexOrder

section

variable {E : Type} [Field E] {ι κ : Type} {X : Submodule (𝓞 E) (ι → E)} {v : InfinitePlace E}

private theorem isReal_iff_star : v.IsReal ↔ star v.embedding = v.embedding := InfinitePlace.isReal_iff

private theorem mem_realSpan_iff [NumberField E] {x : ι → ℂ} :
    x ∈ realSpan X v.embedding ↔ x ∈ spanAt X v.embedding ∧ (v.IsReal → star x = x) := by
  rw [mem_realSpan, isReal_iff_star]

/-- PAPER. P01 Definition 10.3: `mean_v x_v = (1 / N) ∑_v N_v x_v` is the mean over the `N` embeddings in `ℂ`. -/
theorem mean_eq_sum_places [NumberField E] (x : InfinitePlace E → ℝ) :
    mean (fun σ : Place E ℂ => x (.mk σ)) = (∑ v, v.mult * x v) / finrank ℚ E := by
  classical
  rw [mean, ← Finset.sum_fiberwise' Finset.univ InfinitePlace.mk x]
  simp [InfinitePlace.card_filter_mk_eq]

/-- PAPER. P01 Definition 10.3: for a family that conjugation fixes (`sqAt_star`, `detOf_star`, `mapNorm_star`), the
mean over the embeddings is `(1 / N) ∑_v N_v x_v`. -/
theorem mean_eq_sum_embedding [NumberField E] {x : Place E ℂ → ℝ} (hx : ∀ σ, x (star σ) = x σ) :
    mean x = (∑ v : InfinitePlace E, v.mult * x v.embedding) / finrank ℚ E := by
  rw [← mean_eq_sum_places fun v => x v.embedding]
  refine congrArg mean (funext fun σ => ?_)
  rcases InfinitePlace.embedding_mk_eq σ with e | e
  · rw [e]
  · rw [e]
    exact (hx σ).symm

section Conjugate
variable [Fintype ι] {𝕜 : Type} [RCLike 𝕜] (h : Metric E ι 𝕜) (σ : Place E 𝕜)

/-- PAPER. P01 Definition 10.3 (a): `|x|_v` depends on the Archimedean place only. -/
theorem Metric.sqAt_star (x : ι → E) : h.squaredNormAt (star σ) x = h.squaredNormAt σ x :=
  (congrArg RCLike.re (h.bilinearAt_star σ x x)).trans (RCLike.conj_re _)

/-- PAPER. P01 (10.2): `det (h_v(e_i, e_l))` depends on the Archimedean place only. -/
theorem Metric.detOf_star [Fintype κ] [DecidableEq κ] (e : κ → ι → E) :
    h.gramDeterminant (star σ) e = h.gramDeterminant σ e := by
  have gram : h.gramOf (star σ) e = (starRingEnd 𝕜).mapMatrix (h.gramOf σ e) :=
    Matrix.ext fun _ _ => h.bilinearAt_star ..
  rw [gramDeterminant_eq, gram, ← RingHom.map_det, RCLike.conj_re, gramDeterminant_eq]

/-- PAPER. P01 Definition 10.3 (d): `‖A‖_v` depends on the Archimedean place only. -/
theorem HermitianLattice.mapNorm_star [Fintype κ] [NumberField E] (M : HermitianLattice E ι 𝕜) (A : Matrix κ ι E)
    (h' : Metric E κ 𝕜) :
    M.operatorNorm A h' (star σ) = M.operatorNorm A h' σ := by
  have nonneg := M.operatorNorm_nonneg (A := A) (h' := h')
  have bound : M.OpLe A h' fun τ => M.operatorNorm A h' (star τ) :=
    (M.opLe_iff fun τ => nonneg _).2 fun τ x hx => by
      simpa only [Metric.sqAt_star] using (M.opLe_iff nonneg).1 M.opLe_operatorNorm (star τ) x hx
  have le := (M.opLe_iff_operatorNorm_le fun τ => nonneg _).1 bound
  exact le_antisymm (by simpa only [star_star] using le (star σ)) (le σ)

end Conjugate

/-- PAPER. P01 Definition 10.3: `dim_ℝ X_v = N_v rk X`. -/
theorem finrank_realSpan [Fintype ι] [NumberField E] (X : Submodule (𝓞 E) (ι → E)) (v : InfinitePlace E) :
    finrank ℝ (realSpan X v.embedding) = v.mult * moduleRank X := by
  rcases v.isReal_or_isComplex with hv | hv
  · let f := Complex.ofRealAm.toLinearMap.compLeft ι
    have image : realSpan X v.embedding = (spanAt X (InfinitePlace.embedding_of_isReal hv)).map f := by
      rw [spanAt_eq, Submodule.map_span, Set.image_image]
      exact congrArg (fun g => Submodule.span ℝ (g '' _))
        (funext fun x => funext fun i => (InfinitePlace.embedding_of_isReal_apply hv (x i)).symm)
    rw [image, ← (Submodule.equivMapOfInjective f Complex.ofReal_injective.comp_left _).finrank_eq, finrank_spanAt,
      hv.mult_eq_one, one_mul]
  · rw [realSpan_eq_spanAt (mt isReal_iff_star.2 (InfinitePlace.not_isReal_iff_isComplex.2 hv)), hv.mult_eq_two,
      ← finrank_spanAt X v.embedding, ← finrank_real_of_complex]
    rfl

/-! ## Operator norms -/

section
variable [Fintype κ] {𝕜 : Type} [RCLike 𝕜] [NumberField E] (M : HermitianLattice E ι 𝕜) {A : Matrix κ ι E}
  {h' : Metric E κ 𝕜}

/-- PAPER. P01 Definition 10.3 (d): for a map `F` that is real if `v` is real, `mapNormAt` is the operator norm on
`M_v`. -/
theorem HermitianLattice.isLeast_mapNormAt_realSpan [Fintype ι] (M : HermitianLattice E ι 𝕜) {h' : Metric E κ 𝕜}
    (v : Place E 𝕜) {F : Matrix κ ι 𝕜} (hF : star v = v → Fᴴ = Fᵀ) :
    IsLeast {c | 0 ≤ c ∧ ∀ x ∈ realSpan M.carrierModule v, h'.normOver v (F *ᵥ x) ≤ c * M.metric.normOver v x}
    (M.mapNormAt v F h') := by
  have h := M.isLeast_mapNormAt v F h'
  refine ⟨⟨h.1.1, fun x hx => h.1.2 x (realSpan_le_spanAt _ v hx)⟩, fun c hc => h.2 ⟨hc.1, fun x hx => ?_⟩⟩
  exact (M.normOver_le_iff hc.1 ..).2 (M.squaredNormOver_mulVec_le hF
    (fun y hy => (M.normOver_le_iff hc.1 ..).1 (hc.2 _ (Submodule.subset_span ⟨y, hy, rfl⟩))) x hx)

end

/-! ## Metrics -/

namespace Metric

open Classical in
/-- The metric with the matrix `G_v` at the Archimedean place `v`. -/
@[expose] noncomputable def ofPlaces (G : InfinitePlace E → Matrix ι ι ℂ) (hG : ∀ v, (G v).PosDef)
    (hs : ∀ v, v.IsReal → (G v).IsSymm) : Metric E ι ℂ where
  gram σ := if (InfinitePlace.mk σ).embedding = σ then G (.mk σ) else (G (.mk σ))ᵀ
  posDef σ := by split_ifs <;> simp [hG]
  gram_star σ := by
    rw [show InfinitePlace.mk (star σ) = .mk σ from InfinitePlace.mk_conjugate_eq σ]
    split_ifs with h₁ h₂ h₂
    · exact (hs _ (InfinitePlace.isReal_mk_iff.2 (h₁.symm.trans h₂))).symm
    · rfl
    · rfl
    · exact ((InfinitePlace.embedding_mk_eq σ).elim h₂ h₁).elim

theorem gram_ofPlaces {G : InfinitePlace E → Matrix ι ι ℂ} (hG hs) (v : InfinitePlace E) :
    (ofPlaces G hG hs).gram v.embedding = G v := by simp [ofPlaces]

/-- A metric is determined by its matrices at the Archimedean places. -/
theorem ext_places {h h' : Metric E ι ℂ} (e : ∀ v : InfinitePlace E, h.gram v.embedding = h'.gram v.embedding) :
    h = h' := by
  refine Metric.ext (funext fun σ => ?_)
  rcases InfinitePlace.embedding_mk_eq σ with hσ | hσ
  · exact hσ ▸ e _
  · exact transpose_injective ((h.gram_star σ).symm.trans ((hσ ▸ e _ :).trans (h'.gram_star σ)))

variable (h : Metric E ι ℂ)

/-- The forms `h_v` on the spaces `X_v`. -/
@[expose] noncomputable def restrict [Fintype ι] (X : Submodule (𝓞 E) (ι → E)) (v : InfinitePlace E) :
    realSpan X v.embedding →ₗ[ℝ] realSpan X v.embedding →ₗ[ℝ] ℂ :=
  .mk₂ ℝ (fun x y => h.form v.embedding x y) (fun _ _ _ => by simp [form_eq, mulVec_add])
    (fun _ _ _ => by simp [form_eq, mulVec_smul]) (fun _ _ _ => by simp [form_eq]) fun _ _ _ => by simp [form_eq]

@[simp] theorem restrict_apply [Fintype ι] (x y : realSpan X v.embedding) :
    h.restrict X v x y = h.form v.embedding x y := rfl

/-- A metric in coordinates restricts to a metric of Definition 10.3 (a). -/
theorem isMetricOn_restrict [Fintype ι] (X : Submodule (𝓞 E) (ι → E)) : IsMetricOn X (h.restrict X) := by
  have symm {v : InfinitePlace E} (hv : v.IsReal) (x y : realSpan X v.embedding) :
      h.form v.embedding x y = h.form v.embedding y x := by
    replace hv := isReal_iff_star.1 hv
    rw [form_eq, form_eq, star_eq_of_mem_realSpan hv x.2, star_eq_of_mem_realSpan hv y.2, dotProduct_mulVec,
      ← mulVec_transpose, (h.isSymm hv).eq, dotProduct_comm]
  exact ⟨fun v hv x y => ⟨Complex.conj_eq_iff_im.1 ((h.star_form ..).trans (symm hv y x)), symm hv x y⟩,
    fun v _ x y => h.star_form .., fun v _ c x x' y e => by simp [e, form_smul_left],
    fun v x hx => h.squaredNormOver_pos _ fun e => hx (Subtype.ext e)⟩

end Metric

variable [NumberField E] {f : ∀ v : InfinitePlace E, realSpan X v.embedding →ₗ[ℝ] realSpan X v.embedding →ₗ[ℝ] ℂ}

omit [NumberField E] in
private theorem IsMetricOn.star_eq (hf : IsMetricOn X f) (x y : realSpan X v.embedding) : star (f v x y) = f v y x :=
  v.isReal_or_isComplex.elim (fun hv => (Complex.conj_eq_iff_im.2 (hf.real v hv x y).1).trans (hf.real v hv x y).2)
    fun hv => hf.herm v hv x y

private theorem IsMetricOn.sum_left [Fintype κ] (hf : IsMetricOn X f) {c : κ → ℂ} (hc : v.IsReal → star c = c)
    {p : κ → realSpan X v.embedding} {x : realSpan X v.embedding} (e : x.1 = ∑ j, c j • (p j).1)
    (y : realSpan X v.embedding) : f v x y = ∑ j, c j * f v (p j) y := by
  have smul_mem j : c j • (p j).1 ∈ realSpan X v.embedding := by
    refine mem_realSpan_iff.2 ⟨Submodule.smul_mem _ _ (mem_realSpan_iff.1 (p j).2).1, fun hv => ?_⟩
    rw [star_smul, (mem_realSpan_iff.1 (p j).2).2 hv, show star (c j) = c j from congrFun (hc hv) j]
  rw [show x = ∑ j, ⟨_, smul_mem j⟩ from Subtype.ext (by simpa using e), map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => v.isReal_or_isComplex.elim (fun hv => ?_) fun hv => hf.smul v hv _ _ _ _ rfl
  have real : ((c j).re : ℂ) = c j := Complex.conj_eq_iff_re.1 (congrFun (hc hv) j)
  have real_smul : (⟨_, smul_mem j⟩ : realSpan X v.embedding) = (c j).re • p j :=
    Subtype.ext (by simp [← Complex.coe_smul, real])
  rw [real_smul, map_smul, LinearMap.smul_apply, Complex.real_smul, real]

/-- Definition 10.3 (a): every metric on `X` is the restriction of a metric in coordinates. -/
theorem IsMetricOn.exists_restrict [Fintype ι] (hf : IsMetricOn X f) : ∃ h : Metric E ι ℂ, h.restrict X = f := by
  classical
  set S := Submodule.span E (X : Set (ι → E))
  obtain ⟨C, D, sum_one⟩ := Matrix.exists_mul_add_mul_eq_one ((ker_quotientMatrix S).trans (range_subMat S).symm).le
  have proj_mem {v : InfinitePlace E} {x : ι → ℂ} (hx : v.IsReal → star x = x) :
      (subMat S * C).map v.embedding *ᵥ x ∈ realSpan X v.embedding :=
    mem_realSpan_iff.2 ⟨map_mul_mulVec (v := v.embedding) (subMat S) C x ▸
      map_mulVec_mem_spanAt (range_subMat _).le _ _,
      fun hv => Matrix.star_mulVec_eq (conjTranspose_map_place (isReal_iff_star.1 hv) _) (hx hv)⟩
  have split (v : InfinitePlace E) (x : ι → ℂ) :
      (subMat S * C).map v.embedding *ᵥ x + D.map v.embedding *ᵥ (quotientMatrix S).map v.embedding *ᵥ x = x := by
    rw [← map_mul_mulVec, ← add_mulVec, ← Matrix.map_add _ (map_add _), sum_one,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  let p (v : InfinitePlace E) i : realSpan X v.embedding := ⟨_, proj_mem (x := Pi.single i 1) fun _ => by simp⟩
  let G (v : InfinitePlace E) : Matrix ι ι ℂ := (of fun i j => f v (p v j) (p v i)) +
    ((quotientMatrix S).map v.embedding)ᴴ * (quotientMatrix S).map v.embedding
  have form_eq {v : InfinitePlace E} {x y : ι → ℂ} (hx : v.IsReal → star x = x) (hy : v.IsReal → star y = y) :
      star y ⬝ᵥ G v *ᵥ x = f v ⟨_, proj_mem hx⟩ ⟨_, proj_mem hy⟩ +
        star ((quotientMatrix S).map v.embedding *ᵥ y) ⬝ᵥ (quotientMatrix S).map v.embedding *ᵥ x := by
    have expand (x : ι → ℂ) : (subMat S * C).map v.embedding *ᵥ x = ∑ j, x j • (p v j).1 := by
      simp only [p, ← mulVec_smul, ← mulVec_sum, ← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
    rw [add_mulVec, dotProduct_add, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hf.sum_left hx (expand x)]
    simp only [← hf.star_eq ⟨_, proj_mem hy⟩, hf.sum_left hy (x := ⟨_, proj_mem hy⟩) (expand y), star_sum, star_mul,
      hf.star_eq]
    simp only [dotProduct, mulVec, of_apply, Finset.mul_sum, Pi.star_apply, add_left_inj]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have herm v : (G v).IsHermitian :=
    .add (Matrix.ext fun i j => hf.star_eq ..) (isHermitian_conjTranspose_mul_self _)
  have symm (v : InfinitePlace E) (hv : v.IsReal) : (G v).IsSymm := .add (Matrix.ext fun i j => (hf.real v hv _ _).2)
    (by rw [conjTranspose_map_place (isReal_iff_star.1 hv), IsSymm, transpose_mul, transpose_transpose])
  have pos {v : InfinitePlace E} {x : ι → ℂ} (hx : v.IsReal → star x = x) (h0 : x ≠ 0) :
      0 < (star x ⬝ᵥ G v *ᵥ x).re := by
    rw [form_eq hx hx, Complex.add_re]
    have nonneg := (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg ((quotientMatrix S).map v.embedding *ᵥ x))).1
    by_cases h : (⟨_, proj_mem hx⟩ : realSpan X v.embedding) = 0
    · rw [h, map_zero, Complex.zero_re, zero_add]
      refine (Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 fun h' => h0 ?_)).1
      rw [← split v x, h', mulVec_zero, add_zero]
      exact congrArg Subtype.val h
    · exact add_pos_of_pos_of_nonneg (hf.pos v _ h) nonneg
  refine ⟨.ofPlaces G (fun v => ?_) symm, funext fun v => LinearMap.ext₂ fun x y => ?_⟩
  · by_cases hv : v.IsReal
    · have real : G v = ((G v).map Complex.re).map (↑) := Matrix.ext fun i j =>
        (Complex.conj_eq_iff_re.1 (((herm v).apply j i).trans ((symm v hv).apply i j))).symm
      rw [real]
      refine PosDef.map_algebraMap (.of_dotProduct_mulVec_pos ((symm v hv).map Complex.re :) fun x hx => ?_)
      simpa [mulVec, dotProduct] using pos (v := v) (x := Complex.ofReal ∘ x) (fun _ => by ext; simp) fun zero =>
        hx (funext fun i => Complex.ofReal_eq_zero.1 (congrFun zero i))
    · exact .of_dotProduct_mulVec_pos (herm v) fun x hx => Complex.pos_iff.2 ⟨pos (absurd · hv) hx,
        ((herm v).im_star_dotProduct_mulVec_self x).symm⟩
  · have killed (x : realSpan X v.embedding) := (mem_spanAt_iff (ker_quotientMatrix S)).1 (mem_realSpan_iff.1 x.2).1
    have fixed (x : realSpan X v.embedding) : ⟨_, proj_mem (mem_realSpan_iff.1 x.2).2⟩ = x :=
      Subtype.ext (by simpa [killed] using split v x)
    rw [Metric.restrict_apply, Metric.form_eq, Metric.gram_ofPlaces]
    exact (form_eq (mem_realSpan_iff.1 x.2).2 (mem_realSpan_iff.1 y.2).2).trans
      (by rw [fixed, fixed, killed, killed, dotProduct_zero, add_zero])

/-- Definition 10.3 (a): for a module that spans `E^ι` the metric in coordinates is unique. -/
theorem IsMetricOn.existsUnique_restrict [Fintype ι] (hX : Submodule.span E (X : Set (ι → E)) = ⊤)
    (hf : IsMetricOn X f) : ∃! h : Metric E ι ℂ, h.restrict X = f := by
  classical
  refine existsUnique_of_exists_of_unique hf.exists_restrict fun h h' e e' => Metric.ext_places fun v =>
    Matrix.ext fun i j => ?_
  have single_mem i : atPlace v.embedding (Pi.single i 1) ∈ realSpan X v.embedding :=
    mem_realSpan.2 ⟨atPlace_mem_spanAt (hX.ge trivial) _, fun hv => by rw [← atPlace_star, hv]⟩
  simpa [Metric.form_eq, atPlace_single] using congr($(e.trans e'.symm) v ⟨_, single_mem j⟩ ⟨_, single_mem i⟩)

omit [NumberField E] in
/-- PAPER. P01 Definition 10.3 (a): the forms `h_v` of a metric in coordinates are a metric on `M`. -/
theorem HermitianLattice.exists_isMetricOn [Fintype ι] (M : HermitianLattice E ι ℂ) :
    ∃ f, IsMetricOn M.carrierModule f ∧ ∀ v x y, f v x y = M.metric.form v.embedding x y :=
  ⟨_, M.metric.isMetricOn_restrict _, fun _ _ _ => rfl⟩

/-- PAPER. P01 Definition 10.3 (a): a metric on a module of full rank is given by exactly one metric in coordinates. -/
theorem IsMetricOn.existsUnique_form [Fintype ι] {X : Submodule (𝓞 E) (ι → E)}
    (full : Submodule.span E (X : Set (ι → E)) = ⊤)
    {f : ∀ v : InfinitePlace E, realSpan X v.embedding →ₗ[ℝ] realSpan X v.embedding →ₗ[ℝ] ℂ} (metric : IsMetricOn X f) :
    ∃! h : Metric E ι ℂ, ∀ v x y, f v x y = h.form v.embedding x y :=
  (existsUnique_congr fun _ => ⟨fun e _ _ _ => e ▸ rfl, fun e => funext fun v => LinearMap.ext₂ fun x y =>
    (e v x y).symm⟩).1 (metric.existsUnique_restrict full)

end

/-! ## Modules in coordinates are the modules of Definition 10.3 -/

section Modules

open TensorProduct

variable {E : Type} [Field E] [NumberField E] {ι κ : Type} [Fintype κ] {δ : ℕ}
  {X : Submodule (𝓞 E) (ι → E)} {Y : Submodule (𝓞 E) (κ → E)}

private theorem exists_equiv_of_injective {R P V : Type*} [Semiring R] [AddCommMonoid P] [Module R P]
    [AddCommMonoid V] [Module R V] (f : P →ₗ[R] V) (hf : Function.Injective f) {Z : Submodule R V}
    (h : LinearMap.range f = Z) :
    ∃ e : P ≃ₗ[R] Z, ∀ p, (e p : V) = f p := h ▸ ⟨.ofInjective f hf, fun _ => rfl⟩

/-- PAPER. P01 Definition 10.3: a finitely generated submodule of `E^ι` is projective. -/
theorem projective_of_fg (hX : X.FG) : Module.Projective (𝓞 E) X :=
  have := Module.Finite.iff_fg.2 hX
  have := Module.finitePresentation_of_finite (𝓞 E) X
  Module.Flat.projective_of_finitePresentation

/-- PAPER. P01 Definition 10.3: a finitely generated projective module of rank `r` is a submodule of `E^r` that spans
`E^r`. -/
theorem exists_equiv_submodule (P : Type*) [AddCommGroup P] [Module (𝓞 E) P] [Module.Finite (𝓞 E) P]
    [Module.Projective (𝓞 E) P] : ∃ Z : Submodule (𝓞 E) (Fin (finrank (𝓞 E) P) → E), Z.FG ∧
      Submodule.span E (Z : Set (Fin (finrank (𝓞 E) P) → E)) = ⊤ ∧ Nonempty (P ≃ₗ[𝓞 E] Z) := by
  have hb := TensorProduct.isBaseChange (𝓞 E) P E
  let c := (finBasisOfFinrankEq E _ hb.finrank_eq).equivFun
  let f := c.toLinearMap.restrictScalars (𝓞 E) ∘ₗ TensorProduct.mk (𝓞 E) E P 1
  refine ⟨LinearMap.range f, Submodule.fg_range f, eq_top_iff.2 fun y _ => ?_,
    ⟨.ofInjective f (c.injective.comp (Module.Flat.tensorProduct_mk_injective _ P E))⟩⟩
  obtain ⟨y, rfl⟩ := c.surjective y
  induction y using hb.inductionOn with
  | tmul p => exact Submodule.subset_span ⟨p, rfl⟩
  | smul a _ h => exact map_smul c a _ ▸ Submodule.smul_mem _ a (h trivial)
  | add _ _ h h' => exact map_add c _ _ ▸ add_mem (h trivial) (h' trivial)

/-- PAPER. P01 Definition 10.3: `X_E = X ⊗ E`. -/
theorem exists_equiv_span : ∃ e : E ⊗[𝓞 E] X ≃ₗ[E] Submodule.span E (X : Set (ι → E)),
    ∀ (a : E) (x : X), (e (a ⊗ₜ x) : ι → E) = a • (x : ι → E) := by
  have := isLocalizedModule_id (nonZeroDivisors (𝓞 E)) (ι → E) E
  have hb := IsLocalizedModule.isBaseChange (nonZeroDivisors (𝓞 E)) E
    (X.toLocalized' E (nonZeroDivisors (𝓞 E)) LinearMap.id)
  refine ⟨hb.equiv.trans (.ofEq _ _ (by rw [Submodule.localized'_eq_span, LinearMap.id_coe, Set.image_id])),
    fun a x => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply, hb.equiv_tmul]
  rfl

/-- PAPER. P01 Definition 10.3: `X_v = X ⊗ E_v` for the completion `E_v`, by an additive bijection that is compatible
with the scalars, for the embedding of `E_v` in `ℂ`. -/
theorem exists_equiv_realSpan [Fintype ι] (v : InfinitePlace E) : ∃ e : v.Completion ⊗[𝓞 E] X ≃+ realSpan X v.embedding,
    ∀ (a : v.Completion) (x : X), (e (a ⊗ₜ x) : ι → ℂ) =
      InfinitePlace.Completion.extensionEmbedding v a • atPlace v.embedding x := by
  classical
  let σ := InfinitePlace.Completion.extensionEmbedding v
  let c := (IsLocalization.moduleTensorEquiv (nonZeroDivisors (𝓞 E)) E v.Completion (ι → E)).symm.trans
    (piScalarRight E E v.Completion ι)
  let f : v.Completion ⊗[𝓞 E] X →+ (ι → ℂ) :=
    ((σ.toAddMonoidHom.compLeft ι).comp c.toAddEquiv.toAddMonoidHom).comp (X.subtype.lTensor _).toAddMonoidHom
  have f_tmul (a) (x : X) : f (a ⊗ₜ x) = σ a • atPlace v.embedding x := funext fun i => by
    change σ (piScalarRight E E v.Completion ι (a ⊗ₜ (x : ι → E)) i) = _
    simp [σ, Algebra.smul_def, mul_comm]
  have real_mem (r : ℝ) : ∃ a, σ a = r := by
    rcases v.isReal_or_isComplex with hv | hv
    · obtain ⟨a, rfl⟩ := InfinitePlace.Completion.surjective_extensionEmbeddingOfIsReal hv r
      exact ⟨a, (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv a).symm⟩
    · exact InfinitePlace.Completion.surjective_extensionEmbedding_of_isComplex hv r
  have f_mem (z) : f z ∈ realSpan X v.embedding := by
    induction z with
    | add _ _ h h' => exact map_add f _ _ ▸ add_mem h h'
    | tmul a x =>
      rw [f_tmul]
      rcases v.isReal_or_isComplex with hv | hv
      · rw [← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv, Complex.coe_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, x.2, rfl⟩)
      · rw [realSpan_eq_spanAt (InfinitePlace.isComplex_iff.1 hv)]
        exact (spanAt X v.embedding).smul_mem _ (Submodule.subset_span ⟨x, x.2, rfl⟩)
  refine ⟨.ofBijective (f.codRestrict _ f_mem) ⟨fun z z' h => ?_, fun ⟨y, hy⟩ => ?_⟩, f_tmul⟩
  · exact (σ.injective.comp_left.comp c.injective).comp
      (Module.Flat.lTensor_preserves_injective_linearMap _ X.injective_subtype) (congrArg Subtype.val h)
  · obtain ⟨n, r, x, rfl⟩ := Submodule.mem_span_set'.1 hy
    choose a ha using real_mem
    choose y hy e using fun i => (x i).2
    refine ⟨∑ i, a (r i) ⊗ₜ ⟨y i, hy i⟩, Subtype.ext ?_⟩
    simp [f_tmul, ha, e]

/-- PAPER. P01 Definition 10.3 (c): `dualModule X` is the dual module. -/
theorem exists_equiv_dualMod [Fintype ι] (hX : Submodule.span E (X : Set (ι → E)) = ⊤) :
    ∃ e : dualModule X ≃ₗ[𝓞 E] Module.Dual (𝓞 E) X, ∀ (u : dualModule X) (x : X), (e u x : E) = (u : ι → E) ⬝ᵥ x := by
  classical
  let f : dualModule X →ₗ[𝓞 E] Module.Dual (𝓞 E) X := LinearMap.mk₂ (𝓞 E) (fun u x => ⟨(u : ι → E) ⬝ᵥ x, u.2 x x.2⟩)
    (fun _ _ _ => Subtype.ext (add_dotProduct ..)) (fun _ _ _ => Subtype.ext (smul_dotProduct ..))
    (fun _ _ _ => Subtype.ext (dotProduct_add ..)) fun _ _ _ => Subtype.ext (dotProduct_smul ..)
  refine ⟨.ofBijective f ⟨fun u u' h =>
    Subtype.ext ((dotProductEquiv E ι).injective (LinearMap.ext_on hX fun x hx => ?_)),
    fun φ => ?_⟩, fun _ _ => rfl⟩
  · exact congrArg Subtype.val (LinearMap.congr_fun h ⟨x, hx⟩)
  · obtain ⟨e, he⟩ := exists_equiv_span (X := X)
    obtain ⟨u, hu⟩ := (dotProductEquiv E ι).surjective (((TensorProduct.isBaseChange (𝓞 E) X E).lift
      (Algebra.linearMap _ E ∘ₗ φ)) ∘ₗ e.symm.toLinearMap ∘ₗ (LinearEquiv.ofTop _ hX).symm.toLinearMap)
    have represents (x : X) : u ⬝ᵥ x = φ x := by
      have one_tmul : (LinearEquiv.ofTop _ hX).symm x = e (1 ⊗ₜ x) := Subtype.ext (by simp [he])
      refine (LinearMap.congr_fun hu x).trans ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, one_tmul, e.symm_apply_apply]
      exact IsBaseChange.lift_eq _ _ x
    exact ⟨⟨u, fun x hx => represents ⟨x, hx⟩ ▸ (φ _).2⟩, LinearMap.ext fun x => Subtype.ext (represents x)⟩

/-- PAPER. P01 Definition 10.3 (c): `tensorSpan X Y` is the tensor product. -/
theorem exists_equiv_tensorSpan [Fintype ι] : ∃ e : X ⊗[𝓞 E] Y ≃ₗ[𝓞 E] tensorSpan X Y,
    ∀ (x : X) (y : Y), (e (x ⊗ₜ y) : ι × κ → E) = tensorOfTwo (x : ι → E) (y : κ → E) := by
  let c := (IsLocalization.moduleTensorEquiv (nonZeroDivisors (𝓞 E)) E (ι → E) (κ → E)).symm.trans
    ((Pi.basisFun E ι).tensorProduct (Pi.basisFun E κ)).equivFun
  let f := c.toLinearMap.restrictScalars (𝓞 E) ∘ₗ TensorProduct.map X.subtype Y.subtype
  have f_tmul (x : X) (y : Y) : f (x ⊗ₜ y) = tensorOfTwo (x : ι → E) (y : κ → E) := funext fun p =>
    (Basis.tensorProduct_repr_tmul_apply _ _ (x : ι → E) (y : κ → E) p.1 p.2).trans (mul_comm ..)
  have injective : Function.Injective f :=
    c.injective.comp (map_injective_of_flat_flat _ _ X.injective_subtype Y.injective_subtype)
  have range_eq : LinearMap.range f = tensorSpan X Y := by
    rw [LinearMap.range_eq_map f, ← span_tmul_eq_top, Submodule.map_span, tensorSpan]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
      exact ⟨x, x.2, y, y.2, f_tmul x y⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨_, ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl⟩, f_tmul _ _⟩
  obtain ⟨e, he⟩ := exists_equiv_of_injective f injective range_eq
  exact ⟨e, fun x y => (he _).trans (f_tmul x y)⟩

/-- PAPER. P01 Definition 10.3 (c): `exteriorPowerModule g X` is the exterior power. -/
theorem exists_equiv_wedgeMod {X : Submodule (𝓞 E) (Fin δ → E)} (hX : X.FG) (g : ℕ) :
    ∃ e : ⋀[𝓞 E]^g X ≃ₗ[𝓞 E] exteriorPowerModule g X, ∀ x : Fin g → X,
      (e (exteriorPower.ιMulti (𝓞 E) g x) : IndexSubset δ g → E) = wedge fun i => (x i : Fin δ → E) := by
  have := Module.Finite.iff_fg.2 hX
  have := projective_of_fg hX
  let f : ⋀[𝓞 E]^g X →ₗ[𝓞 E] (IndexSubset δ g → E) := exteriorPower.alternatingMapLinearEquiv
    ⟨(wedge.toMultilinearMap.restrictScalars (𝓞 E)).compLinearMap fun _ => X.subtype, fun x i j h hij =>
      funext fun S => det_zero_of_row_eq hij (congrArg (fun y : X => y.1 ∘ S.increasingList) h)⟩
  have f_wedge (x) : f (exteriorPower.ιMulti (𝓞 E) g x) = wedge fun i => (x i : Fin δ → E) :=
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti ..
  obtain ⟨n, p, s, -, -, hs⟩ := Module.Finite.exists_comp_eq_id_of_projective (𝓞 E) X
  obtain ⟨A, hA⟩ := (⟨X, hX, .std⟩ : HermitianLattice E (Fin δ)).exists_matrix ((Algebra.linearMap _ E).compLeft _ ∘ₗ s)
  let c := ((Pi.basisFun (𝓞 E) (Fin n)).exteriorPower g).equivFun
  have square : (compound g A).mulVecLin.restrictScalars (𝓞 E) ∘ₗ f =
      (Algebra.linearMap _ E).compLeft _ ∘ₗ c.toLinearMap ∘ₗ exteriorPower.map g s := by
    ext x S
    have entries : (fun i => A *ᵥ (x i : Fin δ → E)) = fun i a => algebraMap _ E (s (x i) a) :=
      funext fun i => (hA _).symm
    simp [f_wedge, compound_mulVec_wedge, entries, c, exteriorPower.basis_repr_apply]
    exact congrFun (wedge_castVec (algebraMap (𝓞 E) E) fun i => s (x i)) S
  have injective : Function.Injective f := by
    refine .of_comp (f := (compound g A).mulVec) fun z z' h => ?_
    have other_side := RingOfIntegers.coe_injective.comp_left.comp
      (c.injective.comp (exteriorPower.map_injective p hs))
    exact other_side ((LinearMap.congr_fun square z).symm.trans (h.trans (LinearMap.congr_fun square z')))
  have range_eq : LinearMap.range f = exteriorPowerModule g X := by
    rw [LinearMap.range_eq_map f, ← exteriorPower.ιMulti_span, Submodule.map_span, exteriorPowerModule, wedgeSpan]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨_, fun i => (x i).2, f_wedge x⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨fun i => ⟨x i, hx i⟩, rfl⟩, f_wedge _⟩
  obtain ⟨e, he⟩ := exists_equiv_of_injective f injective range_eq
  exact ⟨e, fun x => (he _).trans (f_wedge x)⟩

omit [NumberField E] in
/-- PAPER. P01 Definition 10.3 (b): the module of `M.quotient W` is the quotient module. -/
theorem HermitianLattice.exists_equiv_quot [Fintype ι] {𝕜 : Type} [RCLike 𝕜] [DecidableEq ι]
    (M : HermitianLattice E ι 𝕜) (W : M.Saturated) :
    ∃ e : (M.carrierModule ⧸ W.1.submoduleOf M.carrierModule) ≃ₗ[𝓞 E] (M.quotient W).carrierModule,
      ∀ x : M.carrierModule, (e (Submodule.Quotient.mk x) : _ → E) = quotientMatrix W.span *ᵥ (x : ι → E) := by
  let f := (quotientMatrix W.span).mulVecLin.restrictScalars (𝓞 E) ∘ₗ M.carrierModule.subtype
  have ker_eq : W.1.submoduleOf M.carrierModule = LinearMap.ker f := Submodule.ext fun x =>
    ⟨fun h => (ker_quotientMatrix W.span).ge (Submodule.subset_span h), fun h => W.2.mem x x.2
      ((ker_quotientMatrix W.span).le h)⟩
  obtain ⟨e, he⟩ := exists_equiv_of_injective (Submodule.liftQ _ f ker_eq.le)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ ker_eq.ge)) (Z := (M.quotient W).carrierModule)
    (by rw [Submodule.range_liftQ, LinearMap.range_comp, Submodule.range_subtype]; rfl)
  exact ⟨e, fun x => he _⟩

/-- PAPER. After P01 Definition 10.4, extension of scalars to the ring of integers of an extension: `extendMod E' X` is
`𝓞' ⊗_𝓞 X`, by the natural map. -/
theorem exists_equiv_extendMod [Fintype ι] (E' : Type) [Field E'] [Algebra E E'] (X : Submodule (𝓞 E) (ι → E)) :
    ∃ e : 𝓞 E' ⊗[𝓞 E] X ≃ₗ[𝓞 E'] extendMod E' X,
    ∀ (a : 𝓞 E') (x : X), (e (a ⊗ₜ x) : ι → E') = a • fun i => algebraMap E E' (x.1 i) := by
  classical
  let c := (IsLocalization.moduleTensorEquiv (nonZeroDivisors (𝓞 E)) E E' (ι → E)).symm.trans
    (piScalarRight E E E' ι)
  let f : 𝓞 E' ⊗[𝓞 E] X →ₗ[𝓞 E'] (ι → E') :=
    ((Pi.algebraMap ι E E').restrictScalars (𝓞 E) ∘ₗ X.subtype).liftBaseChange (𝓞 E')
  have injective : Function.Injective f := by
    have factor (z) : f z = c (TensorProduct.map (IsScalarTower.toAlgHom (𝓞 E) (𝓞 E') E').toLinearMap X.subtype z) := by
      induction z with
      | add _ _ h h' => simp only [map_add, h, h']
      | tmul a x =>
        ext i
        change _ = piScalarRight E E E' ι ((a : E') ⊗ₜ (x : ι → E)) i
        simp [f, Algebra.smul_def, mul_comm, Pi.algebraMap]
    rw [funext factor]
    exact c.injective.comp (map_injective_of_flat_flat _ _ RingOfIntegers.coe_injective X.injective_subtype)
  refine ⟨(LinearEquiv.ofInjective f injective).trans (.ofEq _ _ ?_), fun a x => rfl⟩
  rw [LinearMap.range_liftBaseChange, LinearMap.range_comp, Submodule.range_subtype]
  rfl

end Modules

end QL

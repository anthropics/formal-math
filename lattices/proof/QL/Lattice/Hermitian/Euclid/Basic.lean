/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Metric.Real
public import QL.Lattice.Hermitian.Module.Rank
public import QLStatement.Base.Lattice.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import QL.Lattice.Euclid.Sub.Saturated
import QL.NumberField.Ideal.Codifferent
import QL.NumberField.Place.Span

/-! # A submodule of `E^ι` with a metric as a Euclidean lattice (P01 Definitions 15.4, 15.6) -/

public section

namespace QL

open NumberField Module Matrix
open scoped InnerProductSpace nonZeroDivisors ComplexOrder

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {ι : Type} {F : Type} [NormedAddCommGroup F] {φ : (ι → E) →+ F}
  {W W' : Submodule (𝓞 E) (ι → E)}

theorem mem_imageZ {y : F} : y ∈ imageZ φ W ↔ ∃ x ∈ W, φ x = y := Iff.rfl

theorem imageZ_mono (h : W ≤ W') : imageZ φ W ≤ imageZ φ W' := Submodule.map_mono h

variable [NumberField E]

variable (E) in
/-- The determinant `(|disc E| / N^N)^(1/2)` of `𝓞` for the norm `‖x‖² = mean_v x_v²`. -/
@[expose] noncomputable def intCovol : ℝ := √(|(discr E : ℝ)| / (finrank ℚ E : ℝ) ^ finrank ℚ E)

@[sign] theorem intCovol_pos : 0 < intCovol E :=
  Real.sqrt_pos.2 (div_pos (abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero E))) (pow_pos degree_pos _))

namespace Metric

variable [Fintype ι] (h : Metric E ι 𝕜)

/-- The Euclidean norm `‖x‖` (P01 Definition 15.4). -/
@[expose] noncomputable def norm (x : ι → E) : ℝ := √(h.inner x x)

/-- An isometry of `⊕_v 𝕜^ι`, with the Euclidean norm of `h`, into a standard Euclidean space. -/
@[expose] noncomputable def embR : (Place E 𝕜 → ι → 𝕜) →ₗ[ℝ] EuclideanSpace 𝕜 (Place E 𝕜 × ι) where
  toFun x := WithLp.toLp 2 fun p => (√(finrank ℚ E))⁻¹ • ((h.exists_root p.1).choose *ᵥ x p.1) p.2
  map_add' x y := by ext p; simp [mulVec_add]
  map_smul' c x := by ext p; simp [mulVec_smul, smul_comm c]

/-- The embedding of `E^ι` in a Euclidean space. -/
@[expose] noncomputable def emb : (ι → E) →ₗ[ℚ] EuclideanSpace 𝕜 (Place E 𝕜 × ι) where
  toFun x := h.embR fun v => atPlace v x
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext
    simp
  map_smul' c x := by
    rw [RingHom.id_apply, ← Rat.cast_smul_eq_qsmul ℝ c (h.embR _), ← map_smul]
    congr 1
    ext
    simp [Rat.smul_def, RCLike.real_smul_eq_coe_mul]

/-- The submodule `W` as a Euclidean lattice (P01 Definition 15.4). -/
@[expose] noncomputable def euclid (W : Submodule (𝓞 E) (ι → E)) : Submodule ℤ (EuclideanSpace 𝕜 (Place E 𝕜 × ι)) :=
  imageZ h.emb.toAddMonoidHom W

/-- The determinant of `W` for the Euclidean norm. -/
@[expose] noncomputable def covol (W : Submodule (𝓞 E) (ι → E)) : ℝ := Euclid.covolume (h.euclid W)

theorem inner_embR (x y : Place E 𝕜 → ι → 𝕜) :
    ⟪h.embR x, h.embR y⟫_ℝ = mean fun v => RCLike.re (h.form v (x v) (y v)) := by
  rw [real_inner_comm, PiLp.inner_apply, Fintype.sum_prod_type, mean, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  conv_rhs => rw [form_eq, (h.exists_root v).choose_spec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, dotProduct,
    map_sum, Finset.sum_div, ← Real.mul_self_sqrt (degree_pos (E := E)).le]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [embR, LinearMap.coe_mk, AddHom.coe_mk, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_eq_re_inner 𝕜, RCLike.inner_apply', div_eq_inv_mul, mul_inv, mul_assoc]
  rfl

theorem embR_bijective : Function.Bijective h.embR := by
  have hi : Function.Injective h.embR := (injective_iff_map_eq_zero _).2 fun x hx => funext fun v => by
    have e := le_mul_mean (fun v => h.squaredNormOver_nonneg v (x v)) v
    simp only [squaredNormOver, ← inner_embR, hx, inner_zero_left, mul_zero] at e
    exact by_contra fun h0 => (h.squaredNormOver_pos v h0).not_ge e
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_pi_fintype, mul_assoc])).1 hi⟩

theorem inner_emb (x y : ι → E) : ⟪h.emb x, h.emb y⟫_ℝ = h.inner x y :=
  h.inner_embR (fun v => atPlace v x) fun v => atPlace v y

theorem norm_emb (x : ι → E) : ‖h.emb x‖ = h.norm x := by rw [norm, ← inner_emb, norm_eq_sqrt_real_inner]

theorem inner_self (x : ι → E) : h.inner x x = mean fun v => h.squaredNormAt v x := rfl

theorem inner_real (h : Metric E ι) (x y : ι → E) : h.inner x y = mean fun v => h.bilinearAt v x y := rfl

theorem Over.inner_eq [IsTotallyReal E] {h : Metric E ι} {G : Matrix ι ι E} (hG : h.Over G) (x y : ι → E) :
    h.inner x y = (tr (x ⬝ᵥ G *ᵥ y) : ℝ) := by
  simp only [inner, hG.bilinearAt_eq, tr_eq_mean, RCLike.re_to_real]

theorem mem_linearSpan_euclid {X : Submodule (𝓞 E) (ι → E)} {x : Place E 𝕜 → ι → 𝕜} :
    h.embR x ∈ linearSpan (h.euclid X) ↔ (∀ v, x v ∈ spanAt X v) ∧ ∀ v, x (star v) = star (x v) := by
  have e : (h.euclid X : Set _) = h.embR '' ((fun y v => atPlace v y) '' X) := by rw [Set.image_image]; rfl
  rw [linearSpan, e, Submodule.apply_mem_span_image_iff_mem_span h.embR_bijective.1]
  exact mem_realSpan_places

/-- The coordinates `φ` carry the Euclidean norm of `h` to the norm of `F`. -/
@[expose] def Realizes (φ : (ι → E) →+ F) : Prop := ∀ x, ‖φ x‖ = h.norm x

theorem realizes_emb : h.Realizes h.emb.toAddMonoidHom := h.norm_emb

variable [AllPlaces E 𝕜]

theorem emb_injective : Function.Injective h.emb := fun x y e =>
  funext fun i => (Classical.arbitrary (Place E 𝕜)).injective (congrFun₂
    (h.embR_bijective.1 e : (fun v => atPlace v x) = fun v => atPlace v y) (Classical.arbitrary _) i)

private theorem linearIndependent_emb {σ : Type} (b : Basis σ ℤ W) : LinearIndependent ℝ fun i => h.emb (b i) :=
  ((linearIndependent_atPlaces (𝕜 := 𝕜) ((b.linearIndependent.map' (W.subtype.restrictScalars ℤ)
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)).localization ℚ ℤ⁰)).restrict_scalars' ℝ).map' h.embR
    (LinearMap.ker_eq_bot.2 h.embR_bijective.1)

namespace Realizes

variable {h} (r : h.Realizes φ)
include r

theorem injective : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun x hx =>
  h.emb_injective (by rw [map_zero, ← norm_eq_zero, h.norm_emb, ← r, hx, norm_zero])

theorem apply_mem_imageZ {x : ι → E} : φ x ∈ imageZ φ W ↔ x ∈ W :=
  ⟨fun ⟨_, hy, e⟩ => r.injective e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem imageZ_le_iff : imageZ φ W ≤ imageZ φ W' ↔ W ≤ W' :=
  ⟨fun h x hx => r.apply_mem_imageZ.1 (h ⟨x, hx, rfl⟩), imageZ_mono⟩

/-- `W` and its image are isomorphic groups. -/
@[expose] noncomputable def equiv (W : Submodule (𝓞 E) (ι → E)) : W ≃ₗ[ℤ] imageZ φ W :=
  (W.restrictScalars ℤ).equivMapOfInjective φ.toIntLinearMap r.injective

theorem rk_imageZ : latticeRank (imageZ φ W) = moduleRank W * finrank ℚ E :=
  (r.equiv W).finrank_eq.symm.trans finrank_int_eq_moduleRank_mul

variable [InnerProductSpace ℝ F]

omit [AllPlaces E 𝕜] in
theorem inner_eq (x y : ι → E) : ⟪φ x, φ y⟫_ℝ = h.inner x y := by
  simp only [← h.inner_emb, real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
    h.norm_emb, r _]

theorem isBasis {σ : Type} [Finite σ] (b : Basis σ ℤ W) : IsBasis (fun i => φ (b i)) (imageZ φ W) := by
  classical
  have := Fintype.ofFinite σ
  refine ⟨posDef_gram_iff_linearIndependent.1 ?_, (isBasis_of_basis (b.map (r.equiv W))).spannedLattice_eq⟩
  convert posDef_gram_of_linearIndependent (h.linearIndependent_emb b) using 1
  exact Matrix.ext fun _ _ => (r.inner_eq ..).trans (h.inner_emb ..).symm

/-- The determinant through a `ℤ`-basis. -/
theorem covol_sq [FiniteDimensional ℝ F] {σ : Type} [Fintype σ] [DecidableEq σ] (b : Basis σ ℤ W) :
    Euclid.covolume (imageZ φ W) ^ 2 = (Matrix.of fun i j => h.inner (b i) (b j)).det :=
  (r.isBasis b).covol_sq.trans (congrArg det (Matrix.ext fun _ _ => r.inner_eq ..))

variable [FiniteDimensional ℝ F] (hW : W.FG)
include hW

theorem isLat : Euclid.IsDiscreteLattice (imageZ φ W) :=
  have := finite_int_of_fg hW
  (r.isBasis (finBasis ℤ W)).isLat

/-- The determinant depends only on the group and the Euclidean norm. -/
theorem covol_imageZ : Euclid.covolume (imageZ φ W) = h.covol W := by
  have := finite_int_of_fg hW
  exact (sq_eq_sq₀ (r.isLat hW).covol_pos.le (h.realizes_emb.isLat hW).covol_pos.le).1
    ((r.covol_sq (finBasis ℤ W)).trans (h.realizes_emb.covol_sq _).symm)

omit hW in
/-- The real span of `φ(W)` meets `φ(W')` in the image of the span of `W` over `E`. -/
theorem apply_mem_linearSpan (hW' : W'.FG) (hW : W ≤ W') {x : ι → E} (hx : x ∈ W') :
    φ x ∈ linearSpan (imageZ φ W) ↔ x ∈ Submodule.span E (W : Set (ι → E)) := by
  constructor
  · intro hs
    obtain ⟨d, hd, hm⟩ := (r.isLat hW').exists_nsmul_mem (imageZ_mono hW) ⟨x, hx, rfl⟩ hs
    exact mem_linearSpan_of_smul_mem (Nat.cast_ne_zero.2 hd.ne')
      (r.apply_mem_imageZ.1 (by rwa [Nat.cast_smul_eq_nsmul, map_nsmul]))
  · intro hs
    obtain ⟨d, hd, hm⟩ := exists_nsmul_mem hs
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 hd), ← map_natCast_smul φ E]
    exact Submodule.subset_span ⟨_, hm, rfl⟩

end Realizes

theorem rk_euclid : latticeRank (h.euclid W) = moduleRank W * finrank ℚ E := h.realizes_emb.rk_imageZ

theorem covol_sq {σ : Type} [Fintype σ] [DecidableEq σ] (b : Basis σ ℤ W) :
    h.covol W ^ 2 = (Matrix.of fun i j => h.inner (b i) (b j)).det := h.realizes_emb.covol_sq b

theorem covol_pos (hW : W.FG) : 0 < h.covol W := (h.realizes_emb.isLat hW).covol_pos

end Metric

end QL

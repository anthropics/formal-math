/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Module.Rank
public import QL.LinAlg.Field.Factor
public import QL.NumberField.Place.Vector
import QL.NumberField.Place.Span

/-! # Images, preimages and duals of submodules under matrices -/

public section

namespace QL

open NumberField Matrix

variable {E : Type} [Field E] {ι κ : Type} {X Y : Submodule (𝓞 E) (ι → E)}

theorem ker_quotientMatrix [Fintype ι] [DecidableEq ι] (S : Submodule E (ι → E)) :
    LinearMap.ker (quotientMatrix S).mulVecLin = S := by
  rw [quotientMatrix, ← toLin'_apply', toLin'_toMatrix', LinearEquiv.ker_comp, Submodule.ker_mkQ]

/-- The preimage of a submodule under a matrix. -/
@[expose] def preimageUnder [Fintype κ] (A : Matrix ι κ E) (X : Submodule (𝓞 E) (ι → E)) : Submodule (𝓞 E) (κ → E) :=
  X.comap (A.mulVecLin.restrictScalars (𝓞 E))

theorem mem_imageUnder [Fintype ι] {A : Matrix κ ι E} {X : Submodule (𝓞 E) (ι → E)} {y : κ → E} :
    y ∈ imageUnder A X ↔ ∃ x ∈ X, A *ᵥ x = y := Iff.rfl

theorem mem_preimageUnder [Fintype κ] {A : Matrix ι κ E} {X : Submodule (𝓞 E) (ι → E)} {y : κ → E} :
    y ∈ preimageUnder A X ↔ A *ᵥ y ∈ X := Iff.rfl

theorem mem_dualModule [Fintype ι] {X : Submodule (𝓞 E) (ι → E)} {u : ι → E} :
    u ∈ dualModule X ↔ ∀ x ∈ X, IsIntegral ℤ (u ⬝ᵥ x) := Iff.rfl

theorem fg_preimageUnder {X : Submodule (𝓞 E) (ι → E)} [NumberField E] [Fintype κ] {A : Matrix ι κ E}
    (hA : Function.Injective A.mulVec) (hX : X.FG) : (preimageUnder A X).FG :=
  have := isNoetherian_of_fg_of_noetherian _ hX
  Submodule.fg_of_fg_map_injective (A.mulVecLin.restrictScalars (𝓞 E)) hA
    (Submodule.FG.of_le_of_isNoetherian (Submodule.map_comap_le _ _))

theorem spanAt_id (X : Submodule (𝓞 E) (ι → E)) : spanAt X (.id E) = Submodule.span E X :=
  congrArg (Submodule.span E) (Set.image_id _)

variable [Fintype ι]

theorem imageUnder_one [DecidableEq ι] (X : Submodule (𝓞 E) (ι → E)) : imageUnder (1 : Matrix ι ι E) X = X := by
  ext x
  simp [mem_imageUnder]

theorem imageUnder_mono (A : Matrix κ ι E) (h : X ≤ Y) : imageUnder A X ≤ imageUnder A Y := Submodule.map_mono h

theorem span_imageUnder (A : Matrix κ ι E) (X : Submodule (𝓞 E) (ι → E)) :
    Submodule.span E (imageUnder A X : Set (κ → E)) = (Submodule.span E (X : Set (ι → E))).map A.mulVecLin :=
  (Submodule.map_span _ _).symm

theorem realSpan_imageUnder {𝕜 : Type} [RCLike 𝕜] (B : Matrix κ ι E) (X : Submodule (𝓞 E) (ι → E)) (v : Place E 𝕜) :
    realSpan (imageUnder B X) v = (realSpan X v).map ((B.map v).mulVecLin.restrictScalars ℝ) := by
  rw [realSpan, realSpan, Submodule.map_span, imageUnder, Submodule.map_coe, Set.image_image, Set.image_image]
  exact congrArg (fun f => Submodule.span ℝ (f '' _)) (funext (atPlace_mulVec v B))

/-- A matrix that is injective on `X` is injective on `X_E`. -/
theorem disjoint_span_ker [NumberField E] {A : Matrix κ ι E} (hA : ∀ x ∈ X, A *ᵥ x = 0 → x = 0) :
    Disjoint (Submodule.span E (X : Set (ι → E))) (LinearMap.ker A.mulVecLin) := by
  refine Submodule.disjoint_def.2 fun x hx h0 => ?_
  obtain ⟨d, hd, hm⟩ := exists_nsmul_mem hx
  have := hA _ hm (by rw [mulVec_smul, show A *ᵥ x = 0 from h0, smul_zero])
  exact (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 hd)).1 this

theorem rk_imageUnder [NumberField E] {A : Matrix κ ι E} (hA : ∀ x ∈ X, A *ᵥ x = 0 → x = 0) :
    moduleRank (imageUnder A X) = moduleRank X := by
  rw [moduleRank, span_imageUnder, ← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj (LinearMap.injective_domRestrict_iff.2 (disjoint_span_ker hA)), moduleRank]

variable [Fintype κ]

/-- A matrix that is injective on `X` has a left inverse there. -/
theorem exists_mulVec_mulVec_eq [NumberField E] {A : Matrix κ ι E} (hA : ∀ x ∈ X, A *ᵥ x = 0 → x = 0) :
    ∃ L : Matrix ι κ E, imageUnder L (imageUnder A X) = X ∧ ∀ x ∈ X, L *ᵥ A *ᵥ x = x := by
  set S := Submodule.span E (X : Set (ι → E))
  obtain ⟨L, hL⟩ := Matrix.exists_mul_eq_of_ker_le (B := A * subMat S) (B' := subMat S) fun x (hx : _ *ᵥ x = 0) =>
    Submodule.disjoint_def.1 (disjoint_span_ker hA) _ ((range_subMat _).le ⟨x, rfl⟩) ((mulVec_mulVec ..).trans hx)
  have e x (hx : x ∈ X) : L *ᵥ A *ᵥ x = x := by
    obtain ⟨y, rfl⟩ := (range_subMat S).ge (Submodule.subset_span hx)
    rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hL]
  refine ⟨L, le_antisymm ?_ fun x hx => ⟨_, ⟨x, hx, rfl⟩, e x hx⟩, e⟩
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact Set.mem_of_eq_of_mem (e x hx) hx

theorem imageUnder_imageUnder {σ : Type} (A : Matrix σ κ E) (B : Matrix κ ι E) (X : Submodule (𝓞 E) (ι → E)) :
    imageUnder A (imageUnder B X) = imageUnder (A * B) X := by
  ext z; simp [mem_imageUnder]

/-- The map `C` that `A` induces on the image under `B` is injective if `B` kills what `A` kills. -/
theorem eq_zero_of_mem_imageUnder {σ : Type} {A : Matrix σ ι E} {B : Matrix κ ι E} {C : Matrix σ κ E}
    (factor : C * B = A) (h : ∀ x ∈ X, A *ᵥ x = 0 → B *ᵥ x = 0) : ∀ y ∈ imageUnder B X, C *ᵥ y = 0 → y = 0 := by
  rintro _ ⟨x, hx, rfl⟩ zero
  exact h x hx (factor ▸ (mulVec_mulVec ..).symm.trans zero)

theorem dualModule_imageUnder (B : Matrix κ ι E) (X : Submodule (𝓞 E) (ι → E)) :
    dualModule (imageUnder B X) = preimageUnder Bᵀ (dualModule X) := by
  ext u; simp [mem_dualModule, mem_imageUnder, mem_preimageUnder, mulVec_transpose, dotProduct_mulVec]

theorem preimageUnder_eq_imageUnder [DecidableEq ι] [DecidableEq κ] {A : Matrix ι κ E} {B : Matrix κ ι E}
    (h : A * B = 1) (h' : B * A = 1) (X : Submodule (𝓞 E) (ι → E)) : preimageUnder A X = imageUnder B X := by
  ext u
  exact ⟨fun hu => ⟨_, hu, by simp [h']⟩, fun ⟨x, hx, e⟩ => by
    rwa [mem_preimageUnder, ← e, LinearMap.restrictScalars_apply, mulVecLin_apply, mulVec_mulVec, h, one_mulVec]⟩

theorem forall_dotProduct_eq_zero_iff {A : Matrix ι κ E}
    (h : LinearMap.range A.mulVecLin = Submodule.span E (X : Set (ι → E))) {u : ι → E} :
    (∀ x ∈ X, u ⬝ᵥ x = 0) ↔ Aᵀ *ᵥ u = 0 := by
  classical
  refine ⟨fun hu => funext fun j => ?_, fun hu x hx => ?_⟩
  · have : Submodule.span E (X : Set (ι → E)) ≤ LinearMap.ker (dotProductBilin E E u) := Submodule.span_le.2 hu
    have : u ⬝ᵥ A *ᵥ Pi.single j 1 = 0 := this (h.le ⟨Pi.single j 1, rfl⟩)
    rwa [dotProduct_mulVec, dotProduct_single_one, ← mulVec_transpose] at this
  · obtain ⟨y, rfl⟩ := h.ge (Submodule.subset_span hx)
    rw [mulVecLin_apply, dotProduct_mulVec, ← mulVec_transpose, hu, zero_dotProduct]

/-- The kernel of `B` at `v` is spanned by the kernel of `B`. -/
theorem mem_spanAt_iff {K : Type} [Field K] {W : Submodule (𝓞 E) (ι → E)} {B : Matrix κ ι E}
    (hk : LinearMap.ker B.mulVecLin = Submodule.span E (W : Set (ι → E))) {v : E →+* K} {z : ι → K} :
    z ∈ spanAt W v ↔ B.map v *ᵥ z = 0 := by
  refine ⟨fun hz => (Submodule.span_le.2 ?_ : _ ≤ LinearMap.ker (B.map v).mulVecLin) hz, fun hz => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (atPlace_mulVec v B u).symm.trans ((atPlace_eq_zero v).2 (hk.ge (Submodule.subset_span hu)))
  obtain ⟨y, rfl⟩ := Matrix.exists_eq_map_mulVec (hk.trans (range_subMat _).symm).le hz
  exact map_mulVec_mem_spanAt (range_subMat _).le v _

end QL

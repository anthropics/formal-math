/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Degree.Laws
import QL.LinAlg.Matrix.Select
import QL.LinAlg.Saturated.Image

/-! # The degrees of sublattices, of quotients and in other coordinates -/

public section

namespace QL.HermitianLattice

open NumberField Matrix

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : HermitianLattice E ι 𝕜)

/-! ## Sublattices and coordinates -/

/-- An isometry of `M'` onto a saturated submodule `b` of `M`. -/
theorem exists_emb_of_isometry {M' : HermitianLattice E κ 𝕜} {A : Matrix ι κ E} (b : M.Saturated)
    (hm : imageUnder A M'.carrierModule = b.1)
    (hi : ∀ v, ∀ x ∈ M'.carrierModule, M.metric.squaredNormAt v (A *ᵥ x) = M'.metric.squaredNormAt v x) :
    ∃ e : Degree.Emb M'.degree M.degree ⊥ b, ∀ y, (e y).1 = imageUnder A y.1 := by
  have ker_zero := Metric.eq_zero_of_squaredNormAt_eq hi
  obtain ⟨_, hb⟩ := b
  subst hm
  let iso := Sat.mapIso A.mulVecLin (disjoint_span_ker ker_zero)
  refine ⟨⟨iso.toOrderEmbedding.trans (Sat.embSub ⟨_, hb⟩), ?_, fun y => ?_, fun y => ?_⟩, fun _ => rfl⟩
  · exact (iso.surjective.range_comp (Sat.embSub ⟨_, hb⟩)).trans (Sat.range_embSub _)
  · rw [M.degree.rk_bot]
    exact (rk_imageUnder fun x hx => ker_zero x (y.2.le hx)).symm
  · rw [M.degree.deg_bot, add_zero]
    exact (M'.metric.deg_imageUnder_of_isometry (M'.fg_of_le y.2.le) M.metric fun v x hx => hi v x (y.2.le hx)).symm

/-- The saturated submodules of a saturated submodule. -/
theorem exists_emb_asLattice (b : M.Saturated) :
    ∃ e : Degree.Emb b.asLattice.degree M.degree ⊥ b, ∀ y, (e y).1 = y.1 := by
  classical
  simpa only [imageUnder_one] using
    M.exists_emb_of_isometry (M' := (b.asLattice)) (A := 1) b (imageUnder_one _) fun v x _ => by rw [one_mulVec]; rfl

theorem muMin_asLattice (b : M.Saturated) : b.asLattice.muMin = M.degree.muMinOn ⊥ b :=
  (M.exists_emb_asLattice b).choose.muMin_eq

/-- The saturated submodules of `M ∩ range A`, in the coordinates `A`. -/
theorem exists_emb_pull {A : Matrix ι κ E} (hA : Function.Injective A.mulVec) :
    ∃ e : Degree.Emb (M.pull A hA).degree M.degree ⊥ (M.saturatedCut (LinearMap.range A.mulVecLin)),
      (∀ y, (e y).1 = imageUnder A y.1) ∧ ∀ y, y.1 = preimageUnder A (e y).1 :=
  (M.exists_emb_of_isometry (M.saturatedCut _) (M.imageUnder_pull hA) fun v x _ =>
  (M.metric.squaredNormAt_pullBack A hA v x).symm).imp
    fun e he => ⟨he, fun y => by rw [he]; exact (Submodule.comap_map_eq_of_injective hA _).symm⟩

theorem muMax_reindex (e : ι ≃ κ) : (M.reindex e).muMax = M.muMax := by
  classical
  obtain ⟨hA, h⟩ := M.reindex_eq_pull e
  rw [h, muMax, (M.exists_emb_pull hA).choose.muMax_eq]
  exact congrArg _ ((congrArg _ (range_submatrix_one e)).trans saturatedCut_top)

/-- Transport along an isometry. -/
theorem exists_iso_of_isometry {M' : HermitianLattice E κ 𝕜} {A : Matrix κ ι E}
    (hm : imageUnder A M.carrierModule = M'.carrierModule)
    (hi : ∀ v, ∀ x ∈ M.carrierModule, M'.metric.squaredNormAt v (A *ᵥ x) = M.metric.squaredNormAt v x) :
    ∃ e : Degree.Iso M.degree M'.degree, ∀ W, (e W).1 = imageUnder A W.1 := M'.exists_emb_of_isometry ⊤ hm hi

omit [AllPlaces E 𝕜] in
theorem isIsometryOnto_coords : M.coords.IsIsometryOnto (subMat M.span) M :=
  ⟨(M.imageUnder_pull _).trans
    ((congrArg M.intersection (range_subMat _)).trans
    (congrArg Subtype.val (Sat.satOf_coe (⊤ : M.Saturated)))),
    fun v x _ => (M.metric.squaredNormAt_pullBack _ (subMat_injective _) v x).symm⟩

theorem exists_iso_coords : ∃ e : Degree.Iso M.coords.degree M.degree, ∀ y, (e y).1 = imageUnder (subMat M.span) y.1 :=
  M.coords.exists_iso_of_isometry M.isIsometryOnto_coords.1 M.isIsometryOnto_coords.2

theorem mu_coords : M.coords.slopeOfLattice = M.slopeOfLattice := by
  rw [← degree_mu, ← degree_mu]; exact M.exists_iso_coords.choose.mu_eq

theorem muMin_coords : M.coords.muMin = M.muMin := M.exists_iso_coords.choose.muMin_eq

theorem semistable_coords : M.coords.Semistable ↔ M.Semistable := M.exists_iso_coords.choose.semistable_iff

theorem deg_coords : M.coords.deg = M.deg := by
  obtain ⟨e, -⟩ := M.exists_iso_coords
  simpa [e.map_top, degree_deg_top] using e.deg_eq ⊤

/-! ## Quotients -/

variable [DecidableEq ι] [DecidableEq κ]

/-- The saturated submodules of `b / a` are the `Y / a`, `a ⊆ Y ⊆ b`. -/
theorem exists_emb_pushForward (a b : M.Saturated) (hab : a ≤ b) {B : Matrix κ ι E}
    (hB : Function.Surjective B.mulVec) (hk : LinearMap.ker B.mulVecLin = a.span) :
    ∃ e : Degree.Emb (b.asLattice.pushForward B hB).degree M.degree a b,
      (∀ y, imageUnder B (e y).1 = y.1) ∧ ∀ y, (e y).1 = b.1 ⊓ preimageUnder B y.1 := by
  have range := Sat.range_embComap (f := B.mulVecLin) hab (hk ▸ inf_eq_right.2 (hk.le.trans (Sat.span_le_span.2 hab)))
  have image y : imageUnder B (Sat.embComap B.mulVecLin b y).1 = y.1 := Sat.linearImage_embComap y
  have additive y := M.deg_imageUnder_pushForward a hB hk (range.subset ⟨y, rfl⟩).1 (Sat.embComap B.mulVecLin b y).2.le
  simp only [image] at additive
  exact ⟨⟨Sat.embComap B.mulVecLin b, range, fun y => (additive y).1, fun y => (additive y).2⟩, image, fun _ => rfl⟩

theorem exists_emb_subquotient (a b : M.Saturated) (hab : a ≤ b) :
    ∃ e : Degree.Emb (M.subquotient a b).degree M.degree a b, ∀ y, imageUnder (quotientMatrix a.span) (e y).1 = y.1 :=
  (M.exists_emb_pushForward a b hab _ (ker_quotientMatrix _)).imp fun _ h => h.1

theorem exists_emb_quotient (a : M.Saturated) :
    ∃ e : Degree.Emb (M.quotient a).degree M.degree a ⊤, ∀ y, imageUnder (quotientMatrix a.span) (e y).1 = y.1 :=
  M.exists_emb_subquotient a ⊤ le_top

theorem muMax_subquotient {a b : M.Saturated} (h : a ≤ b) : (M.subquotient a b).muMax = M.degree.muMaxOn a b :=
  (M.exists_emb_subquotient a b h).choose.muMax_eq

theorem muMin_subquotient {a b : M.Saturated} (h : a ≤ b) : (M.subquotient a b).muMin = M.degree.muMinOn a b :=
  (M.exists_emb_subquotient a b h).choose.muMin_eq

theorem mu_subquotient {a b : M.Saturated} (h : a ≤ b) : (M.subquotient a b).slopeOfLattice = M.degree.slope a b :=
  (degree_mu _).symm.trans (M.exists_emb_subquotient a b h).choose.mu_eq

theorem semistable_subquotient {a b : M.Saturated} (h : a ≤ b) :
    (M.subquotient a b).Semistable ↔ M.degree.SemistableOn a b :=
  (M.exists_emb_subquotient a b h).choose.semistable_iff

theorem muMax_quotient (a : M.Saturated) : (M.quotient a).muMax = M.degree.muMaxOn a ⊤ :=
  M.muMax_subquotient (b := ⊤) le_top

theorem mu_quotient (a : M.Saturated) : (M.quotient a).slopeOfLattice = M.degree.slope a ⊤ :=
  M.mu_subquotient (b := ⊤) le_top

end QL.HermitianLattice

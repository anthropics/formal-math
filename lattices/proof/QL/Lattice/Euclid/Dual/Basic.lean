/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Volume.Determinant
public import QL.LinAlg.Euclid.DualFamily
import QL.LinAlg.Field.Rank
public import QL.LinAlg.Form.Lattice

/-! # The dual of a lattice in a Euclidean space

It consists of the vectors of the real span whose inner products with the lattice are integers; its determinant is the
inverse of the lattice's. -/

public section

namespace QL.Euclid

open Module Matrix Submodule
open LinearMap.BilinForm (isBasis_dualFamily dualLattice_dualLattice mem_dualLattice)
open scoped InnerProductSpace Pointwise

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Λ Λ' : Submodule ℤ E} {x : E}

theorem mem_dual : x ∈ dual Λ ↔ x ∈ linearSpan Λ ∧ ∀ y ∈ Λ, ∃ z : ℤ, ⟪x, y⟫_ℝ = z :=
  mem_dualLattice

theorem dual_anti (le : Λ' ≤ Λ) (e : linearSpan Λ ≤ linearSpan Λ') : dual Λ ≤ dual Λ' :=
  fun _ hx => ⟨e hx.1, fun y hy => hx.2 y (le hy)⟩

theorem IsFullRankLattice.mem_dual (h : IsFullRankLattice Λ) : x ∈ dual Λ ↔ ∀ y ∈ Λ, ∃ z : ℤ, ⟪x, y⟫_ℝ = z := by
  simp [Euclid.mem_dual, h.top]

@[simp] theorem dual_bot : dual (⊥ : Submodule ℤ E) = ⊥ := eq_bot_iff.2 fun _ hx => by simpa [linearSpan] using hx.1

theorem dual_smul {c : ℝ} (hc : c ≠ 0) (Λ : Submodule ℤ E) : dual (c • Λ) = c⁻¹ • dual Λ := by
  ext x
  rw [mem_smul_iff (inv_ne_zero hc), inv_inv, mem_dual, mem_dual, linearSpan_smul hc, Submodule.smul_mem_iff _ hc]
  simp [mem_smul, inner_smul_left, inner_smul_right]

/-- The dual family of a basis is a basis of the dual. -/
theorem _root_.QL.IsBasis.dual {m : ℕ} {b : Fin m → E} (hb : IsBasis b Λ) :
    IsBasis (dualFamily b) (dual Λ) :=
  isBasis_dualFamily (isAnisotropic_innerₗ.isUnit_gramOn hb.indep) hb

/-- The lattice spanned by an orthonormal family is its own dual. -/
theorem dual_span_of_orthonormal {ι : Type} [Fintype ι] {v : ι → E} (hv : Orthonormal ℝ v) :
    dual (Submodule.span ℤ (Set.range v)) = Submodule.span ℤ (Set.range v) := by
  classical
  have one : gramOn (innerₗ E) v = 1 := gram_eq_one_iff_orthonormal.2 hv
  refine (isBasis_dualFamily (B := innerₗ E) (by simp [one])
    (isBasis_spannedLattice hv.linearIndependent)).spannedLattice_eq.symm.trans ?_
  exact congrArg spannedLattice (funext fun i => by simp [LinearMap.BilinForm.dualFamily, one, one_apply])

theorem dual_span_singleton (hx : x ≠ 0) : dual (ℤ ∙ x) = ℤ ∙ (‖x‖ ^ 2)⁻¹ • x := by
  rw [← (isBasis_single hx).dual.spannedLattice_eq, spannedLattice, Set.range_unique,
    show dualFamily ![x] default = _ from dualFamily_last (isBasis_single hx).indep]
  exact congrArg (fun y => ℤ ∙ (‖y‖ ^ 2)⁻¹ • y) (InnerProductSpace.gramSchmidt_bot ℝ ![x])

/-- If `Ψ` is the inverse of the adjoint of `Φ` on the span of `Λ`, the dual of `Φ Λ` is `Ψ Λ^*`. -/
theorem dual_linearImage_of_inner {Φ Ψ : E →ₗ[ℝ] F} (range : (linearSpan Λ).map Φ = (linearSpan Λ).map Ψ)
    (h : ∀ x ∈ linearSpan Λ, ∀ y ∈ Λ, ⟪Ψ x, Φ y⟫_ℝ = ⟪x, y⟫_ℝ) : dual (linearImage Φ Λ) = linearImage Ψ (dual Λ) := by
  ext y
  rw [mem_dual, linearSpan_linearImage, range]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, integral⟩
    exact ⟨x, mem_dual.2 ⟨hx, fun z hz => h x hx z hz ▸ integral _ ⟨z, hz, rfl⟩⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact ((mem_dual.1 hx).2 z hz).imp fun _ e => (h x hx.1 z hz).trans e

theorem dual_linearImage (φ : E →ₗᵢ[ℝ] F) (Λ : Submodule ℤ E) :
    dual (linearImage φ.toLinearMap Λ) = linearImage φ.toLinearMap (dual Λ) :=
  dual_linearImage_of_inner rfl fun x _ y _ => φ.inner_map_map x y

/-! ## The dual of a lattice is a lattice, of the inverse determinant -/

variable [FiniteDimensional ℝ E]

instance IsDiscreteLattice.isLat_dual [h : IsDiscreteLattice Λ] : IsDiscreteLattice (dual Λ) :=
  have ⟨_, hb⟩ := exists_isBasis h
  hb.dual.isLat

/-- The determinant of the dual lattice is the inverse of the determinant. -/
theorem IsDiscreteLattice.covol_dual (h : IsDiscreteLattice Λ) : covolume (dual Λ) * covolume Λ = 1 := by
  obtain ⟨b, hb⟩ := exists_isBasis h
  refine (pow_eq_one_iff_of_nonneg (mul_nonneg h.isLat_dual.covol_pos.le h.covol_pos.le) two_ne_zero).1 ?_
  rw [mul_pow, hb.dual.covol_sq, gram_dualFamily hb.indep, hb.covol_sq,
      det_nonsing_inv, Ring.inverse_eq_inv',
    inv_mul_cancel₀ hb.posDef_gram.det_pos.ne']

theorem IsDiscreteLattice.covol_dual_eq (Λ : Submodule ℤ E) [h : IsDiscreteLattice Λ] :
    covolume (dual Λ) = 1 / covolume Λ := eq_one_div_of_mul_eq_one_left h.covol_dual

/-- A lattice that is its own dual has determinant `1`. -/
theorem IsDiscreteLattice.covol_eq_one (h : IsDiscreteLattice Λ) (hd : dual Λ = Λ) : covolume Λ = 1 :=
  (pow_eq_one_iff_of_nonneg h.covol_pos.le two_ne_zero).1 (by rw [sq, ← h.covol_dual, hd])

theorem IsDiscreteLattice.rk_dual (Λ : Submodule ℤ E) [h : IsDiscreteLattice Λ] :
    latticeRank (dual Λ) = latticeRank Λ :=
  have ⟨_, hb⟩ := exists_isBasis h
  hb.dual.latticeRank_eq

theorem IsDiscreteLattice.nd_dual (h : IsDiscreteLattice Λ) : normalizedDet (dual Λ) = 1 / normalizedDet Λ := by
  rw [normalizedDet, normalizedDet, h.rk_dual, h.covol_dual_eq, one_div, Real.inv_rpow h.covol_pos.le, one_div]

theorem IsDiscreteLattice.linearSpan_dual (Λ : Submodule ℤ E) [h : IsDiscreteLattice Λ] :
    linearSpan (dual Λ) = linearSpan Λ :=
  have ⟨_, hb⟩ := exists_isBasis h
  hb.dual.linearSpan_eq.trans
    ((LinearMap.BilinForm.span_dualFamily (isAnisotropic_innerₗ.isUnit_gramOn hb.indep)).trans hb.linearSpan_eq.symm)

instance [DiscreteTopology Λ] [IsZLattice ℝ Λ] : IsZLattice ℝ (dual Λ) :=
  ⟨(IsDiscreteLattice.linearSpan_dual Λ).trans (linearSpan_full Λ)⟩

theorem IsDiscreteLattice.dual_dual (Λ : Submodule ℤ E) [h : IsDiscreteLattice Λ] : dual (dual Λ) = Λ :=
  have ⟨_, hb⟩ := exists_isBasis h
  dualLattice_dualLattice isAnisotropic_innerₗ hb

theorem IsFullRankLattice.dual (h : IsFullRankLattice Λ) : IsFullRankLattice (dual Λ) :=
  ⟨h.isLattice.isLat_dual, h.isLattice.linearSpan_dual.trans h.top⟩

theorem IsDiscreteLattice.dual_eq_bot_iff [h : IsDiscreteLattice Λ] : dual Λ = ⊥ ↔ Λ = ⊥ := by
  rw [← h.isLat_dual.rk_eq_zero_iff, h.rk_dual, h.rk_eq_zero_iff]

theorem IsDiscreteLattice.dual_ne_bot (h : IsDiscreteLattice Λ) (h0 : Λ ≠ ⊥) : dual Λ ≠ ⊥ := h.dual_eq_bot_iff.not.2 h0

/-! ## Adjoint maps -/

variable [FiniteDimensional ℝ F]

/-- The adjoint of the restriction of `f` to `V` is `π_V ∘ fᵀ`. -/
theorem inner_starProjection_adjoint (f : E →ₗ[ℝ] F) {V : Submodule ℝ E} (hx : x ∈ V) (w : F) :
    ⟪V.starProjection (f.adjoint w), x⟫_ℝ = ⟪w, f x⟫_ℝ := by
  rw [Submodule.starProjection_inner_of_mem hx, LinearMap.adjoint_inner_left]

/-- The adjoint of a map of lattices is a map of the dual lattices. -/
theorem linearImage_adjoint_dual_le {f : E →ₗ[ℝ] F} {M : Submodule ℤ F} (le : linearImage f Λ ≤ M) :
    linearImage (((linearSpan Λ).starProjection : E →ₗ[ℝ] E) ∘ₗ f.adjoint) (dual M) ≤ dual Λ := by
  rintro _ ⟨w, hw, rfl⟩
  exact mem_dual.2 ⟨starProjection_apply_mem .., fun x hx => ((mem_dual.1 hw).2 _ (le ⟨x, hx, rfl⟩)).imp fun z e =>
    (inner_starProjection_adjoint f (subset_span hx) w).trans e⟩

theorem dual_linearImage_equiv (full : linearSpan Λ = ⊤) (e : E ≃ₗ[ℝ] F) :
    dual (linearImage e.toLinearMap Λ) = linearImage e.symm.toLinearMap.adjoint (dual Λ) := by
  have onto : LinearMap.range e.symm.toLinearMap.adjoint = ⊤ := LinearMap.range_eq_top.2 fun y =>
    ⟨e.toLinearMap.adjoint y, by simp [← LinearMap.comp_apply, ← LinearMap.adjoint_comp]⟩
  refine dual_linearImage_of_inner (by rw [full, Submodule.map_top, Submodule.map_top, onto, e.range]) fun x _ y _ => ?_
  simp [LinearMap.adjoint_inner_left]

/-- The map that is dual to the inverse of `f`. -/
theorem Distorts.exists_dual {a b : ℝ} {f : E →ₗ[ℝ] F} (h : Distorts a b f (linearSpan Λ)) :
    ∃ g : E →ₗ[ℝ] F, Distorts b⁻¹ a⁻¹ g (linearSpan Λ) ∧ linearImage g (dual Λ) = dual (linearImage f Λ) ∧
      ∀ w, ∀ x ∈ linearSpan Λ, ⟪g w, f x⟫_ℝ = ⟪w, x⟫_ℝ := by
  obtain ⟨B, back, -⟩ := exists_linearImage_linearImage_eq h.disjoint_ker
  let g : E →ₗ[ℝ] F := (((linearSpan Λ).map f).starProjection : F →ₗ[ℝ] F) ∘ₗ B.adjoint
  have mem (w) : g w ∈ (linearSpan Λ).map f := starProjection_apply_mem ..
  have adj (w) {y} (hy : y ∈ (linearSpan Λ).map f) : ⟪g w, y⟫_ℝ = ⟪w, B y⟫_ℝ := inner_starProjection_adjoint B hy w
  have pairing (w x) (hx : x ∈ linearSpan Λ) : ⟪g w, f x⟫_ℝ = ⟪w, x⟫_ℝ := by rw [adj w (mem_map_of_mem hx), back x hx]
  have hg : Distorts b⁻¹ a⁻¹ g (linearSpan Λ) := ⟨inv_pos.2 h.upper_pos, inv_pos.2 h.lower_pos,
    fun w hw => (inv_mul_le_iff₀ h.upper_pos).2 (h.norm_le_of_inner hw fun x hx => (pairing w x hx).symm),
    fun w _ => (h.symm back).norm_le_of_inner (mem w) fun _ => adj w⟩
  have rank {f : E →ₗ[ℝ] F} (inj : Disjoint (linearSpan Λ) (LinearMap.ker f)) :
      Module.finrank ℝ ((linearSpan Λ).map f) = Module.finrank ℝ (linearSpan Λ) := by
    rw [← f.finrank_map_add_finrank_inf_ker (linearSpan Λ), disjoint_iff.1 inj, finrank_bot, add_zero]
  have range : (linearSpan Λ).map g = (linearSpan Λ).map f :=
    eq_of_le_of_finrank_eq (map_le_iff_le_comap.2 fun w _ => mem w)
    ((rank hg.disjoint_ker).trans (rank h.disjoint_ker).symm)
  exact ⟨g, hg, (dual_linearImage_of_inner range.symm fun w _ x hx => pairing w x (subset_span hx)).symm, pairing⟩

theorem BiLipschitz.dual {a b : ℝ} {M : Submodule ℤ F} (h : BiLipschitz a b Λ M) :
    BiLipschitz b⁻¹ a⁻¹ (dual Λ) (dual M) := by
  obtain ⟨hL, f, rfl, hf⟩ := h
  obtain ⟨g, hg, image, -⟩ := hf.exists_dual
  exact ⟨hL.isLat_dual, g, image, hL.linearSpan_dual ▸ hg⟩

end QL.Euclid

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Hermitian.Degree.Covolume
public import QL.Lattice.Hermitian.Euclid.Quotient
import QL.Lattice.Euclid.Dual.Basic
import QL.LinAlg.Matrix.Inverse
public import QL.NumberField.Place.Rational
public import PaperDetails.Common.Gram

/-! # Euclidean lattices are the lattices over `𝓞 = ℤ` -/

public section

namespace QL

open NumberField Module Matrix
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ : (ι → ℚ) →+ F}

/-- After P01 Definition 10.3: for `𝓞 = ℤ` the Euclidean norm is the norm at the only place. -/
theorem Metric.norm_rat (h : Metric ℚ ι) (v : Place ℚ) (x : ι → ℚ) : h.norm x = h.normAt v x :=
  congrArg _ (mean_rat v _)

namespace Metric.Realizes

variable {h : Metric ℚ ι} (r : h.Realizes φ) {X : Submodule (𝓞 ℚ) (ι → ℚ)}
include r

theorem deg_rat [FiniteDimensional ℝ F] (hX : X.FG) : h.degree X = -Real.log (Euclid.covolume (imageZ φ X)) := by
  simp [h.deg_eq_covol hX, r.covol_imageZ hX, intCovol, Rat.numberField_discr]

omit [InnerProductSpace ℝ F] in
theorem rk_rat : moduleRank X = latticeRank (imageZ φ X) := by
  simp [r.rk_imageZ]

omit r [Fintype ι] [InnerProductSpace ℝ F] in
/-- The subgroups of `φ(X)` are the images of the submodules of `X`. -/
theorem exists_imageZ_eq {Y : Submodule ℤ F} (hY : Y ≤ imageZ φ X) : ∃ T ≤ X, imageZ φ T = Y := by
  let T : Submodule (𝓞 ℚ) (ι → ℚ) := ⟨(Y.toAddSubgroup.comap φ).toAddSubmonoid, fun a x (hx : φ x ∈ Y) => by
    obtain ⟨z, rfl⟩ := exists_intCast_eq a
    change φ _ ∈ Y
    rw [Int.cast_smul_eq_zsmul]
    exact (map_zsmul φ z x).symm ▸ Y.smul_mem z hx⟩
  refine ⟨X ⊓ T, inf_le_left, le_antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · obtain ⟨x, hx, rfl⟩ := hY hy
    exact ⟨x, ⟨hx, hy⟩, rfl⟩

end Metric.Realizes

/-- After P01 Definition 10.3: the inner product identifies `X^∨` with the dual lattice `X^*`. -/
theorem HermitianLattice.exists_realizes_dual [DecidableEq ι] {M : HermitianLattice ℚ ι} [M.Full]
    (r : M.metric.Realizes φ) :
    ∃ ψ : (ι → ℚ) →+ F, M.dual.metric.Realizes ψ ∧
      imageZ ψ M.dual.carrierModule = Euclid.dual (imageZ φ M.carrierModule) ∧ ∀ u x, ⟪ψ u, φ x⟫_ℝ = (u ⬝ᵥ x : ℚ) := by
  obtain ⟨v⟩ : Nonempty (Place ℚ) := inferInstance
  obtain ⟨Φ, hΦ, hi, hs⟩ := r.exists_isometry
  let ψ : (ι → ℚ) →+ F := .mk' (fun u => Φ fun w => (M.metric.gram w)⁻¹ *ᵥ atPlace w u) fun u u' => by
    simp only [map_add (atPlace _), mulVec_add]
    exact map_add Φ ..
  have inner_ψ (u) (y : Place ℚ → ι → ℝ) : ⟪ψ u, Φ y⟫_ℝ = atPlace v u ⬝ᵥ y v := by
    rw [real_inner_comm]
    refine (hi _ _).trans ?_
    rw [mean_rat v, mulVec_inv_cancel _ (M.metric.posDef v).det_pos.ne'.isUnit, dotProduct_comm]
  have pair (u x) : ⟪ψ u, φ x⟫_ℝ = (u ⬝ᵥ x : ℚ) := by rw [← hΦ, inner_ψ, ← map_dotProduct, eq_ratCast]
  have mem_sp (u) : ψ u ∈ linearSpan (imageZ φ M.carrierModule) := hs _ _ fun w => (M.fiber_eq_top w).ge trivial
  have mem_dual {u y} (hy : ∀ x, ⟪y, φ x⟫_ℝ = (u ⬝ᵥ x : ℚ)) :
      u ∈ M.dual.carrierModule ↔ ∀ z ∈ imageZ φ M.carrierModule, ∃ k : ℤ, ⟪y, z⟫_ℝ = k := by
    refine ⟨fun h _ ⟨x, hx, e⟩ => ?_, fun h x hx => ?_⟩
    · obtain ⟨k, hk⟩ := isIntegral_rat.1 (h x hx)
      exact ⟨k, e ▸ (hy x).trans (by simp [← hk])⟩
    · obtain ⟨k, hk⟩ := h _ ⟨x, hx, rfl⟩
      exact isIntegral_rat.2 ⟨k, by exact_mod_cast hk.symm.trans (hy x)⟩
  refine ⟨ψ, fun u => ?_, le_antisymm ?_ fun y hy => ?_, pair⟩
  · rw [norm_eq_sqrt_real_inner, Metric.norm, Metric.inner_self, mean_rat v, Metric.squaredNormAt_real]
    exact congrArg _ ((inner_ψ u _).trans (by rw [← Metric.gram_dualMetric_real]; rfl))
  · rintro _ ⟨u, hu, rfl⟩
    exact Euclid.mem_dual.2 ⟨mem_sp u, (mem_dual (pair u)).1 hu⟩
  have rational (i : ι) : ∃ q : ℚ, ⟪y, φ (Pi.single i 1)⟫_ℝ = q := by
    obtain ⟨d, hd, hm⟩ := exists_nsmul_mem (M.mem_span (Pi.single i 1))
    obtain ⟨k, hk⟩ := (Euclid.mem_dual.1 hy).2 _ ⟨_, hm, rfl⟩
    change ⟪y, φ _⟫_ℝ = _ at hk
    rw [map_natCast_smul φ _ ℝ, real_inner_smul_right] at hk
    exact ⟨k / d, by push_cast; field_simp; exact (mul_comm ..).trans hk⟩
  choose u hu using rational
  have pair_y (x) : ⟪y, φ x⟫_ℝ = (u ⬝ᵥ x : ℚ) := by
    have e (q : ℚ) (z) : φ (q • z) = (q : ℝ) • φ z := map_ratCast_smul φ ℚ ℝ q z
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp [inner_sum, dotProduct, e, real_inner_smul_right, ← hu, mul_comm, Pi.single]
  refine ⟨u, (mem_dual pair_y).2 (Euclid.mem_dual.1 hy).2, sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)⟩
  refine (Submodule.span_le.2 ?_ : linearSpan (imageZ φ M.carrierModule) ≤ LinearMap.ker (innerₗ _ (ψ u - y)))
    (sub_mem (mem_sp u) hy.1)
  rintro _ ⟨x, -, rfl⟩
  exact (inner_sub_left ..).trans (sub_eq_zero.2 ((pair u x).trans (pair_y x).symm))

namespace Euclid

variable [FiniteDimensional ℝ F] {X Y W : Submodule ℤ F}

/-- After P01 Definition 10.3: every Euclidean lattice is a lattice over `𝓞 = ℤ`. -/
theorem IsDiscreteLattice.exists_lat (h : IsDiscreteLattice X) :
    ∃ (n : ℕ) (M : HermitianLattice ℚ (Fin n)) (φ : (Fin n → ℚ) →+ F), M.Full ∧ M.metric.Realizes φ ∧
      imageZ φ M.carrierModule = X := by
  let b : Basis (Fin (latticeRank X)) ℤ X := finBasis ℤ X
  let M := HermitianLattice.free (E := ℚ)
    (.ofReal (fun _ => gram ℝ fun i => (b i : F)) fun _ => (h.isBasis b).posDef_gram)
  let φ : (Fin (latticeRank X) → ℚ) →+ F := .mk' (fun x => ∑ i, (x i : ℝ) • (b i : F)) fun x y => by
    simp [add_smul, Finset.sum_add_distrib]
  have int (z : Fin (latticeRank X) → ℤ) : φ (fun i => z i) = b.equivFun.symm z := (coe_equivFun_symm b z).symm
  have mem {x} : x ∈ M.carrierModule ↔ ∃ z : Fin (latticeRank X) → ℤ, (fun i => (z i : ℚ)) = x := by
    simp only [funext_iff, ← Classical.skolem (p := fun i (z : ℤ) => (z : ℚ) = x i), ← isIntegral_rat]
    exact HermitianLattice.mem_free
  refine ⟨_, M, φ, inferInstance, fun x => ?_, le_antisymm ?_ fun y hy => ?_⟩
  · obtain ⟨v⟩ : Nonempty (Place ℚ) := inferInstance
    rw [M.metric.norm_rat v, ← Real.sqrt_sq (norm_nonneg _)]
    refine congrArg _ ((quad_gram (fun i => (b i : F)) _).symm.trans ?_)
    rw [show atPlace v x = fun i => (x i : ℝ) from funext fun i => eq_ratCast v (x i)]
    rfl
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, rfl⟩ := mem.1 hx
    exact Set.mem_of_eq_of_mem (int z) (b.equivFun.symm z).2
  · exact ⟨_, mem.2 ⟨b.equivFun ⟨y, hy⟩, rfl⟩, (int _).trans (by simp)⟩

/-- A primitive sublattice of `φ(M)` is the image of a saturated submodule. -/
theorem _root_.QL.IsSaturated.exists_sat {M : HermitianLattice ℚ ι} (r : M.metric.Realizes φ)
    (s : IsSaturated W (imageZ φ M.carrierModule)) :
    ∃ T : M.Saturated, imageZ φ T.1 = W := by
  obtain ⟨T, -, rfl⟩ := Metric.Realizes.exists_imageZ_eq s.le
  exact ⟨⟨T, (HermitianLattice.isSat_imageZ_iff r).1 s⟩, rfl⟩

omit [FiniteDimensional ℝ F] in
/-- A linear map that takes `φ(M)` into `φ'(M')` is given by a matrix. -/
theorem _root_.QL.HermitianLattice.exists_matrix_realizing {F' κ : Type} [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] [Fintype κ] {M : HermitianLattice ℚ ι} {M' : HermitianLattice ℚ κ} {φ' : (κ → ℚ) →+ F'}
    (r' : M'.metric.Realizes φ') (f : F →ₗ[ℝ] F')
    (hm : linearImage f (imageZ φ M.carrierModule) ≤ imageZ φ' M'.carrierModule) :
    ∃ A, (∀ T ≤ M.carrierModule, imageZ φ' (imageUnder A T) = linearImage f (imageZ φ T)) ∧
      ∀ x ∈ M.carrierModule, φ' (A *ᵥ x) = f (φ x) := by
  choose g _ hg using fun x : M.carrierModule => mem_imageZ.1 (hm ⟨_, ⟨x, x.2, rfl⟩, rfl⟩)
  replace hg (x : M.carrierModule) : φ' (g x) = f (φ x) := hg x
  obtain ⟨A, hA⟩ := M.exists_matrix
    { toFun := g
      map_add' x y := r'.injective (by simp [hg])
      map_smul' a x := by
        obtain ⟨z, rfl⟩ := exists_intCast_eq a
        rw [RingHom.id_apply, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
        exact r'.injective (by rw [hg, map_zsmul, hg, Submodule.coe_smul_of_tower, map_zsmul, map_zsmul]) }
  have apply_eq (x) (hx : x ∈ M.carrierModule) : φ' (A *ᵥ x) = f (φ x) := (congrArg φ' (hA ⟨x, hx⟩)).symm.trans (hg _)
  refine ⟨A, fun T hT => le_antisymm ?_ ?_, apply_eq⟩ <;> rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exacts [⟨_, ⟨x, hx, rfl⟩, (apply_eq x (hT hx)).symm⟩, ⟨_, ⟨x, hx, rfl⟩, apply_eq x (hT hx)⟩]

end Euclid

end QL

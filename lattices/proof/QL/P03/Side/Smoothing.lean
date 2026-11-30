/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Op.Matrix
public import QLStatement.Base.Lattice.Problems
public import QLStatement.Base.Lattice.Codes
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import QL.Lattice.Smoothing.Bounds
import QL.Num.Series.Basic
import QL.Lattice.Euclid.Integer.Columns
import QL.Lattice.Euclid.Flag.DualBasis
import QL.Lattice.Filtration.NdMax
import QL.Lattice.Gauss.Mass.Quotient
import QL.Algo.Lattice.Rat.Sizes
import QL.Num.Special.Exp
import QL.Num.Logs.Basic
import QL.Lattice.Euclid.Minkowski
public import QL.Lattice.ReverseMinkowski.RS24

/-! # The determinant smoothing parameter against the smoothing parameter -/

public section

namespace QL.RS24

open Euclid Real

section
open scoped InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {Λ : Submodule ℤ F}
  {σ : ℝ}

/-- Poisson summation at the width `σ` for a lattice in any Euclidean space and centers in its span; the formula is
given once more for `c = 0`. -/
theorem gauss_poisson_width (h : IsDiscreteLattice Λ) (hσ : 0 < σ) :
    ((∀ c ∈ linearSpan Λ, (rhoCoset σ Λ c : ℂ) = (σ ^ latticeRank Λ / covolume Λ : ℝ) * ∑' w : dual Λ,
        Complex.exp (2 * π * Complex.I * (⟪(w : F), c⟫_ℝ : ℝ)) * (gaussianWeight σ⁻¹ (w : F) : ℂ)) ∧
      gaussianMass σ (Λ : Set F) = σ ^ latticeRank Λ / covolume Λ * gaussianMass σ⁻¹ (dual Λ : Set F)) ∧
    (∀ c ∈ linearSpan Λ, rhoCoset σ Λ c ≤ gaussianMass σ (Λ : Set F)) ∧ σ ^ latticeRank Λ / covolume Λ ≤
      gaussianMass σ (Λ : Set F) ∧
    ∀ σ' ≥ σ, gaussianMass σ' (Λ : Set F) / σ' ^ latticeRank Λ ≤ gaussianMass σ (Λ : Set F) / σ ^ latticeRank Λ :=
  ⟨⟨fun _ hc => by simpa only [mul_comm (Complex.exp _)] using rhoCoset_poisson h hσ hc, gaussianMass_eq_dual h hσ⟩,
    fun _ => rhoCoset_le h hσ, pow_div_covol_le_gaussianMass h hσ, fun _ => gaussianMass_div_pow_anti h hσ⟩

end

open scoped Pointwise

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {Λ W : Submodule ℤ F}

/-- The minimum in the definition of `nd_min` exists; in each rank there is a least determinant, as
determinants are norms of vectors of `∧^h Λ` (`IsDiscreteLattice.exists_least_covol`). -/
theorem isLeast_dmin (h : IsDiscreteLattice Λ) (h0 : Λ ≠ ⊥) :
    IsLeast {x | ∃ W ≤ Λ, W ≠ ⊥ ∧ x = normalizedDet W} (minNormalizedDet Λ) :=
  have ⟨W, sat, ne, attained⟩ := h.exists_nd_eq_dmin h0
  ⟨⟨W, sat.le, ne, attained.symm⟩, fun _ ⟨_, hW, ne, e⟩ => e ▸ h.minNormalizedDet_le hW ne⟩

/-! ## Bounds for `η_det` -/

omit [FiniteDimensional ℝ F] in
open scoped InnerProductSpace in
/-- The determinant of `(⟨a_i, b_k⟩)` in the coordinates of an orthonormal basis. -/
private theorem det_inner {j : ℕ} (o : OrthonormalBasis (Fin j) ℝ F) (a b : Fin j → F) :
    (Matrix.of fun i k => ⟪a i, b k⟫_ℝ).det = o.toBasis.det a * o.toBasis.det b := by
  rw [Module.Basis.det_apply, Module.Basis.det_apply, ← Matrix.det_transpose (o.toBasis.toMatrix a), ← Matrix.det_mul]
  congr with i k
  rw [Matrix.of_apply, ← o.sum_inner_mul_inner]
  simp [Matrix.mul_apply, Module.Basis.toMatrix_apply, o.repr_apply_apply, real_inner_comm]

omit [FiniteDimensional ℝ F] in
/-- Hadamard's inequality -/
private theorem abs_det_le {j : ℕ} (o : OrthonormalBasis (Fin j) ℝ F) (a : Fin j → F) :
    |o.toBasis.det a| ≤ ∏ i, ‖a i‖ := by
  have : Fact (Module.finrank ℝ F = j) := ⟨by simpa using Module.finrank_eq_card_basis o.toBasis⟩
  exact (o.toBasis.orientation.volumeForm_robust' o a).ge.trans (o.toBasis.orientation.abs_volumeForm_apply_le a)

open scoped InnerProductSpace in
/-- `1 ≤ det(W) λ_h(L)^j`, through a nonzero minor of the integral matrix `(⟨w_a, v_i⟩)`. -/
private theorem one_le_covol_mul (h : IsDiscreteLattice Λ) (hW : W ≤ dual Λ) :
    1 ≤ covolume W * successiveMinimum Λ (latticeRank Λ) ^ latticeRank W := by
  have lW := h.isLat_dual.mono hW
  obtain ⟨v, full, norm_eq⟩ := exists_isFull_lam h
  let P : F →ₗ[ℝ] linearSpan W := (linearSpan W).orthogonalProjectionOnto
  have spans : Submodule.span ℝ (Set.range (P ∘ v)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span, full.span_eq h, eq_top_iff]
    exact fun x _ => ⟨x, h.linearSpan_dual ▸ Submodule.span_mono hW x.2,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x⟩
  obtain ⟨j, e, indep, span_eq, -⟩ := exists_independent_subfamily (P ∘ v)
  obtain rfl : j = latticeRank W := by
    rw [lW.rk_eq_finrank_linearSpan, ← finrank_top, ← spans, ← span_eq, finrank_span_eq_card indep, Fintype.card_fin]
  let o := (stdOrthonormalBasis ℝ (linearSpan W)).reindex (finCongr lW.rk_eq_finrank_linearSpan.symm)
  let b : Module.Basis (Fin (latticeRank W)) ℤ W := Module.finBasis ℤ W
  let w (a : Fin (latticeRank W)) : linearSpan W := ⟨b a, Submodule.subset_span (b a).2⟩
  choose minor integral using fun a i => (mem_dual.1 (hW (b a).2)).2 _ (full.mem (e i))
  have det_eq : ((Matrix.of minor).det : ℝ) = o.toBasis.det w * o.toBasis.det ((P ∘ v) ∘ e) := by
    rw [← det_inner, Int.cast_det]
    congr with a i
    exact (integral a i).symm.trans ((linearSpan W).inner_orthogonalProjectionOnto_eq_of_mem_left (w a) _).symm
  have volume : |o.toBasis.det w| = covolume W := by
    rw [← sq_eq_sq₀ (abs_nonneg _) lW.covol_pos.le, sq_abs, sq, ← det_inner, (lW.isBasis b).covol_sq]
    rfl
  have nonzero : (Matrix.of minor).det ≠ 0 := by
    rw [← Int.cast_ne_zero (α := ℝ), det_eq]
    exact mul_ne_zero (abs_pos.1 (volume ▸ lW.covol_pos))
      (o.toBasis.is_basis_iff_det.1 ⟨indep, span_eq.trans spans⟩).ne_zero
  have short (i) : ‖P (v (e i))‖ ≤ successiveMinimum Λ (latticeRank Λ) :=
    ((linearSpan W).norm_orthogonalProjectionOnto_apply_le _).trans ((norm_eq _).trans_le (lam_mono h (e i).2 le_rfl))
  calc (1 : ℝ) ≤ |((Matrix.of minor).det : ℝ)| := mod_cast Int.one_le_abs nonzero
    _ = covolume W * |o.toBasis.det ((P ∘ v) ∘ e)| := by rw [det_eq, abs_mul, volume]
    _ ≤ covolume W * ∏ _ : Fin (latticeRank W), successiveMinimum Λ (latticeRank Λ) := mul_le_mul_of_nonneg_left
        ((abs_det_le ..).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => short i)) lW.covol_pos.le
    _ = _ := by simp

/-- `η_det(Λ) ≤ (1 + ε) η_ε(Λ)` for `0 < ε ≤ 1`, and `η_det(Λ) ≤ λ_r(Λ)` for the rank `r`. -/
theorem etaDet_easy (h : IsDiscreteLattice Λ) (h1 : 1 ≤ latticeRank Λ) :
    (∀ ε, 0 < ε → ε ≤ 1 → determinantSmoothing Λ ≤ (1 + ε) * smoothingParameter ε Λ) ∧
      determinantSmoothing Λ ≤ successiveMinimum Λ (latticeRank Λ) := by
  have ne_bot : Λ ≠ ⊥ := h.rk_eq_zero_iff.not.1 (by omega)
  obtain ⟨W, hW, hW0, e⟩ := (isLeast_dmin h.isLat_dual (h.dual_ne_bot ne_bot)).1
  have lW := h.isLat_dual.mono hW
  have hj : latticeRank W ≠ 0 := lW.rk_eq_zero_iff.not.2 hW0
  have hd := lW.nd_pos
  rw [h.etaDet_eq_inv, e]
  refine ⟨fun ε hε _ => ?_, ?_⟩
  · obtain ⟨hs, flat_le⟩ := (isLeast_smoothing h ne_bot hε).1
    set s := smoothingParameter ε Λ
    have hs' := one_div_pos.2 hs
    rw [gaussianMass_diff_zero h.isLat_dual hs', sub_le_iff_le_add'] at flat_le
    have volume : (1 / s / normalizedDet W) ^ latticeRank W ≤ (1 + ε) ^ latticeRank W :=
      calc (1 / s / normalizedDet W) ^ latticeRank W = (1 / s) ^ latticeRank W / covolume W := by
            rw [div_pow, lW.nd_pow]
        _ ≤ gaussianMass (1 / s) (W : Set F) := (gauss_poisson_width lW hs').2.2.1
        _ ≤ 1 + ε := (gaussianMass_mono h.isLat_dual hs' hW subset_rfl).trans flat_le
        _ ≤ (1 + ε) ^ latticeRank W := le_self_pow₀ (by linarith) hj
    rwa [pow_le_pow_iff_left₀ (by positivity) (by positivity) hj, div_right_comm, div_le_iff₀ hs] at volume
  · have lam_nonneg : 0 ≤ successiveMinimum Λ (latticeRank Λ) := (lam_one_pos h ne_bot).le.trans (lam_mono h h1 le_rfl)
    have minor := one_le_covol_mul h hW
    rw [← lW.nd_pow, ← mul_pow, one_le_pow_iff_of_nonneg (mul_nonneg hd.le lam_nonneg) hj] at minor
    exact (div_le_iff₀' hd).2 minor

/-- PAPER. P03, after Theorem 5.1: `η_det(L)` equals `η_{1/2}(L)` up to a factor `O(1 + log n)`, by the reverse
Minkowski theorem for `L*`. -/
theorem etaDet_smoothing : ∃ C : ℝ, ∀ {N : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin N))}, IsDiscreteLattice L → 1 ≤ latticeRank L →
    determinantSmoothing L ≤ C * (1 + log (latticeRank L)) * smoothingParameter (1 / 2) L ∧
      smoothingParameter (1 / 2) L ≤ C * (1 + log (latticeRank L)) * determinantSmoothing L := by
  refine ⟨30, fun {N L} h h1 => ?_⟩
  have ne_bot := h.rk_eq_zero_iff.not.1 (by omega)
  have hl := log_natCast_nonneg (latticeRank L)
  have hη := IsDiscreteLattice.etaDet_pos (h := h) ne_bot
  exact ⟨((etaDet_easy h h1).1 _ one_half_pos (by norm_num)).trans (by gcongr; linarith),
    (RS24.eta_le_mul_etaDet h ne_bot).trans (mul_le_mul_of_nonneg_right (by linarith) hη.le)⟩

end QL.RS24

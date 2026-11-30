/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Haar.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import QL.P02.Background.Basic
import QL.Num.Logs.Basic
import QL.Lattice.Gauss.Tail.Subgauss
import QL.Lattice.Euclid.Sub.Primitive
import QL.Analysis.Metric.Net
public import QL.Num.Rat.Denominator

/-! # Paper 2, Section 13.1: lattices of homomorphisms, Gaussians on matrices -/

public section

namespace QL.P02.Rand

open Euclid Module InnerProductSpace Real Submodule MeasureTheory Matrix End
open scoped Matrix.Norms.L2Operator

attribute [sign] ProbeInput

variable {n : ℕ} {Y Γ Γ' : Submodule ℤ (Vec (Fin n))} {A B : RMat n} {s t : ℝ}

/-! ## Probabilities and masses from bounds for the mass of a set -/

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Λ : Submodule ℤ F} {e θ : ℝ}
  [FiniteDimensional ℝ F] (h : IsDiscreteLattice Λ) (hs : 0 < s) {a : F} (ha : a ∈ linearSpan Λ) {A : Set F}
  (far : ∑' y : Λ, A.indicator (gaussianWeight s) (y + a) ≤ θ * gaussianMass s (Λ : Set F))
include h hs ha far

/-- A set whose points in `Λ + a` have mass at most `θ ρ_s(Λ)` has probability at most `2 θ`, if the nonzero points of
the dual lattice have mass at most `1/3` under `ρ_(1/s)`, by Fact 2.3 (a). -/
theorem pr_cosetLaw_le_two_mul (hθ : 0 ≤ θ) (flat : gaussianMass s⁻¹ ((dual Λ : Set F) \ {0}) ≤ 1 / 3) :
    (cosetLaw Λ s a).prob A ≤ 2 * θ := by
  have ratio : gaussianMass s (Λ : Set F) / rhoCoset s Λ a ≤ (1 + 1 / 3) / (1 - 1 / 3) :=
    gaussianMass_div_rhoCoset_le h hs (flatness_eq Λ s ▸ flat) (by norm_num) ha
  grw [pr_cosetLaw h hs, far, mul_div_assoc, ratio]
  exact le_of_eq (by ring)

/-- The mass outside such a set. -/
theorem le_mass_compl (hθ : 0 ≤ θ) (flat : gaussianMass s⁻¹ ((dual Λ : Set F) \ {0}) ≤ e) :
    s ^ latticeRank Λ / covolume Λ * (1 - e - θ * (1 + e)) ≤ ∑' y : Λ, Aᶜ.indicator (gaussianWeight s) (y + a) := by
  have low : s ^ latticeRank Λ / covolume Λ * (1 - e) ≤ rhoCoset s Λ a := (rhoCoset_mem h hs ha flat).1
  have up : gaussianMass s (Λ : Set F) ≤ s ^ latticeRank Λ / covolume Λ * (1 + e) :=
    rhoCoset_zero s Λ ▸ (rhoCoset_mem h hs (zero_mem _) flat).2
  have sum := summable_indicator_gaussianWeight h hs a
  have split : rhoCoset s Λ a = ∑' y : Λ, A.indicator (gaussianWeight s) (y + a) + ∑' y : Λ,
      Aᶜ.indicator (gaussianWeight s) (y + a) := by
    rw [← (sum _).tsum_add (sum _)]
    exact tsum_congr fun y => (Set.indicator_self_add_compl_apply ..).symm
  linarith [mul_le_mul_of_nonneg_left up hθ]

end

/-! ## Homomorphisms -/

theorem finrank_MS : finrank ℝ (MS n) = n ^ 2 := finrank_tens.trans (sq n).symm

theorem rk_le_sq {Λ : Submodule ℤ (MS n)} (h : IsDiscreteLattice Λ) : latticeRank Λ ≤ n ^ 2 :=
  (rk_tens_le h).trans_eq (sq n).symm

/-- PAPER. P02, sentence after (13.1): `Hom(Y, Γ)` contains `Γ' ⊗ Y^*` for a sublattice `Γ'` of any rank. -/
theorem latTensor_le_homLat (le : Γ' ≤ Γ) : latTensor Γ' (dual Y) ≤ homLat Y Γ := by
  refine span_le.2 ?_
  rintro _ ⟨v, hv, x, hx, rfl⟩ y hy
  obtain ⟨z, hz⟩ := (mem_dual.1 hx).2 y hy
  change evalAt (tmul v x) y ∈ Γ
  rw [evalAt_tmul, hz, Int.cast_smul_eq_zsmul]
  exact Γ.smul_mem z (le hv)

theorem ofMat_mem_homLat {U : RMat n} : ofMat U ∈ homLat Y Γ ↔ linearImage (lin U) Y ≤ Γ := by
  refine .trans ?_ map_le_iff_le_comap.symm
  exact forall₂_congr fun y _ => iff_of_eq (congrArg (· ∈ Γ) (evalAt_ofMat U y))

/-- PAPER. P02, before (13.1): `Hom(Y, Γ) = B ℤ^(n × n) A⁻¹` for bases `B` of `Γ` and `A` of `Y`. -/
theorem mem_homLat (hA : A.det ≠ 0) {U : RMat n} :
    ofMat U ∈ homLat (latM A) (latM B) ↔ ∃ N : IMat n, U = B * realM N * A⁻¹ := by
  rw [ofMat_mem_homLat, ← latM_mul, latM_le_iff]
  refine exists_congr fun N => ⟨fun e => ?_, fun e => ?_⟩
  · rw [← e, mul_nonsing_inv_cancel_right _ _ hA.isUnit]
  · rw [e, nonsing_inv_mul_cancel_right _ _ hA.isUnit]

/-- PAPER. P02, before (13.1): the rows of `A⁻¹` form the dual basis of the basis `A`. -/
theorem dual_basis_inv (hA : A.det ≠ 0) : dual (latM A) = latM A⁻¹ᵀ ∧
    ∀ i j, ⟪(WithLp.toLp 2 (A⁻¹.row i) : Vec (Fin n)), WithLp.toLp 2 (A.col j)⟫_ℝ = if i = j then 1 else 0 := by
  refine ⟨dual_latM hA, fun i j => ?_⟩
  rw [← Matrix.one_apply, ← nonsing_inv_mul A hA.isUnit]
  simp [PiLp.inner_apply, Matrix.mul_apply, mul_comm]

/-- `C A⁻¹` is the sum of the products of the columns of `C` with the vectors of the dual basis of `A`. -/
private theorem mul_inv_mem_latTensor (hA : A.det ≠ 0) {C : RMat n} (image : latM C ≤ Γ) :
    ofMat (C * A⁻¹) ∈ latTensor Γ (dual (latM A)) := by
  rw [← transpose_transpose A⁻¹, show ofMat (C * (A⁻¹ᵀ)ᵀ) = _ from ofMat_mul_transpose (ofMat C) (ofMat A⁻¹ᵀ),
    (dual_basis_inv hA).1]
  exact sum_mem fun j _ => subset_span ⟨_, image (col_mem_latM _ j), _, col_mem_latM _ j, rfl⟩

/-- PAPER. P02, sentence after (13.1): `Γ ⊗ Y^*` consists of the maps that carry `Y` into `Γ`, for `Γ` of any rank. -/
theorem homLat_eq_latTensor (hY : IsFullRankLattice Y) (Γ : Submodule ℤ (Vec (Fin n))) :
    homLat Y Γ = latTensor Γ (dual Y) := by
  refine le_antisymm (fun (U : MS n) hU => ?_) (latTensor_le_homLat le_rfl)
  obtain ⟨A, hA, rfl⟩ := hY.exists_latM
  have image : latM (U.mat * A) ≤ Γ := latM_mul U.mat A ▸ ofMat_mem_homLat.1 hU
  simpa only [mul_nonsing_inv_cancel_right _ _ hA.isUnit, ofMat_mat] using mul_inv_mem_latTensor hA image

theorem latTensor_full (hY : IsFullRankLattice Y) (hΓ : IsFullRankLattice Γ) :
    IsDiscreteLattice (latTensor Γ Y) ∧ latticeRank (latTensor Γ Y) = n ^ 2 ∧
    linearSpan (latTensor Γ Y) = ⊤ ∧ covolume (latTensor Γ Y) = (covolume Γ * covolume Y) ^ n := by
  obtain ⟨lattice, rank, span⟩ := isLat_latTensor hΓ.isLattice hY.isLattice
  refine ⟨lattice, by rw [rank, hΓ.rk_eq_fin, hY.rk_eq_fin, sq], ?_, ?_⟩
  · rw [span hY.top, hΓ.top]
    exact eq_top_iff.2 fun _ _ _ _ => trivial
  · refine (isTensor_tmul.covol_tensorBy hΓ.isLattice hY.isLattice).trans ?_
    rw [hΓ.rk_eq_fin, hY.rk_eq_fin, mul_pow]

/-- PAPER. P02 (13.1). -/
theorem homLat_eq (hY : IsFullRankLattice Y) (hΓ : IsFullRankLattice Γ) :
    homLat Y Γ = latTensor Γ (dual Y) ∧ IsDiscreteLattice (homLat Y Γ) ∧
    latticeRank (homLat Y Γ) = n ^ 2 ∧ linearSpan (homLat Y Γ) = ⊤ ∧
      covolume (homLat Y Γ) = (covolume Γ / covolume Y) ^ n := by
  rw [homLat_eq_latTensor hY, div_eq_mul_inv, ← eq_inv_of_mul_eq_one_left hY.isLattice.covol_dual]
  exact ⟨rfl, latTensor_full hY.dual hΓ⟩

theorem dual_latTensor (hY : IsFullRankLattice Y) (hΓ : IsFullRankLattice Γ) :
    dual (latTensor Γ Y) = latTensor (dual Γ) (dual Y) :=
  isTensor_tmul.dual_tensorBy hΓ.isLattice hY.isLattice

/-- Transposition is an isometry from `Γ ⊗ Y` onto `Y ⊗ Γ`. -/
theorem exists_transpose : ∃ e : MS n ≃ₗᵢ[ℝ] MS n, (∀ A, e (ofMat A) = ofMat Aᵀ) ∧
    ∀ Γ Y : Submodule ℤ (Vec (Fin n)), linearImage (e.toLinearEquiv : MS n →ₗ[ℝ] MS n) (latTensor Γ Y) =
      latTensor Y Γ := by
  let e : MS n ≃ₗᵢ[ℝ] MS n :=
    { toFun U := ofMat U.matᵀ
      invFun U := ofMat U.matᵀ
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl
      norm_map' U := (norm_ofMat _).trans ((frob_transpose _).trans (norm_ofMat U.mat).symm) }
  have swap (v x : Vec (Fin n)) : e (tmul v x) = tmul x v := by
    ext j i
    exact mul_comm (x i) (v j)
  refine ⟨e, fun _ => rfl, fun Γ Y => ?_⟩
  rw [linearImage, latTensor, tensorBy, Submodule.map_span, latTensor, tensorBy]
  congr 1
  ext Z
  constructor
  · rintro ⟨_, ⟨v, hv, x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, v, hv, swap v x⟩
  · rintro ⟨x, hx, v, hv, rfl⟩
    exact ⟨_, ⟨v, hv, x, hx, rfl⟩, swap v x⟩

/-! ## Lemma 13.1: norms of Gaussian matrices -/

/-- A bound for `xᵀ Z y` on a `1/8`-net of the unit sphere bounds `3/4 ‖Z‖`. -/
private theorem opNorm_le_of_net {E : Finset (Vec (Fin n))} (unit : ∀ x ∈ E, ‖x‖ = 1)
    (net : ∀ x₀ : Vec (Fin n), ‖x₀‖ = 1 → ∃ x ∈ E, ‖x₀ - x‖ ≤ 1 / 8) {c : ℝ} (hc : 0 ≤ c)
    (le : ∀ x ∈ E, ∀ y ∈ E, ⟪lin A y, x⟫_ℝ ≤ c) : 3 / 4 * ‖A‖ ≤ c := by
  have form (x₀ y₀ : Vec (Fin n)) (hx₀ : ‖x₀‖ = 1) (hy₀ : ‖y₀‖ = 1) : ⟪lin A y₀, x₀⟫_ℝ ≤ c + ‖A‖ / 4 := by
    obtain ⟨x, hx, near_x⟩ := net x₀ hx₀
    obtain ⟨y, hy, near_y⟩ := net y₀ hy₀
    calc ⟪lin A y₀, x₀⟫_ℝ = ⟪lin A y, x⟫_ℝ + ⟪lin A y₀, x₀ - x⟫_ℝ + ⟪lin A (y₀ - y), x⟫_ℝ := by
          rw [map_sub, inner_sub_left, inner_sub_right]
          ring
      _ ≤ c + ‖A‖ * ‖y₀‖ * ‖x₀ - x‖ + ‖A‖ * ‖y₀ - y‖ * ‖x‖ := by
          grw [le x hx y hy, real_inner_le_norm, real_inner_le_norm, norm_lin_le, norm_lin_le]
      _ ≤ c + ‖A‖ / 4 := by
          grw [hy₀, unit x hx, near_x, near_y]
          exact le_of_eq (by ring)
  suffices ‖A‖ ≤ c + ‖A‖ / 4 by linarith
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun y₀ hy₀ => ?_
  change ‖lin A y₀‖ ≤ _
  rcases eq_or_ne (lin A y₀) 0 with zero | ne
  · rw [zero, norm_zero]
    positivity
  · simpa [real_inner_smul_right, sq, ne] using form (‖lin A y₀‖⁻¹ • lin A y₀) y₀ (norm_smul_inv_norm ne) hy₀

/-- `‖Z‖ ≥ t` implies `⟨x yᵀ, Z⟩ ≥ 3t/4` for one of at most `289^n` pairs `(x, y)`. -/
private theorem exists_pairs (n : ℕ) : ∃ E : Finset (Vec (Fin n) × Vec (Fin n)), (E.card : ℝ) ≤ 289 ^ n ∧
    (∀ p ∈ E, ‖tmul p.1 p.2‖ = 1) ∧ ∀ t > 0, ∀ Z : MS n, t ≤ ‖Z.mat‖ → ∃ p ∈ E, 3 / 4 * t ≤ ⟪Z, tmul p.1 p.2⟫_ℝ := by
  obtain ⟨E, card, unit, net⟩ := exists_sphere_net (F := Vec (Fin n)) (δ := 1 / 8) (by norm_num)
  rw [finrank_euclideanSpace_fin, show (1 + 2 / (1 / 8) : ℝ) = 17 by norm_num] at card
  refine ⟨E ×ˢ E, ?_, fun p hp => ?_, fun t ht Z hZ => by_contra fun none => ?_⟩
  · rw [Finset.card_product, Nat.cast_mul, show (289 : ℝ) = 17 * 17 by norm_num, mul_pow]
    gcongr
  · rw [norm_tmul, unit _ (Finset.mem_product.1 hp).1, unit _ (Finset.mem_product.1 hp).2, one_mul]
  simp only [not_exists, not_and, not_le] at none
  set c := (E ×ˢ E).fold max 0 fun p => ⟪Z, tmul p.1 p.2⟫_ℝ
  have small : c < 3 / 4 * t := (Finset.fold_max_lt _).2 ⟨by positivity, none⟩
  have large : 3 / 4 * ‖Z.mat‖ ≤ c := by
    refine opNorm_le_of_net unit net ((Finset.le_fold_max _).2 (.inl le_rfl)) fun x hx y hy => ?_
    refine (Finset.le_fold_max _).2 (.inr ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, ?_⟩)
    rw [inner_tmul_right, evalAt_eq_lin]
  linarith

/-- Completing the square: `ρ_s(Z) e^(2π c ⟨E, Z⟩ / s) = e^(π c²) ρ_s(Z - c s E)` for `‖E‖_F = 1`. -/
private theorem gaussianWeight_mul_exp_unit (hs : 0 < s) {E : MS n} (unit : ‖E‖ = 1) (c : ℝ) (Z : MS n) :
    gaussianWeight s Z * exp (2 * π * c * ⟪Z, E⟫_ℝ / s) = exp (π * c ^ 2) * gaussianWeight s (Z - (c * s) • E) := by
  have square := gaussianWeight_mul_exp_inner hs Z (c • E)
  rwa [real_inner_smul_right, ← mul_assoc, norm_smul, unit, mul_one, Real.norm_eq_abs, sq_abs, ← sub_eq_add_neg,
    smul_smul, mul_comm s] at square

/-- Where `⟨E, Z⟩ ≥ 3t/4 = c s`, the left side is at least `ρ_s(Z) e^(2π c²)`; so
`ρ_s(Z) ≤ e^(-π c²) ρ_s(Z - c s E)`. -/
private theorem gaussianWeight_le_of_inner (hs : 0 < s) {E Z : MS n} (unit : ‖E‖ = 1) {c : ℝ} (hc : 0 ≤ c)
    (le : c * s ≤ ⟪Z, E⟫_ℝ) : gaussianWeight s Z ≤ exp (-π * c ^ 2) * gaussianWeight s (Z - (c * s) • E) := by
  have left : gaussianWeight s Z * exp (2 * π * c ^ 2) ≤ gaussianWeight s Z * exp (2 * π * c * ⟪Z, E⟫_ℝ / s) := by
    grw [← le]
    exact le_of_eq (by field_simp)
  rw [gaussianWeight_mul_exp_unit hs unit, ← le_div_iff₀ (exp_pos _), mul_div_right_comm, ← exp_sub] at left
  exact left.trans_eq (by ring_nf)

/-- The set where `⟨E, Z⟩ ≥ x`. -/
private abbrev beyond (E : MS n) (x : ℝ) : Set (MS n) := {Z | x ≤ ⟪Z, E⟫_ℝ}

private theorem measurableSet_beyond (E : MS n) (x : ℝ) : MeasurableSet (beyond E x) :=
  (isClosed_le continuous_const (by fun_prop)).measurableSet

section
variable (hs : 0 < s) {E : MS n} (unit : ‖E‖ = 1) {c : ℝ} (hc : 0 ≤ c)
include hs unit hc

private theorem indicator_beyond_le (Z : MS n) :
    (beyond E (c * s)).indicator (gaussianWeight s) Z ≤ exp (-π * c ^ 2) * gaussianWeight s (Z - (c * s) • E) :=
  Set.indicator_apply_le' (gaussianWeight_le_of_inner hs unit hc) fun _ => by positivity

/-- The integral of `ρ_s` over this set is at most `e^(-π c²) s^(n²)`. -/
private theorem integral_beyond_le :
    ∫ Z, (beyond E (c * s)).indicator (gaussianWeight s) Z ≤ exp (-π * c ^ 2) * s ^ (n ^ 2) := by
  have shifted : ∫ Z : MS n, gaussianWeight s (Z - (c * s) • E) = s ^ (n ^ 2) := by
    rw [integral_sub_right_eq_self (gaussianWeight s), integral_gaussianWeight hs, finrank_MS]
  rw [← shifted, ← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall (Set.indicator_nonneg fun _ _ => by positivity))
    (((integrable_gaussianWeight hs).comp_sub_right _).const_mul _) (.of_forall (indicator_beyond_le hs unit hc))

/-- The points of `Λ + A` in this set have mass at most `e^(-π c²) ρ_s(Λ)`, by Fact 2.3 (a). -/
private theorem mass_beyond_le {Λ : Submodule ℤ (MS n)} (h : IsDiscreteLattice Λ) (A : MS n) :
    ∑' Z : Λ, (beyond E (c * s)).indicator (gaussianWeight s) (Z + A) ≤
      exp (-π * c ^ 2) * gaussianMass s (Λ : Set (MS n)) := by
  have shifted : ∑' Z : Λ, gaussianWeight s (Z + (A - (c * s) • E)) ≤ gaussianMass s (Λ : Set (MS n)) :=
    rhoCoset_le_rhoSet h hs _
  grw [← shifted, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun Z => add_sub_assoc (Z : MS n) A _ ▸ indicator_beyond_le hs unit hc _)
    (summable_indicator_gaussianWeight h hs A _) ((summable_rho h hs _).mul_left _)

end

/-- The union bound over the pairs `(x, y)`, with `E = x yᵀ` and `c = 3t/(4s)`. -/
private theorem exists_indicator_le (n : ℕ) (hs : 0 < s) (ht : 0 < t) : ∃ E : Finset (Vec (Fin n) × Vec (Fin n)),
    (E.card : ℝ) ≤ 289 ^ n ∧ (∀ p ∈ E, ‖tmul p.1 p.2‖ = 1) ∧
      ∀ Z : MS n, {Z : MS n | t ≤ ‖Z.mat‖}.indicator (gaussianWeight s) Z ≤
        ∑ p ∈ E, (beyond (tmul p.1 p.2) (3 * t / (4 * s) * s)).indicator (gaussianWeight s) Z := by
  obtain ⟨E, card, unit, cover⟩ := exists_pairs n
  have shift : 3 * t / (4 * s) * s = 3 / 4 * t := by field
  refine ⟨E, card, unit, fun Z => ?_⟩
  rw [shift]
  have nonneg (p : Vec (Fin n) × Vec (Fin n)) (_ : p ∈ E) :
      0 ≤ (beyond (tmul p.1 p.2) (3 / 4 * t)).indicator (gaussianWeight s) Z :=
    Set.indicator_nonneg (fun _ _ => by positivity) _
  refine Set.indicator_apply_le' (fun hZ => ?_) fun _ => Finset.sum_nonneg nonneg
  obtain ⟨p, hp, le⟩ := cover t ht Z hZ
  exact (Set.indicator_of_mem (s := beyond _ _) le _).ge.trans (Finset.single_le_sum nonneg hp)

private theorem opTail_eq : opTail n s t = 289 ^ n * exp (-π * (3 * t / (4 * s)) ^ 2) := by
  rw [opTail]
  ring_nf

theorem measurableSet_opNorm (t : ℝ) : MeasurableSet {Z : MS n | t ≤ ‖Z.mat‖} := by
  have entry (i j : Fin n) : Continuous fun Z : MS n => Z j i := by fun_prop
  exact (isClosed_le continuous_const (continuous_norm.comp (continuous_matrix entry))).measurableSet

/-- PAPER. P02 Lemma 13.1 (a). -/
theorem integral_opNorm_le (hs : 0 < s) (ht : 0 < t) :
    ∫ Z in {Z : MS n | t ≤ ‖Z.mat‖}, gaussianWeight s Z ≤ opTail n s t * s ^ (n ^ 2) := by
  obtain ⟨E, card, unit, cover⟩ := exists_indicator_le n hs ht
  rw [opTail_eq]
  set c := 3 * t / (4 * s)
  have integrable (p : Vec (Fin n) × Vec (Fin n)) (_ : p ∈ E) :
      Integrable ((beyond (tmul p.1 p.2) (c * s)).indicator (gaussianWeight s)) :=
    (integrable_gaussianWeight hs).indicator (measurableSet_beyond ..)
  calc _ = ∫ Z, {Z : MS n | t ≤ ‖Z.mat‖}.indicator (gaussianWeight s) Z :=
    (integral_indicator (measurableSet_opNorm t)).symm
    _ ≤ ∫ Z, ∑ p ∈ E, (beyond (tmul p.1 p.2) (c * s)).indicator (gaussianWeight s) Z := integral_mono_of_nonneg
        (.of_forall (Set.indicator_nonneg fun _ _ => by positivity)) (integrable_finsetSum E integrable)
          (.of_forall cover)
    _ ≤ ∑ _p ∈ E, exp (-π * c ^ 2) * s ^ (n ^ 2) := by
        rw [integral_finsetSum E integrable]
        exact Finset.sum_le_sum fun p hp => integral_beyond_le hs (unit p hp) (by positivity)
    _ ≤ _ := by grw [Finset.sum_const, nsmul_eq_mul, card, mul_assoc]

/-- PAPER. P02 Lemma 13.1 (b). -/
theorem mass_opNorm_le (hs : 0 < s) (ht : 0 < t) {Λ : Submodule ℤ (MS n)} (h : IsDiscreteLattice Λ) (A : MS n) :
    ∑' Z : Λ, {Z : MS n | t ≤ ‖Z.mat‖}.indicator (gaussianWeight s) (Z + A) ≤
      opTail n s t * gaussianMass s (Λ : Set (MS n)) := by
  obtain ⟨E, card, unit, cover⟩ := exists_indicator_le n hs ht
  rw [opTail_eq]
  set c := 3 * t / (4 * s)
  have summable (p : Vec (Fin n) × Vec (Fin n)) (_ : p ∈ E) :
      Summable fun Z : Λ => (beyond (tmul p.1 p.2) (c * s)).indicator (gaussianWeight s) (Z + A) :=
    summable_indicator_gaussianWeight h hs A _
  calc _ ≤ ∑' Z : Λ, ∑ p ∈ E, (beyond (tmul p.1 p.2) (c * s)).indicator (gaussianWeight s) (Z + A) :=
        Summable.tsum_le_tsum (fun Z => cover _) (summable_indicator_gaussianWeight h hs A _) (summable_sum summable)
    _ ≤ ∑ _p ∈ E, exp (-π * c ^ 2) * gaussianMass s (Λ : Set (MS n)) := by
        rw [Summable.tsum_finsetSum summable]
        exact Finset.sum_le_sum fun p hp => mass_beyond_le hs (unit p hp) (by positivity) h A
    _ ≤ _ := by grw [Finset.sum_const, nsmul_eq_mul, card, mul_assoc]

/-- `ln²` is concave on `[e, ∞)`. -/
private theorem concaveOn_log_sq : ConcaveOn ℝ (Set.Ici (exp 1)) fun x => log x ^ 2 := by
  have slope {x : ℝ} (hx : x ∈ Set.Ici (exp 1)) : HasDerivAt (fun x => log x ^ 2) (2 * (log x / x)) x := by
    convert (hasDerivAt_log ((exp_pos 1).trans_le hx).ne').pow 2 using 1
    ring
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici _) (fun x hx => (slope hx).continuousAt.continuousWithinAt)
    (fun x hx => (slope (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx y hy le => ?_
  rw [(slope (interior_subset hx)).deriv, (slope (interior_subset hy)).deriv]
  exact mul_le_mul_of_nonneg_left (log_div_self_antitoneOn (interior_subset hx) (interior_subset hy) le) zero_le_two

/-- `E e^(π ‖Z‖²/2) = ρ_√2(Λ + A) / ρ(Λ + A) ≤ 2^(n²/2) ρ(Λ) / ρ(Λ + A) ≤ 1.03 · 2^(n²/2)`, by Fact 2.3 (a). -/
private theorem ex_exp_le {Λ : Submodule ℤ (MS n)} (h : IsDiscreteLattice Λ) {A : MS n}
    (le : gaussianMass 1 ((dual Λ : Set (MS n)) \ {0}) ≤ 0.01) (hA : A ∈ linearSpan Λ) :
    (cosetLaw Λ 1 A).expectation (fun Z => exp (π * ‖Z‖ ^ 2 / (2 * 1 ^ 2))) ≤ 1.03 * √2 ^ n ^ 2 := by
  have root : (1 : ℝ) ≤ √2 := one_le_sqrt.2 one_le_two
  have ratio : gaussianMass 1 (Λ : Set (MS n)) / rhoCoset 1 Λ A ≤ (1 + 0.01) / (1 - 0.01) :=
    gaussianMass_div_rhoCoset_le h one_pos (by rwa [flatness_eq, inv_one]) (by norm_num) hA
  calc _ = rhoCoset (√2 * 1) Λ A / rhoCoset 1 Λ A := by simp only [ex_cosetLaw h one_pos,
      gaussianWeight_mul_exp one_pos, rhoCoset]
    _ ≤ √2 ^ latticeRank Λ * (gaussianMass 1 (Λ : Set (MS n)) / rhoCoset 1 Λ A) := by
        grw [rhoCoset_le_rhoSet h (by positivity), (rhoSet_mul_le h one_pos root).2, mul_div_assoc]
    _ ≤ √2 ^ n ^ 2 * 1.03 := by
        gcongr
        exacts [rk_le_sq h, ratio.trans (by norm_num)]
    _ = _ := mul_comm ..

/-- PAPER. P02 Lemma 13.1 (c). -/
theorem ex_norm_four_le (hn : 1 ≤ n) {Λ : Submodule ℤ (MS n)} (h : IsDiscreteLattice Λ)
    (le : gaussianMass 1 ((dual Λ : Set (MS n)) \ {0}) ≤ 0.01) {A : MS n} (hA : A ∈ linearSpan Λ) :
    (Summable fun Z => (cosetLaw Λ 1 A).real Z * ‖Z‖ ^ 4) ∧ (cosetLaw Λ 1 A).expectation (fun Z => ‖Z‖ ^ 4) ≤
      cMom * n ^ 4 := by
  have summable {f : MS n → ℝ} (hf : Mild f) : (cosetLaw Λ 1 A).HasEx f := hf.summable_cosetLaw h one_pos A
  refine ⟨summable (by fun_prop), ?_⟩
  let f (Z : MS n) : ℝ := exp 1 * exp (π * ‖Z‖ ^ 2 / (2 * 1 ^ 2))
  have log_f (Z) : log (f Z) = 1 + π / 2 * ‖Z‖ ^ 2 := by
    simp only [f, ← exp_add, log_exp]
    ring
  have range (Z) : exp 1 ≤ f Z := le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))
  have hasEx : (cosetLaw Λ 1 A).HasEx f := .bdd_mul (.const _) (cosetLaw_ex_exp_norm_sq h one_pos A).1
  have hasEx_log : (cosetLaw Λ 1 A).HasEx fun Z => log (f Z) ^ 2 := by
    simp only [log_f]
    exact summable (by fun_prop)
  have cont : ContinuousOn (fun x => log x ^ 2) (Set.Ici (exp 1)) :=
    (continuousOn_log.mono fun x hx => ((exp_pos 1).trans_le hx).ne').pow 2
  have mean : exp 1 ≤ (cosetLaw Λ 1 A).expectation f := PMF.le_ex (fun Z _ => range Z) hasEx
  have log_mean : log ((cosetLaw Λ 1 A).expectation f) ≤ 1.38 * n ^ 2 := by
    have bound : (cosetLaw Λ 1 A).expectation f ≤ exp 1 * (1.03 * √2 ^ n ^ 2) := by
      grw [PMF.ex_const_mul, ex_exp_le h le hA]
    logs
  have jensen : ((cosetLaw Λ 1 A).expectation fun Z => log (f Z) ^ 2) ≤ log ((cosetLaw Λ 1 A).expectation f) ^ 2 :=
    PMF.ex_le_of_concaveOn concaveOn_log_sq cont isClosed_Ici (fun Z _ => range Z) hasEx hasEx_log
  calc _ ≤ (cosetLaw Λ 1 A).expectation fun Z => 4 / π ^ 2 * log (f Z) ^ 2 := by
        refine PMF.ex_le_ex (fun Z _ => ?_) (summable (by fun_prop)) (.bdd_mul (.const _) hasEx_log)
        grw [log_f, ← le_add_of_nonneg_left zero_le_one]
        exact le_of_eq (by field_simp; norm_num)
    _ ≤ 4 / π ^ 2 * log ((cosetLaw Λ 1 A).expectation f) ^ 2 := by grw [PMF.ex_const_mul, jensen]
    _ ≤ 4 / π ^ 2 * (1.38 * n ^ 2) ^ 2 := by
        gcongr
        exact log_nonneg ((one_le_exp zero_le_one).trans mean)
    _ ≤ _ := by logs [cMom]

/-- A bound `ϑ ≤ e^(-x)` for the number `ϑ` of Lemma 13.1. -/
theorem opTail_le_exp {x : ℝ} (h : x + 6 * n ≤ 9 * π * t ^ 2 / (16 * s ^ 2)) : opTail n s t ≤ exp (-x) := by
  logs [opTail]

/-- A lattice of matrices whose nonzero points are long has small mass there, by Fact 2.3 (b). -/
theorem gaussianMass_le_of_long (hn : 1 ≤ n) {Λ : Submodule ℤ (MS n)} (h : IsDiscreteLattice Λ) (hs : 0 < s)
    (ht : 2 ^ n ≤ t)
    (long : ∀ Z ∈ Λ, Z ≠ 0 → t * n * s ≤ ‖Z‖) : gaussianMass s ((Λ : Set (MS n)) \ {0}) ≤ exp (-4 ^ n) := by
  have two : 2 ≤ t := (le_self_pow₀ one_le_two (by omega)).trans ht
  have four : (4 : ℝ) ≤ 4 ^ n := le_self_pow₀ (by norm_num) (by omega)
  have square : 4 ^ n ≤ t ^ 2 := four_pow_eq n ▸ pow_le_pow_left₀ (by positivity) ht 2
  have tail : 2 * tailFn t ≤ exp (-4 ^ n) := by logs [tailFn_le_exp two]
  have one : exp (-4 ^ n : ℝ) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have power : tailFn t ^ n ^ 2 ≤ tailFn t := pow_le_of_le_one (by positivity) (by linarith) (by positivity)
  refine (gaussianMass_diff_le_of_le_norm h hs (Nat.one_le_pow _ _ hn) (rk_le_sq h) (t := t)
    (by linarith [inv_sqrt_two_pi_lt])
    ?_).trans ?_
  · simpa using long
  · logs [1 / 2 ≤ 1 - tailFn t ^ n ^ 2]

/-! ## Matrices with columns in a lattice -/

section
variable {Λ : Submodule ℤ (Vec (Fin n))} {Z : MS n} {e : ℝ}

theorem spans_integerLattice : IsFullRankLattice (integerLattice (Fin n)) :=
  ⟨isLat_integerLattice, linearSpan_integerLattice⟩

theorem latI_le_intLat (H : IMat n) : latI H ≤ integerLattice (Fin n) :=
  latM_one (ι := Fin n) ▸ latM_le_iff.2 ⟨H, (Matrix.one_mul _).symm⟩

theorem one_le_norm_of_mem_intLat {x : Vec (Fin n)} (hx : x ∈ integerLattice (Fin n)) (ne : x ≠ 0) : 1 ≤ ‖x‖ := by
  obtain ⟨z, rfl⟩ := mem_integerLattice.1 hx
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (mt (· ▸ map_zero integerPoint) ne : z ≠ 0)
  exact (one_le_abs_intCast hi).trans (abs_le_norm_castPoint (Int.castRingHom ℝ) z i)

theorem ofMat_mem_colLat : ofMat A ∈ colLat Λ ↔ latM A ≤ Λ := by
  rw [colLat, ← dual_integerLattice, ← homLat_eq_latTensor spans_integerLattice, ofMat_mem_homLat, ← latM_one,
    ← latM_mul, Matrix.mul_one]

theorem mem_colLat : Z ∈ colLat Λ ↔ ∀ j, Z j ∈ Λ := (ofMat_mem_colLat (A := Z.mat)).trans latM_le

theorem colLat_full (h : IsFullRankLattice Λ) :
    IsDiscreteLattice (colLat Λ) ∧ latticeRank (colLat Λ) = n ^ 2 ∧ linearSpan (colLat Λ) = ⊤ ∧
      covolume (colLat Λ) = covolume Λ ^ n := by
  simpa only [covol_integerLattice, mul_one] using latTensor_full spans_integerLattice h

theorem dual_colLat (h : IsFullRankLattice Λ) : dual (colLat Λ) = colLat (dual Λ) := by
  rw [dual_latTensor spans_integerLattice h, dual_integerLattice]

theorem le_norm_of_mem_colLat (long : ∀ y ∈ Λ, y ≠ 0 → t ≤ ‖y‖) (hZ : Z ∈ colLat Λ) (h0 : Z ≠ 0) : t ≤ ‖Z‖ :=
  have ⟨j, hj⟩ := not_forall.1 fun e => h0 (PiLp.ext e)
  (long _ (mem_colLat.1 hZ j) hj).trans (PiLp.norm_apply_le Z j)

theorem flat_colLat_le (h : IsFullRankLattice Λ) (hn : 1 ≤ n) (hs : 0 < s)
    (long : ∀ y ∈ dual Λ, y ≠ 0 → 2 ^ n * n * s⁻¹ ≤ ‖y‖) :
    gaussianMass s⁻¹ ((dual (colLat Λ) : Set (MS n)) \ {0}) ≤ exp (-4 ^ n) :=
  gaussianMass_le_of_long hn (colLat_full h).1.isLat_dual (inv_pos.2 hs) le_rfl fun _ hZ =>
    le_norm_of_mem_colLat long (dual_colLat h ▸ hZ)

theorem gaussianWeight_eq_prod (s : ℝ) (Z : MS n) : gaussianWeight s Z = ∏ j, gaussianWeight s (Z j) := by
  simp only [gaussianWeight, ← exp_sum, PiLp.norm_sq_eq_of_L2 _ Z, Finset.sum_div, Finset.mul_sum]

/-- The lattice of the matrices with columns in `Λ` is an orthogonal sum of `n` copies of `Λ`; so the mass of a coset
is a product over the columns. -/
theorem rhoCoset_colLat (h : IsDiscreteLattice Λ) (hs : 0 < s) (C : MS n) :
    rhoCoset s (colLat Λ) C = ∏ j, rhoCoset s Λ (C j) := by
  let e : (Fin n → Λ) ≃ colLat Λ := ⟨fun f => ⟨WithLp.toLp 2 fun j => f j, mem_colLat.2 fun j => (f j).2⟩,
    fun Z j => ⟨Z.1 j, mem_colLat.1 Z.2 j⟩, fun _ => rfl, fun _ => rfl⟩
  have product := (gaussianLaw_sum fun j => gaussSummable_lattice h hs (-C j)).2.1
  simp only [gaussianSum, sub_neg_eq_add, Finset.mul_sum, exp_sum] at product
  exact (e.tsum_eq _).symm.trans ((tsum_congr fun f => gaussianWeight_eq_prod ..).trans product)

/-- The normalizing constant of a discrete Gaussian on `Λ ⊗ ℤ^n` (Fact 2.3 (a)). -/
theorem rhoCoset_colLat_mem (h : IsFullRankLattice Λ) (hs : 0 < s)
    (he : gaussianMass s⁻¹ ((dual (colLat Λ) : Set (MS n)) \ {0}) ≤ e) (c : MS n) : rhoCoset s (colLat Λ) c ∈
      Set.Icc (s ^ (n ^ 2) / covolume Λ ^ n * (1 - e)) (s ^ (n ^ 2) / covolume Λ ^ n * (1 + e)) := by
  obtain ⟨lattice, rank, span, vol⟩ := colLat_full h
  rw [← rank, ← vol]
  exact rhoCoset_mem lattice hs (span ▸ mem_top) he

end

/-! ## Discrete Gaussians on rational lattices -/

section
variable {B : QMat n}

theorem toMS_mem_colLat {U : QMat n} {Λ} : toMS U ∈ colLat Λ ↔ Common.latticeOf U ≤ Λ := ofMat_mem_colLat

theorem colLat_lat_subset : (colLat (Common.latticeOf B) : Set (MS n)) ⊆ Set.range toMS := fun Z h => by
  obtain ⟨N, e⟩ := (latM_le_iff (A := matR B)).1 ((ofMat_mem_colLat (A := Z.mat)).1 h)
  exact ⟨B * ratM N, by rw [toMS, matR, Matrix.map_mul, map_intCast_map, ← e, ofMat_mat]⟩

/-- Sums over the rational matrices whose columns lie in a rational lattice. -/
theorem tsum_colLat (B : QMat n) (f : MS n → ℝ) :
    ∑' U, (colLat (Common.latticeOf B) : Set (MS n)).indicator f (toMS U) = ∑' Z : colLat (Common.latticeOf B), f Z :=
  (toMS_injective.tsum_eq (Set.support_indicator_subset.trans colLat_lat_subset)).trans (tsum_subtype _ f).symm

theorem lat_le_of_mem_support {w : ℝ} {C : RMat n} {U : QMat n} (h : U ∈ (colsLaw B w C).support) :
    Common.latticeOf U ≤ Common.latticeOf B := by
  obtain ⟨f, hf, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  refine latM_le.2 fun j => ?_
  obtain ⟨x, -, e⟩ := (PMF.mem_support_map_iff ..).1 (PMF.mem_support_pi.1 hf j)
  exact vecR_mem_lat.2 (e ▸ x.2 : f j ∈ _)

variable (hB : B.det ≠ 0) (hs : 0 < s)
include hB hs

theorem ptLaw_map (c : Vec (Fin n)) :
    (ptLaw B s c).map toSpace = (latticeGaussian (Common.latticeOf B) s c).map (↑) := by
  let e : listSpan ℤ (cols B) ≃ Common.latticeOf B := .ofBijective (fun x => ⟨toSpace x.1, vecR_mem_lat.2 x.2⟩)
    ⟨fun x y h => Subtype.ext (toSpace_injective (congrArg Subtype.val h)),
      fun y => have ⟨x, hx, e⟩ := exists_of_mem_latL ((lat_eq_latL B).le y.2); ⟨⟨x, hx⟩, Subtype.ext e⟩⟩
  rw [ptLaw, PMF.map_comp]
  exact map_gaussianLaw_listed (full_ratLat hB).isLattice hs e (fun _ => rfl) c

theorem ptLaw_real (c : Vec (Fin n)) (x : QVec n) : (ptLaw B s c).real x =
    (Common.latticeOf B : Set (Vec (Fin n))).indicator (fun y => gaussianWeight s (y - c)) (toSpace x) /
      rhoCoset s (Common.latticeOf B) (-c) := by
  rw [← PMF.real_map_of_injective _ toSpace_injective, ptLaw_map hB hs]
  by_cases hx : toSpace x ∈ Common.latticeOf B
  · rw [Set.indicator_of_mem (by exact hx), ← latticeGaussian_real (full_ratLat hB).isLattice hs c ⟨_, hx⟩]
    exact PMF.real_map_of_injective _ Subtype.val_injective ⟨_, hx⟩
  · rw [Set.indicator_of_notMem (by exact hx), zero_div, PMF.real_eq_zero]
    exact fun h => have ⟨y, _, e⟩ := (PMF.mem_support_map_iff ..).1 h; hx (e ▸ y.2)

/-- The probabilities of `colsLaw`: a discrete Gaussian on `Λ ⊗ ℤ^n` with center `C`. -/
theorem colsLaw_real (C : RMat n) (U : QMat n) : (colsLaw B s C).real U =
    (colLat (Common.latticeOf B) : Set (MS n)).indicator (fun Z => gaussianWeight s (Z - ofMat C)) (toMS U) /
      rhoCoset s (colLat (Common.latticeOf B)) (-ofMat C) := by
  refine (PMF.real_map_of_injective _ (e := fun f : Fin n → QVec n => of fun i j => f j i)
    (fun f g h => funext₂ fun j i => congrFun₂ h i j) fun j i => U i j).trans ?_
  rw [PMF.real_pi, rhoCoset_colLat (full_ratLat hB).isLattice hs]
  simp only [ptLaw_real hB hs, Finset.prod_div_distrib]
  congr 1
  by_cases h : toMS U ∈ colLat (Common.latticeOf B)
  · rw [Set.indicator_of_mem (by exact h), gaussianWeight_eq_prod]
    exact Finset.prod_congr rfl fun j _ => Set.indicator_of_mem (mem_colLat.1 h j) _
  · obtain ⟨j, hj⟩ := not_forall.1 (mt mem_colLat.2 h)
    rw [Set.indicator_of_notMem (by exact h)]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)

theorem colsLaw_map (C : RMat n) :
    (colsLaw B s C).map (fun U => toMS U - ofMat C) = cosetLaw (colLat (Common.latticeOf B)) s (-ofMat C) := by
  refine PMF.ext_real fun Z => ?_
  by_cases h : Z + ofMat C ∈ colLat (Common.latticeOf B)
  · obtain ⟨U, e⟩ := colLat_lat_subset h
    obtain rfl : toMS U - ofMat C = Z := sub_eq_iff_eq_add.2 e
    rw [sub_add_cancel] at h
    rw [PMF.real_map_of_injective _ fun _ _ e => toMS_injective (sub_left_injective e), colsLaw_real hB hs,
      Set.indicator_of_mem (by exact h), sub_eq_add_neg]
    exact (real_cosetLaw_add (colLat_full (full_ratLat hB)).1 hs _ ⟨_, h⟩).symm
  · rw [PMF.real_eq_zero, PMF.real_eq_zero]
    · rwa [mem_support_cosetLaw (colLat_full (full_ratLat hB)).1 hs, sub_neg_eq_add]
    · rw [PMF.mem_support_map_iff]
      rintro ⟨U, hU, rfl⟩
      exact h (by rw [sub_add_cancel]; exact toMS_mem_colLat.2 (lat_le_of_mem_support hU))

/-- Tails of `colsLaw` from masses. -/
theorem pr_colsLaw_le {θ : ℝ} (hθ : 0 ≤ θ)
    (flat : gaussianMass s⁻¹ ((dual (colLat (Common.latticeOf B)) : Set (MS n)) \ {0}) ≤ 1 / 3)
    (C : RMat n) {A : Set (MS n)}
    (far : ∑' Z : colLat (Common.latticeOf B), A.indicator (gaussianWeight s) (Z + -ofMat C) ≤
      θ * gaussianMass s (colLat (Common.latticeOf B) : Set (MS n))) :
    (colsLaw B s C).prob {U | toMS U - ofMat C ∈ A} ≤ 2 * θ := by
  obtain ⟨lattice, -, span, -⟩ := colLat_full (full_ratLat hB)
  have tail := pr_cosetLaw_le_two_mul lattice hs (span ▸ mem_top) far hθ flat
  rwa [← colsLaw_map hB hs, PMF.pr_map] at tail

end

/-! ## The lattice `h ℤ^n` -/

variable {h : ℚ} (hh : 0 < h)
include hh

theorem det_grid_ne : (h • (1 : QMat n)).det ≠ 0 := by simp [hh.ne']

theorem covol_grid : covolume (Common.latticeOf (h • (1 : QMat n))) = h ^ n := by
  simp [covol_lat (det_grid_ne hh), abs_of_pos (Rat.cast_pos (K := ℝ).2 hh)]

theorem gsOf_grid_le : gsOf (h • (1 : QMat n)) ≤ h :=
  (gsOf_smul_le hh.le 1).trans (mul_le_of_le_one_right (by positivity) gsOf_one_le)

/-- The nonzero points of the dual of `h ℤ^(n × n)` have small mass under `ρ_(1/s)` for `s ≥ 2^n n h`. -/
theorem flat_grid_le (hn : 1 ≤ n) (le : 2 ^ n * n * h ≤ s) :
    gaussianMass s⁻¹ ((dual (colLat (Common.latticeOf (h • (1 : QMat n)))) : Set (MS n)) \ {0}) ≤ exp (-4 ^ n) := by
  have hs : 0 < s := lt_of_lt_of_le (by positivity) le
  refine flat_colLat_le (full_ratLat (det_grid_ne hh)) hn hs fun y hy h0 => ?_
  rw [lat_smul, dual_smul (by positivity),
    mem_smul_iff (by positivity), inv_inv, lat_eq_latM, matR, Matrix.map_one _ (map_zero _) (map_one _), latM_one,
    dual_integerLattice] at hy
  have one := one_le_norm_of_mem_intLat hy (smul_ne_zero (by positivity) h0)
  rw [norm_smul_of_nonneg (by positivity)] at one
  rw [← div_eq_mul_inv, div_le_iff₀' hs]
  exact (le_mul_of_one_le_right (by positivity) one).trans (by rw [← mul_assoc]; gcongr)

end QL.P02.Rand

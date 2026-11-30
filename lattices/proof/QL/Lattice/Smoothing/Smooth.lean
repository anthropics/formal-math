/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Mass.Coset
import Mathlib.Analysis.Normed.Group.Tannery

/-! # The flatness factor and the smoothing parameter -/

public section

namespace QL.Euclid

open Real Submodule Set
open scoped InnerProductSpace Pointwise

variable {F F' : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
  {L L' : Submodule ℤ F} {s s' ε ε' μ a : ℝ}

/-! ## Basic properties -/

@[sign] theorem eta_nonneg (ε : ℝ) (L : Submodule ℤ F) : 0 ≤ smoothingParameter ε L := sInf_nonneg fun _ h => h.1.le

@[simp] theorem flatness_bot (s : ℝ) : flatness (⊥ : Submodule ℤ F) s = 0 := by simp [flatness]

@[simp] theorem eta_bot (ε : ℝ) : smoothingParameter ε (⊥ : Submodule ℤ F) = 0 := by
  by_cases h : 0 ≤ ε
  · simp only [smoothingParameter, flatness_bot, h, and_true]; exact csInf_Ioi
  · simp [smoothingParameter, h]

theorem eta_le_of_flatness_le (hs : 0 < s) (le : flatness L s ≤ ε) : smoothingParameter ε L ≤ s :=
  csInf_le ⟨0, fun _ h => h.1.le⟩ ⟨hs, le⟩

/-- Scaling. -/
theorem flatness_smul (ha : 0 < a) (L : Submodule ℤ F) (s : ℝ) : flatness (a • L) (a * s) = flatness L s := by
  have e : ((a⁻¹ • dual L : Submodule ℤ F) : Set F) \ {0} = (a⁻¹ • ·) '' ((dual L : Set F) \ {0}) := by
    rw [image_sdiff (smul_right_injective F (inv_ne_zero ha.ne')), image_singleton, smul_zero]
    rfl
  rw [flatness_eq, flatness_eq, dual_smul ha.ne', e, mul_inv]
  exact gaussianMass_image (inv_ne_zero ha.ne') (smul_right_injective F (inv_ne_zero ha.ne')).injOn
      (fun _ _ => norm_smul ..) _

private theorem eta_eq_mul {M : Submodule ℤ F'} (ha : 0 < a) (ε : ℝ)
    (e : ∀ s, 0 < s → flatness M (a * s) = flatness L s) :
    smoothingParameter ε M = a * smoothingParameter ε L := by
  rw [smoothingParameter, smoothingParameter, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg ha.le]
  congr 1
  ext s
  obtain ⟨s, rfl⟩ := mul_left_surjective₀ ha.ne' s
  refine .trans ?_ (smul_mem_smul_set_iff₀ ha.ne' _ s).symm
  simp only [mem_ofPred_eq, mul_pos_iff_of_pos_left ha]
  exact and_congr_right fun hs => by rw [e s hs]

theorem eta_smul (ha : 0 < a) (ε : ℝ) (L : Submodule ℤ F) : smoothingParameter ε (a • L) = a * smoothingParameter ε L :=
  eta_eq_mul ha ε fun s _ => flatness_smul ha L s

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ F']

/-- `y` and `-y` together contribute at most `ε_L(s)`. -/
theorem two_mul_gaussianWeight_le (h : IsDiscreteLattice L) (hs : 0 < s) {y : F} (hy : y ∈ (dual L : Set F) \ {0}) :
    2 * gaussianWeight s⁻¹ y ≤ flatness L s := by
  classical
  have summable := summable_gaussianWeight_subset h.isLat_dual (inv_pos.2 hs) (Set.sdiff_subset (t := {0}))
  have neg_mem : -y ∈ (dual L : Set F) \ {0} := ⟨neg_mem hy.1, neg_ne_zero.2 hy.2⟩
  have : IsAddTorsionFree F := .of_isTorsionFree ℝ F
  have ne : (⟨y, hy⟩ : ↥((dual L : Set F) \ {0})) ≠ ⟨-y, neg_mem⟩ := fun e =>
    hy.2 (self_eq_neg.1 (congrArg Subtype.val e))
  have pair := summable.sum_le_tsum {⟨y, hy⟩, ⟨-y, neg_mem⟩} fun _ _ => (gaussianWeight_pos ..).le
  rwa [Finset.sum_pair ne, gaussianWeight_neg, ← two_mul, ← gaussianMass, ← flatness_eq] at pair

/-- Monotonicity in the width. -/
theorem flatness_anti (h : IsDiscreteLattice L) (hs : 0 < s) (le : s ≤ s') : flatness L s' ≤ flatness L s :=
  gaussianMass_subset_mono_width h.isLat_dual (one_div_pos.2 (hs.trans_le le))
    (one_div_le_one_div_of_le hs le) sdiff_subset

/-- PAPER. P01 Definition 11.3: `η_ε(X)` is the least `ς > 0` with `ρ_{1/ς}(X^* ∖ 0) ≤ ε`. -/
theorem isLeast_smoothing {X : Submodule ℤ F} (h : IsDiscreteLattice X) (h0 : X ≠ ⊥) {ε : ℝ}
    (hε : 0 < ε) :
    IsLeast {s | 0 < s ∧ gaussianMass (1 / s) ((dual X : Set F) \ {0}) ≤ ε} (smoothingParameter ε X) := by
  set Z := (dual X : Set F) \ {0}
  have rho_one_div (s : ℝ) (y : F) : gaussianWeight (1 / s) y = exp (-π * (‖y‖ ^ 2 * s ^ 2)) := by simp [gaussianWeight]
  have hsum {s : ℝ} (hs : 0 < s) := summable_gaussianWeight_subset h.isLat_dual (one_div_pos.2 hs)
    (Z := Z) Set.sdiff_subset
  have hlim : Filter.Tendsto (fun s => gaussianMass (1 / s) Z) Filter.atTop (nhds (∑' _ : Z, 0)) := by
    refine tendsto_tsum_of_dominated_convergence (hsum one_pos) (fun y => ?_)
      ((Filter.eventually_ge_atTop 1).mono fun s hs y => ?_)
    · have := norm_pos_iff.2 y.2.2
      simp only [rho_one_div]
      exact tendsto_exp_atBot.comp (((Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop
        (by positivity)).const_mul_atTop_of_neg (neg_lt_zero.2 pi_pos))
    · rw [norm_of_nonneg (gaussianWeight_pos _ _).le, rho_one_div, rho_one_div, neg_mul, neg_mul]
      gcongr
  have hne : {s | 0 < s ∧ gaussianMass (1 / s) Z ≤ ε}.Nonempty :=
    ((Filter.eventually_gt_atTop 0).and (hlim.eventually_le_const (by simpa))).exists
  have hlb : (covolume X / (1 + ε)) ^ (latticeRank X : ℝ)⁻¹ ∈ lowerBounds {s | 0 < s ∧ gaussianMass (1 / s) Z ≤ ε} :=
    fun s hs => by
    have mass := pow_div_covol_le_gaussianMass h.isLat_dual (one_div_pos.2 hs.1)
    have small := hs.2
    rw [gaussianMass_diff_zero h.isLat_dual (one_div_pos.2 hs.1)] at small
    rw [h.rk_dual, h.covol_dual_eq, div_div_eq_mul_div, div_one, one_div, inv_pow, inv_mul_eq_div] at mass
    rw [rpow_inv_le_iff_of_pos (div_pos h.covol_pos (by positivity)).le hs.1.le (mod_cast h.one_le_rk_iff.2 h0),
      rpow_natCast, div_le_comm₀ (by positivity) (pow_pos hs.1 _)]
    rw [one_div] at small
    linarith
  have hp := (rpow_pos_of_pos (div_pos h.covol_pos (by positivity)) _).trans_le (le_csInf hne hlb)
  refine ⟨⟨hp, (hsum hp).tsum_le_of_sum_le fun T => ?_⟩, fun _ => csInf_le ⟨_, hlb⟩⟩
  refine closure_minimal (t := {s | ∑ y ∈ T, gaussianWeight (1 / s) (y : F) ≤ ε})
    (fun s hs => ((hsum hs.1).sum_le_tsum T fun _ _ => (gaussianWeight_pos _ _).le).trans hs.2)
      (isClosed_le ?_ continuous_const)
    (csInf_mem_closure hne ⟨_, hlb⟩)
  simp only [rho_one_div]
  fun_prop

@[sign] theorem eta_pos (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) (hε : 0 < ε) : 0 < smoothingParameter ε L :=
  (isLeast_smoothing h h0 hε).1.1

/-- `ε_L(s) ≤ ε` means `s ≥ η_ε(L)`. -/
theorem flatness_le_iff (h : IsDiscreteLattice L) (hs : 0 < s) (hε : 0 < ε) :
    flatness L s ≤ ε ↔ smoothingParameter ε L ≤ s := by
  refine ⟨eta_le_of_flatness_le hs, fun le => ?_⟩
  rcases eq_or_ne L ⊥ with rfl | h0
  · simpa using hε.le
  · exact (flatness_anti h (eta_pos h h0 hε) le).trans (isLeast_smoothing h h0 hε).1.2

omit [FiniteDimensional ℝ F'] in
/-- A bound for `η_ε(M)` from a comparison of the flatness factors. -/
theorem eta_le_mul_of_flatness_le {M : Submodule ℤ F'} (h : IsDiscreteLattice L) (hε : 0 < ε) (hμ : 0 < μ)
    (le : ∀ s, 0 < s → flatness L s ≤ ε → flatness M (μ * s) ≤ ε') :
    smoothingParameter ε' M ≤ μ * smoothingParameter ε L := by
  refine le_of_forall_gt_imp_ge_of_dense fun t lt => ?_
  have lt' := (lt_div_iff₀' hμ).2 lt
  have ht := (eta_nonneg ..).trans_lt lt'
  simpa [mul_div_cancel₀ _ hμ.ne'] using eta_le_of_flatness_le (mul_pos hμ ht)
    (le _ ht ((flatness_le_iff h ht hε).2 lt'.le))

theorem eta_anti (h : IsDiscreteLattice L) (hε : 0 < ε) (le : ε ≤ ε') :
    smoothingParameter ε' L ≤ smoothingParameter ε L := by
  simpa using eta_le_mul_of_flatness_le h hε one_pos fun s _ e => by simpa using e.trans le

/-! ## Linear images and sublattices -/

/-- A lattice `Λ` that contains the image `A L` and lies in its span, for `‖A‖ ≤ μ`. -/
theorem flatness_le_of_linearImage (h : IsDiscreteLattice L) (hs : 0 < s) (hμ : 0 < μ) {A : F →ₗ[ℝ] F'}
    (hA : ∀ x ∈ linearSpan L, ‖A x‖ ≤ μ * ‖x‖) {Λ : Submodule ℤ F'} (h' : IsDiscreteLattice Λ)
    (le : linearImage A L ≤ Λ) (le' : ∀ y ∈ Λ, y ∈ linearSpan (linearImage A L)) :
    flatness Λ (μ * s) ≤ flatness L s := by
  obtain ⟨mem, inj, mass⟩ := adjoint_dual h hs hμ hA h' le le'
  rw [flatness_eq, flatness_eq]
  refine (mass _ sdiff_subset).trans (gaussianMass_mono h.isLat_dual (inv_pos.2 hs) ?_ sdiff_subset)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨mem ⟨w, hw.1, rfl⟩, fun e => hw.2 (disjoint_def.1 inj w hw.1.1 e)⟩

/-- P02 Fact 2.3 (d)(i), for the smoothing parameter. -/
theorem eta_le_of_linearImage (h : IsDiscreteLattice L) (hε : 0 < ε) (hμ : 0 < μ) {A : F →ₗ[ℝ] F'}
    (hA : ∀ x ∈ linearSpan L, ‖A x‖ ≤ μ * ‖x‖) {Λ : Submodule ℤ F'} (h' : IsDiscreteLattice Λ)
    (le : linearImage A L ≤ Λ) (le' : ∀ y ∈ Λ, y ∈ linearSpan (linearImage A L)) :
    smoothingParameter ε Λ ≤ μ * smoothingParameter ε L :=
  eta_le_mul_of_flatness_le h hε hμ fun _ hs e => (flatness_le_of_linearImage h hs hμ hA h' le le').trans e

theorem flatness_linearImage_le (h : IsDiscreteLattice L) (hs : 0 < s) (hμ : 0 < μ) {A : F →ₗ[ℝ] F'}
    (hA : ∀ x ∈ linearSpan L, ‖A x‖ ≤ μ * ‖x‖) (h' : IsDiscreteLattice (linearImage A L)) :
    flatness (linearImage A L) (μ * s) ≤ flatness L s :=
  flatness_le_of_linearImage h hs hμ hA h' le_rfl fun _ hy => subset_span hy

namespace BiLipschitz

variable {b : ℝ} {L' : Submodule ℤ F'} (h : BiLipschitz a b L L')
include h

theorem flatness_le (hs : 0 < s) : flatness L' (b * s) ≤ flatness L s := by
  have image := h.isLat
  obtain ⟨hL, f, rfl, hf⟩ := h
  exact flatness_linearImage_le hL hs hf.upper_pos hf.upper image

end BiLipschitz

theorem BiLipschitz.flatness_eq {L' : Submodule ℤ F'} (h : BiLipschitz a a L L') (hs : 0 < s) :
    flatness L' (a * s) = flatness L s :=
  (h.flatness_le hs).antisymm (by simpa [h.pos.1.ne'] using h.symm.flatness_le (mul_pos h.pos.1 hs))

theorem BiLipschitz.eta_eq {L' : Submodule ℤ F'} (h : BiLipschitz a a L L') (ε : ℝ) :
    smoothingParameter ε L' = a * smoothingParameter ε L :=
  eta_eq_mul h.pos.1 ε fun _ => h.flatness_eq

/-- Sublattices of full rank. -/
theorem flatness_le_of_le (h : IsDiscreteLattice L) (le : L' ≤ L) (e : latticeRank L' = latticeRank L) (hs : 0 < s) :
    flatness L s ≤ flatness L' s :=
  gaussianMass_mono (h.mono le).isLat_dual (one_div_pos.2 hs)
    (sdiff_subset_sdiff_left (dual_anti le (h.linearSpan_eq_of_rk_eq le e).ge)) sdiff_subset

theorem eta_le_of_le (h : IsDiscreteLattice L) (le : L' ≤ L) (e : latticeRank L' = latticeRank L) (hε : 0 < ε) :
    smoothingParameter ε L ≤ smoothingParameter ε L' := by
  simpa using eta_le_mul_of_flatness_le (h.mono le) hε one_pos fun s hs f => by
    simpa using (flatness_le_of_le h le e hs).trans f

end QL.Euclid

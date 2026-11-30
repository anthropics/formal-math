/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Mass.Coords
import QL.Gauss.Schmidt.Mass
public import QL.Gauss.Weight.Mild
import QL.LinAlg.Euclid.Numbers

/-! # Gaussian masses of Euclidean lattices (P01, A.2) -/

public section

namespace QL

open Euclid Module

open scoped Real InnerProductSpace Matrix

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L : Submodule ℤ F} {s x : ℝ} {c : F}

variable [FiniteDimensional ℝ F]

@[sign] theorem rhoCoset_pos (h : IsDiscreteLattice L) (hs : 0 < s) (c : F) : 0 < rhoCoset s L c :=
  (summable_rho h hs c).tsum_pos (fun _ => (gaussianWeight_pos _ _).le) 0 (gaussianWeight_pos _ _)

theorem summable_gaussianWeight_subset (h : IsDiscreteLattice L) (hs : 0 < s) {Z : Set F} (hZ : Z ⊆ L) :
    Summable fun y : Z => gaussianWeight s (y : F) := by
  simpa using! (summable_rho h hs 0).comp_injective (Set.inclusion_injective hZ)

theorem Euclid.IsDiscreteLattice.gaussPoints (h : IsDiscreteLattice L) : GaussPoints fun y : L => (y : F) :=
  fun _ hs => summable_gaussianWeight_subset h hs subset_rfl

theorem gaussianMass_mono (h : IsDiscreteLattice L) (hs : 0 < s) {Z Z' : Set F} (hZ : Z ⊆ Z') (hZ' : Z' ⊆ L) :
    gaussianMass s Z ≤ gaussianMass s Z' := by
  exact tsum_comp_le_tsum_of_inj (summable_gaussianWeight_subset h hs hZ') (fun _ => (gaussianWeight_pos _ _).le)
    (Set.inclusion_injective hZ)

theorem gaussianMass_diff_zero (h : IsDiscreteLattice L) (hs : 0 < s) :
    gaussianMass s ((L : Set F) \ {0}) = gaussianMass s (L : Set F) - 1 :=
  gaussianSum_diff (q := fun x => ‖x‖ ^ 2 / s ^ 2) (summable_gaussianWeight_subset h hs subset_rfl) L.zero_mem (by simp)

theorem latticeGaussian_real (h : IsDiscreteLattice L) (hs : 0 < s) (c : F) (y : L) :
    (latticeGaussian L s c).real y = gaussianWeight s (y - c) / rhoCoset s L (-c) := by
  simp only [latticeGaussian, sub_eq_add_neg]
  exact gaussianLaw_real (summable_rho h hs (-c)) y

/-! ## Poisson summation (Lemma A.2 (a)), dependence on the width (A.3) -/

/-- PAPER. P01 Lemma A.2 (a), with `δ = ρ_{1/s}(L* ∖ 0)`. The clauses are read off `formMass_poisson`,
`mul_formMass_zero_le`, `formMass_le_zero` and `inv_sqrt_det_le_formMass` in a basis of `L`. -/
theorem rhoCoset_poisson_bounds (h : IsDiscreteLattice L) (hs : 0 < s) (hc : c ∈ linearSpan L) :
    let δ := gaussianMass s⁻¹ ((dual L : Set F) \ {0})
    (rhoCoset s L c : ℂ) = (s ^ latticeRank L / covolume L : ℝ) *
        ∑' y : dual L, (gaussianWeight s⁻¹ (y : F) : ℂ) * Complex.exp (2 * π * Complex.I * (⟪(y : F), c⟫_ℝ : ℝ)) ∧
      (1 - δ) / (1 + δ) * gaussianMass s (L : Set F) ≤ rhoCoset s L c ∧ rhoCoset s L c ≤ gaussianMass s (L : Set F) ∧
      s ^ latticeRank L / covolume L ≤ gaussianMass s (L : Set F) := by
  obtain ⟨b, hb⟩ := exists_isBasis h
  obtain ⟨t, rfl⟩ := hb.exists_coords hc
  have hS := hb.posDef_gramWidth hs
  simp only [hb.rhoCoset_sum_eq_formMass, hb.gaussianMass_eq_formMass, ← hb.inv_sqrt_det hs,
    gaussianMass_diff_zero h.isLat_dual (inv_pos.2 hs), hb.gaussianMass_dual_eq_formMass hs]
  refine ⟨?_, mul_formMass_zero_le hS le_rfl t, formMass_le_zero hS t, inv_sqrt_det_le_formMass hS⟩
  obtain ⟨e, norms, products⟩ := hb.exists_dual_coords hs
  rw [formMass_poisson hS, ← e.tsum_eq]
  refine congrArg _ (tsum_congr fun w => ?_)
  rw [gaussianWeight, norms, products, Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  rfl

/-- P01 Lemma A.2 (a), the identity (Poisson). -/
theorem rhoCoset_poisson (h : IsDiscreteLattice L) (hs : 0 < s) (hc : c ∈ linearSpan L) :
    (rhoCoset s L c : ℂ) = (s ^ latticeRank L / covolume L : ℝ) *
      ∑' y : dual L, (gaussianWeight s⁻¹ (y : F) : ℂ) * Complex.exp (2 * π * Complex.I * (⟪(y : F), c⟫_ℝ : ℝ)) :=
  (rhoCoset_poisson_bounds h hs hc).1

/-- The real form; the dual mass is `gaussianMass s⁻¹ (dual L)`. -/
theorem poissonSum_lattice (h : IsDiscreteLattice L) (hs : 0 < s) :
    PoissonSum (fun c : linearSpan L => rhoCoset s L c) (s ^ latticeRank L / covolume L)
      (fun w : dual L => ‖(w : F)‖ ^ 2 / s⁻¹ ^ 2) fun w c => ⟪(w : F), (c : F)⟫_ℝ :=
  have summable := summable_gaussianWeight_subset h.isLat_dual (inv_pos.2 hs) subset_rfl
  ⟨div_pos (pow_pos hs _) h.covol_pos, summable, by simp, by simp, by simp,
    fun c => GaussSummable.eq_cos summable (rhoCoset_poisson h hs c.2)⟩

/-- (Poisson) for `c = 0`. -/
theorem gaussianMass_eq_dual (h : IsDiscreteLattice L) (hs : 0 < s) :
    gaussianMass s (L : Set F) = s ^ latticeRank L / covolume L * gaussianMass s⁻¹ (dual L : Set F) :=
  (rhoCoset_zero s L).symm.trans (poissonSum_lattice h hs).eq_dual

/-- P01 Lemma A.2 (a), the upper bound for a coset. -/
theorem rhoCoset_le (h : IsDiscreteLattice L) (hs : 0 < s) (hc : c ∈ linearSpan L) :
    rhoCoset s L c ≤ gaussianMass s (L : Set F) :=
  (rhoCoset_poisson_bounds h hs hc).2.2.1

/-- P01 Lemma A.2 (a), the last clause. -/
theorem pow_div_covol_le_gaussianMass (h : IsDiscreteLattice L) (hs : 0 < s) :
    s ^ latticeRank L / covolume L ≤ gaussianMass s (L : Set F) :=
  (rhoCoset_poisson_bounds h hs (zero_mem _)).2.2.2

theorem gaussianMass_subset_mono_width (h : IsDiscreteLattice L) (hs : 0 < s) {s' : ℝ} (hs' : s ≤ s') {Z : Set F}
    (hZ : Z ⊆ L) :
    gaussianMass s Z ≤ gaussianMass s' Z := by
  refine gaussianSum_anti (summable_gaussianWeight_subset h (hs.trans_le hs') hZ) fun y => ?_
  gcongr

/-- PAPER. P01 Lemma A.2 (c). -/
theorem rhoSet_monotoneOn (h : IsDiscreteLattice L) :
    MonotoneOn (fun s => gaussianMass s (L : Set F)) (Set.Ioi 0) ∧
    AntitoneOn (fun s => gaussianMass s (L : Set F) / s ^ latticeRank L) (Set.Ioi 0) := by
  have multiple {t : ℝ} (ht : 0 < t) :
      gaussianMass t (L : Set F) / t ^ latticeRank L = gaussianMass t⁻¹ (dual L : Set F) / covolume L := by
    rw [gaussianMass_eq_dual h ht]
    field_simp
  refine ⟨fun s hs s' _ le => gaussianMass_subset_mono_width h hs le subset_rfl, fun s hs s' hs' le => ?_⟩
  simp only [multiple hs, multiple hs']
  have termwise := gaussianMass_subset_mono_width h.isLat_dual (inv_pos.2 hs') (inv_anti₀ hs le) subset_rfl
  exact div_le_div_of_nonneg_right termwise h.covol_pos.le

/-- P01 Lemma A.2 (c), first part. -/
theorem gaussianMass_mono_width (h : IsDiscreteLattice L) (hs : 0 < s) {s' : ℝ} (hs' : s ≤ s') :
    gaussianMass s (L : Set F) ≤ gaussianMass s' (L : Set F) := gaussianMass_subset_mono_width h hs hs' subset_rfl

/-- P01 Lemma A.2 (c), second part. -/
theorem gaussianMass_div_pow_anti (h : IsDiscreteLattice L) (hs : 0 < s) {s' : ℝ} (hs' : s ≤ s') :
    gaussianMass s' (L : Set F) / s' ^ latticeRank L ≤ gaussianMass s (L : Set F) / s ^ latticeRank L :=
  (rhoSet_monotoneOn h).2 hs (hs.trans_le hs') hs'

/-- PAPER. P01 Lemma A.6 (a), without coordinates: `formMass_inv_le_of_gsSq`. -/
theorem rhoSet_dual_le_of_basis (h : IsDiscreteLattice L) {m : ℕ} (b : Basis (Fin m) ℤ L) {R : ℝ}
    (hb : ∀ i, ‖InnerProductSpace.gramSchmidt ℝ (fun j => (b j : F)) i‖ ≤ R) (hs : 0 < s) (hR : R ≤ s) :
    gaussianMass s⁻¹ (dual L : Set F) ≤ (1 + 2.01 * Real.exp (-π * s ^ 2 / R ^ 2)) ^ m := by
  have hS := (h.isBasis b).posDef_gramWidth hs
  rw [(h.isBasis b).gaussianMass_dual_eq_formMass hs]
  rcases m with _ | m
  · simpa using formMass_inv_le_of_gsSq hS le_rfl fun i => i.elim0
  have h0 : 0 < R := (norm_pos_iff.2 (InnerProductSpace.gramSchmidt_ne_zero 0 (h.isBasis b).indep)).trans_le (hb 0)
  rw [mul_div_assoc, ← div_pow]
  refine formMass_inv_le_of_gsSq hS ((one_le_div h0).2 hR) fun i => ?_
  rw [gsSq_smul (by positivity), gsSq_gram]
  field_simp
  exact pow_le_pow_left₀ (norm_nonneg _) (hb i) 2

end QL

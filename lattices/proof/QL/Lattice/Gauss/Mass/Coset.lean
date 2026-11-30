/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Mass.Basic
import QL.Num.Series.Basic

/-! # Gaussian masses of cosets of a lattice -/

public section

namespace QL

open Euclid Module Real Submodule
open scoped InnerProductSpace Pointwise

variable {F F' : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F']
  [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] {L : Submodule ℤ F} {ε s s' a μ : ℝ} {c x : F}

section
variable {E : Type*} [NormedAddCommGroup E]

theorem Mild.summable_coset [NormedSpace ℝ E] [CompleteSpace E] {f : F → E} (hf : Mild f) (h : IsDiscreteLattice L)
    (hs : 0 < s) (c : F) : Summable fun y : L => gaussianWeight s (y + c) • f (y + c) := by
  obtain ⟨C, -, hC⟩ := hf.gaussianWeight_mul_norm_le hs (lt_add_one s)
  refine ((summable_rho h (by positivity) c).mul_left C).of_norm_bounded fun y => le_of_eq_of_le ?_ (hC _)
  rw [norm_smul, norm_of_nonneg (gaussianWeight_pos ..).le]

/-- The same for real values, written with a product. -/
theorem Mild.summable_coset_mul {f : F → ℝ} (hf : Mild f) (h : IsDiscreteLattice L) (hs : 0 < s) (c : F) :
    Summable fun y : L => gaussianWeight s (y + c) * f (y + c) := hf.summable_coset h hs c

theorem Mild.summable {f : F → ℝ} (hf : Mild f) (h : IsDiscreteLattice L) (hs : 0 < s) :
    Summable fun y : L => gaussianWeight s (y : F) * f y := by simpa using hf.summable_coset_mul h hs 0

end

theorem gaussianMass_pos (h : IsDiscreteLattice L) (hs : 0 < s) : 0 < gaussianMass s (L : Set F) :=
  rhoCoset_zero s L ▸ rhoCoset_pos h hs 0

theorem gaussianWeight_le_gaussianMass (h : IsDiscreteLattice L) (hs : 0 < s) {Z : Set F} (hZ : Z ⊆ L) (hx : x ∈ Z) :
    gaussianWeight s x ≤ gaussianMass s Z :=
  (summable_gaussianWeight_subset h hs hZ).le_tsum ⟨x, hx⟩ fun _ _ => (gaussianWeight_pos ..).le

@[sign] theorem one_le_gaussianMass (h : IsDiscreteLattice L) (hs : 0 < s) : 1 ≤ gaussianMass s (L : Set F) :=
  gaussianWeight_zero (F := F) s ▸ gaussianWeight_le_gaussianMass h hs subset_rfl L.zero_mem

theorem summable_indicator_gaussianWeight (h : IsDiscreteLattice L) (hs : 0 < s) (c : F) (A : Set F) :
    Summable fun y : L => A.indicator (gaussianWeight s) (y + c) :=
  (summable_rho h hs c).of_nonneg_of_le (fun _ => Set.indicator_nonneg (fun _ _ => (gaussianWeight_pos ..).le) _)
    fun _ => Set.indicator_le_self' (fun _ _ => (gaussianWeight_pos ..).le) _

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
theorem tsum_indicator_gaussianWeight (s : ℝ) (c : F) (A : Set F) :
    ∑' y : L, A.indicator (gaussianWeight s) (y + c) = gaussianMass s ({y | y - c ∈ L} ∩ A) := by
  let e : {y : L | (y : F) + c ∈ A} ≃ ↥({y | y - c ∈ L} ∩ A) :=
    ⟨fun y => ⟨y + c, by simp, y.2⟩, fun y => ⟨⟨y - c, y.2.1⟩, by simpa using y.2.2⟩, fun y => by simp, fun y => by
      simp⟩
  rw [gaussianMass, ← e.tsum_eq]
  exact (tsum_subtype {y : L | (y : F) + c ∈ A} fun y => gaussianWeight s (y + c)).symm

/-- P02 Fact 2.3 (a)(i); P03 Fact 1.5 (a)(i): Poisson summation. -/
theorem rhoCoset_eq_cos (h : IsDiscreteLattice L) (hs : 0 < s) (hc : c ∈ linearSpan L) :
    rhoCoset s L c = s ^ latticeRank L / covolume L * ∑' w : dual L,
      gaussianWeight s⁻¹ (w : F) * cos (2 * π * ⟪(w : F), c⟫_ℝ) :=
  (poissonSum_lattice h hs).eq_cos ⟨c, hc⟩

omit [FiniteDimensional ℝ F] in
theorem Euclid.flatness_eq (L : Submodule ℤ F) (s : ℝ) : flatness L s = gaussianMass s⁻¹ ((dual L : Set F) \ {0}) := by
  rw [flatness, one_div]

omit [FiniteDimensional ℝ F] in
@[sign] theorem Euclid.flatness_nonneg (L : Submodule ℤ F) (s : ℝ) : 0 ≤ flatness L s := gaussianMass_nonneg _ _

theorem Euclid.flatness_eq_sub_one (h : IsDiscreteLattice L) (hs : 0 < s) :
    flatness L s = gaussianMass s⁻¹ (dual L : Set F) - 1 := by
  rw [flatness_eq, gaussianMass_diff_zero h.isLat_dual (inv_pos.2 hs)]

theorem Euclid.one_add_flatness (h : IsDiscreteLattice L) (hs : 0 < s) :
    1 + flatness L s = gaussianMass s⁻¹ (dual L : Set F) := by
  rw [flatness_eq_sub_one h hs, add_sub_cancel]

/-- P02 Fact 2.3 (a)(i); P03 Fact 1.5 (a)(i): the bounds, in the span of a lattice of any rank. -/
theorem rhoCoset_mem_Icc (h : IsDiscreteLattice L) (hs : 0 < s) (le : flatness L s ≤ ε) (hc : c ∈ linearSpan L) :
    rhoCoset s L c ∈ Set.Icc ((1 - ε) * (s ^ latticeRank L / covolume L))
    ((1 + ε) * (s ^ latticeRank L / covolume L)) :=
  (poissonSum_lattice h hs).mem_Icc ((flatness_eq_sub_one h hs).ge.trans le) ⟨c, hc⟩

/-- PAPER. P02 Fact 2.3 (a)(ii); P03 Fact 1.5 (a)(ii); from P01 Lemma A.2 (a) and (c). -/
theorem rhoSet_mul_le (h : IsDiscreteLattice L) (hs : 0 < s) (ha : 1 ≤ a) :
    s ^ latticeRank L / covolume L ≤ gaussianMass s (L : Set F) ∧ gaussianMass (a * s) (L : Set F) ≤
      a ^ latticeRank L * gaussianMass s (L : Set F) := by
  refine ⟨pow_div_covol_le_gaussianMass h hs, ?_⟩
  have := gaussianMass_div_pow_anti h hs (le_mul_of_one_le_left hs.le ha)
  rw [div_le_iff₀ (by positivity)] at this
  exact this.trans_eq (by rw [mul_pow]; field_simp)

/-- The component of `c` orthogonal to the lattice splits off. -/
theorem gaussianWeight_add_split (s : ℝ) (c : F) (y : L) :
    gaussianWeight s (y + c) = gaussianWeight s ((linearSpan L)ᗮ.starProjection c) *
      gaussianWeight s (y + (linearSpan L).starProjection c) := by
  rw [mul_comm, ← gaussianWeight_add_of_inner_eq_zero, add_assoc, starProjection_add_starProjection_orthogonal]
  exact inner_right_of_mem_orthogonal (add_mem (subset_span y.2) (starProjection_apply_mem ..))
    (starProjection_apply_mem ..)

theorem rhoCoset_eq_mul_proj (s : ℝ) (c : F) :
    rhoCoset s L c = gaussianWeight s ((linearSpan L)ᗮ.starProjection c) *
      rhoCoset s L ((linearSpan L).starProjection c) := by
  simp only [rhoCoset, gaussianWeight_add_split s c, tsum_mul_left]

/-- PAPER. P02 Fact 2.3 (a)(iii). The center is any point; for `c` in the span of `L` this is P01 Lemma A.2 (a). -/
theorem rhoCoset_le_rhoSet (h : IsDiscreteLattice L) (hs : 0 < s) (c : F) :
    rhoCoset s L c ≤ gaussianMass s (L : Set F) := by
  rw [rhoCoset_eq_mul_proj]
  exact (mul_le_of_le_one_left (rhoCoset_nonneg ..) (gaussianWeight_le_one ..)).trans
      (rhoCoset_le h hs (starProjection_apply_mem ..))

/-- The mass of a coset at a larger width. -/
theorem rhoCoset_mul_le (h : IsDiscreteLattice L) (hs : 0 < s) (ha : 1 ≤ a) (c : F) :
    rhoCoset (a * s) L c ≤ a ^ latticeRank L * gaussianMass s (L : Set F) :=
  (rhoCoset_le_rhoSet h (by positivity) c).trans (rhoSet_mul_le h hs ha).2

/-- Cosets with the same component orthogonal to `L` have nearly the same mass. -/
theorem nearConst_rhoCoset_of_mem (h : IsDiscreteLattice L) (hs : 0 < s) (le : flatness L s ≤ ε) {ι : Type*} {u : ι → F}
    (u₀ : F) (hu : ∀ i, u i - u₀ ∈ linearSpan L) : NearConst ε fun i => rhoCoset s L (u i) := by
  refine ⟨s ^ latticeRank L / covolume L * gaussianWeight s ((linearSpan L)ᗮ.starProjection u₀), by
    positivity [h.covol_pos], fun i => ?_⟩
  have same : (linearSpan L)ᗮ.starProjection (u i) = (linearSpan L)ᗮ.starProjection u₀ := by
    rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_orthogonal_apply_eq_zero (hu i)]
  obtain ⟨lower, upper⟩ := rhoCoset_mem_Icc h hs le ((linearSpan L).starProjection_apply_mem (u i))
  simp only [rhoCoset_eq_mul_proj s (u i), same, mul_comm (gaussianWeight ..), ← mul_assoc]
  constructor <;> gcongr

theorem nearConst_rhoCoset (h : IsDiscreteLattice L) (full : linearSpan L = ⊤) (hs : 0 < s) (le : flatness L s ≤ ε) :
    NearConst ε (rhoCoset s L) :=
  nearConst_rhoCoset_of_mem h hs le 0 fun _ => full ▸ trivial

theorem gaussianMass_div_rhoCoset_le (h : IsDiscreteLattice L) (hs : 0 < s) (le : flatness L s ≤ ε) (h1 : ε < 1)
    (hc : c ∈ linearSpan L) :
    gaussianMass s (L : Set F) / rhoCoset s L c ≤ (1 + ε) / (1 - ε) := by
  simpa using (nearConst_rhoCoset_of_mem h hs le (u := fun v : linearSpan L => v) 0 (by simp)).div_le h1 0 ⟨c, hc⟩

/-- `ρ(c) ρ(L) ≤ ρ(L + c)`, by pairing `y` with `-y`. -/
theorem gaussianWeight_mul_gaussianMass_le (h : IsDiscreteLattice L) (hs : 0 < s) (c : F) :
    gaussianWeight s c * gaussianMass s (L : Set F) ≤ rhoCoset s L c := by
  have S := summable_rho h hs c
  have pair (y : L) :
      2 * (gaussianWeight s c * gaussianWeight s (y : F)) ≤ gaussianWeight s (y + c) + gaussianWeight s (-y + c) := by
    simpa only [add_comm c, neg_add_eq_sub] using two_mul_gaussianWeight_mul_gaussianWeight_le s c y
  have := hasSum_le pair (((summable_gaussianWeight_subset h hs subset_rfl).hasSum.mul_left _).mul_left 2)
    (S.hasSum.add ((Equiv.neg L).hasSum_iff.2 S.hasSum :))
  exact le_of_mul_le_mul_left (this.trans_eq (two_mul _).symm) two_pos

/-- P02 Fact 2.3 (d)(i). `‖A‖ ≤ μ` on the span `V`; the adjoint `A^*` is `π_V ∘ Aᵀ`. -/
theorem adjoint_dual (h : IsDiscreteLattice L) (hs : 0 < s) (hμ : 0 < μ) {A : F →ₗ[ℝ] F'}
    (hA : ∀ x ∈ linearSpan L, ‖A x‖ ≤ μ * ‖x‖) {Λ : Submodule ℤ F'} (h' : IsDiscreteLattice Λ)
    (le : linearImage A L ≤ Λ) (le' : ∀ y ∈ Λ, y ∈ linearSpan (linearImage A L)) :
    let A' : F' →ₗ[ℝ] F := ((linearSpan L).starProjection : F →ₗ[ℝ] F) ∘ₗ LinearMap.adjoint A
    linearImage A' (dual Λ) ≤ dual L ∧ Disjoint (linearSpan Λ) (LinearMap.ker A') ∧
      ∀ W ⊆ (dual Λ : Set F'), gaussianMass (μ * s)⁻¹ W ≤ gaussianMass s⁻¹ (A' '' W) := by
  intro A'
  have mem (w) : A' w ∈ linearSpan L := starProjection_apply_mem ..
  have adj (w) {x} (hx : x ∈ linearSpan L) : ⟪A' w, x⟫_ℝ = ⟪w, A x⟫_ℝ := inner_starProjection_adjoint A hx w
  have into : linearImage A' (dual Λ) ≤ dual L := linearImage_adjoint_dual_le le
  have disjoint : Disjoint (linearSpan Λ) (LinearMap.ker A') := by
    refine disjoint_def.2 fun w hw h0 => ?_
    obtain ⟨v, hv, rfl⟩ := (linearSpan_linearImage A L).le (span_le.2 le' hw)
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← adj _ hv, show A' (A v) = 0 from h0, inner_zero_left]
  have norm_le (w) : ‖A' w‖ ≤ μ * ‖w‖ := by
    have := (real_inner_self_eq_norm_sq _).ge.trans ((adj w (mem w)).le.trans ((real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left (hA _ (mem w)) (norm_nonneg _))))
    rcases (norm_nonneg (A' w)).eq_or_lt with e | e
    · rw [← e]; positivity
    · exact le_of_mul_le_mul_right (by linarith) e
  refine ⟨into, disjoint, fun W hW => ?_⟩
  have inj : Set.InjOn A' W := LinearMap.injOn_of_disjoint_ker (fun w hw => (hW hw).1) disjoint
  have sm := summable_gaussianWeight_subset h.isLat_dual (inv_pos.2 hs) (Z := A' '' W)
    (by rintro _ ⟨w, hw, rfl⟩; exact into ⟨w, hW hw, rfl⟩)
  rw [gaussianMass, gaussianMass, tsum_image _ inj]
  refine (summable_gaussianWeight_subset h'.isLat_dual (by positivity) hW).tsum_le_tsum (fun w => ?_)
    (((Equiv.Set.imageOfInjOn _ _ inj).summable_iff.2 sm).congr fun _ => rfl)
  rw [gaussianWeight_inv, gaussianWeight_inv, neg_mul, neg_mul, mul_comm μ, mul_assoc]
  gcongr
  exact norm_le _

/-- P02 Fact 2.3 (d)(ii), for any lattice in place of `Λ^*`. -/
theorem gaussianMass_diff_le_rpow (h : IsDiscreteLattice L) (hs : 0 < s) (hμ : 1 ≤ μ) :
    gaussianMass (μ * s)⁻¹ ((L : Set F) \ {0}) ≤ gaussianMass s⁻¹ ((L : Set F) \ {0}) ^ (μ ^ 2) := by
  refine le_trans (le_of_eq (tsum_congr fun y => ?_)) (Real.tsum_rpow_le (fun _ => (gaussianWeight_pos ..).le)
    (summable_gaussianWeight_subset h (inv_pos.2 hs) Set.sdiff_subset) (one_le_pow₀ hμ))
  rw [gaussianWeight_inv, gaussianWeight_inv, ← exp_mul]
  congr 1
  ring

/-- For vectors of norm at least `l`, passing from the width `s'` to a smaller width `s` multiplies every term by at
most `exp (-π l² (s⁻² - s'⁻²))`. -/
theorem gaussianMass_le_exp_mul (h : IsDiscreteLattice L) (hs : 0 < s) (le : s ≤ s') {Z : Set F} (hZ : Z ⊆ L) {l : ℝ}
    (hl : 0 ≤ l) (long : ∀ y ∈ Z, l ≤ ‖y‖) :
    gaussianMass s Z ≤ exp (-π * (l ^ 2 / s ^ 2 - l ^ 2 / s' ^ 2)) * gaussianMass s' Z := by
  rw [gaussianMass, gaussianMass, ← tsum_mul_left]
  refine (summable_gaussianWeight_subset h hs hZ).tsum_le_tsum (fun y => ?_)
    ((summable_gaussianWeight_subset h (hs.trans_le le) hZ).mul_left _)
  have gain : l ^ 2 * ((s ^ 2)⁻¹ - (s' ^ 2)⁻¹) ≤ ‖(y : F)‖ ^ 2 * ((s ^ 2)⁻¹ - (s' ^ 2)⁻¹) := by
    gcongr
    exacts [sub_nonneg.2 (by gcongr), long y y.2]
  rw [gaussianWeight, gaussianWeight, ← exp_add, exp_le_exp]
  simp only [div_eq_mul_inv]
  linarith [mul_le_mul_of_nonneg_left gain pi_pos.le]

end QL

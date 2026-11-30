/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Smoothing.Subspace
import QL.Lattice.Smoothing.Moment
import QL.Num.Special.Exp
import QL.Lattice.Smoothing.Closure
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.Integration
import QLStatement.Base.Routines.Lists
public import QLStatement.Base.Lattice.Basic
public import QL.Prob.Pmf.TwoSteps
import QL.Lattice.Gauss.Law.Image
import QL.Lattice.Euclid.Flag.Basic
import QL.Prob.Pmf.Indep

/-! # [MP13] Theorem 3.3 and the first item of Lemma 3.6: integer combinations of discrete Gaussians -/

public section

namespace QL.MP13

open P02 Euclid Real MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Pointwise

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Λ : Submodule ℤ F} {ε b : ℝ} {m : ℕ}
  {z : Fin m → ℤ} {s : Fin m → ℝ} {c : Fin m → F}

/-- The law of `∑ z_i y_i` for independent `y_i ∼ D_(Λ + c_i, s_i)`. -/
@[expose] noncomputable def sumLaw (Λ : Submodule ℤ F) (z : Fin m → ℤ) (s : Fin m → ℝ) (c : Fin m → F) : PMF F :=
  (PMF.pi fun i => cosetLaw Λ (s i) (c i)).map fun y => ∑ i, z i • y i

/-! ## The map `Z` and the lattice `L` of the proof of Theorem 3.3 -/

/-- The vector `zᵀ S`. The map `Z = (zᵀ S) ⊗ I` is `evalAt · (weights z s)`, and `Zᵀ` is `tmul · (weights z s)`. -/
private def weights (z : Fin m → ℤ) (s : Fin m → ℝ) : Vec (Fin m) := WithLp.toLp 2 fun i => z i * s i

/-- The vector `(S')⁻¹ (x_1, …, x_m)`. -/
private noncomputable def unscale (s : Fin m → ℝ) (x : Fin m → F) : Tens F (Fin m) :=
  WithLp.toLp 2 fun i => (s i)⁻¹ • x i

/-- `L = Λ' ∩ ker Z` -/
private def kerLat (Λ : Submodule ℤ F) (z : Fin m → ℤ) (s : Fin m → ℝ) : Submodule ℤ (Tens F (Fin m)) where
  carrier := {X | (∀ i, s i • X i ∈ Λ) ∧ evalAt X (weights z s) = 0}
  add_mem' h h' := ⟨fun i => by simpa using Λ.add_mem (h.1 i) (h'.1 i), by rw [LinearMap.map_add₂, h.2, h'.2, add_zero]⟩
  zero_mem' := by simp
  smul_mem' a X h := ⟨fun i => by simpa only [PiLp.smul_apply, smul_comm (s i)] using Λ.smul_mem a (h.1 i),
    by rw [map_zsmul, LinearMap.smul_apply, h.2, smul_zero]⟩

private theorem norm_weights : ‖weights z s‖ = √(∑ i, (z i * s i) ^ 2) := by
  simp only [EuclideanSpace.norm_eq, weights, Real.norm_eq_abs, sq_abs]

private theorem app_weights (X : Tens F (Fin m)) : evalAt X (weights z s) = ∑ i, z i • s i • X i := by
  simp only [evalAt_apply, weights, mul_smul, Int.cast_smul_eq_zsmul]

private theorem gaussianWeight_unscale (x : Fin m → F) :
    gaussianWeight 1 (unscale s x) = ∏ i, gaussianWeight (s i) (x i) := by
  simp only [gaussianWeight, unscale, ← exp_sum, PiLp.norm_sq_eq_of_L2, norm_smul, mul_pow, norm_eq_abs, sq_abs,
    ← Finset.mul_sum]
  simp [div_eq_inv_mul]

/-- The support `Y`. -/
private theorem mem_gcd_smul {y : F} :
    y ∈ ((Finset.univ.gcd z : ℤ) : ℝ) • Λ ↔ ∃ v : Fin m → F, (∀ i, v i ∈ Λ) ∧ ∑ i, z i • v i = y := by
  simp only [mem_smul, Int.cast_smul_eq_zsmul]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨g, bezout⟩ := Finset.gcd_eq_sum_mul Finset.univ z
    exact ⟨fun i => g i • x, fun i => Λ.smul_mem _ hx, by simp only [smul_smul, ← Finset.sum_smul, ← bezout]⟩
  · rintro ⟨v, hv, rfl⟩
    choose a ha using fun i => Finset.gcd_dvd (f := z) (Finset.mem_univ i)
    refine ⟨∑ i, a i • v i, sum_mem fun i _ => Λ.smul_mem _ (hv i), ?_⟩
    simp only [Finset.smul_sum, smul_smul, ← ha]

section FullRank
variable {z : Fin (m + 1) → ℤ} {s : Fin (m + 1) → ℝ} {i : Fin (m + 1)}

/-- The vector `z_i e_j - z_j e_i` of the lattice `Z = ℤ^m ∩ ker zᵀ`, for `j ≠ i`. -/
private def kerInt (z : Fin (m + 1) → ℤ) (i : Fin (m + 1)) (j : Fin m) : Fin (m + 1) → ℤ :=
  Pi.single (i.succAbove j) (z i) - Pi.single i (z (i.succAbove j))

/-- Its image in `S⁻¹ Z`. -/
private noncomputable def kerVec (z : Fin (m + 1) → ℤ) (s : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (j : Fin m) :
    Vec (Fin (m + 1)) := WithLp.toLp 2 fun l => kerInt z i j l / s l

private theorem kerVec_self (j) : kerVec z s i j i = -(z (i.succAbove j) / s i) := by
  simp [kerVec, kerInt, neg_div]

private theorem kerVec_succAbove (j l) :
    kerVec z s i j (i.succAbove l) = if l = j then z i / s (i.succAbove l) else 0 := by
  simp [kerVec, kerInt, Pi.single_apply, ite_div]

private theorem norm_kerVec_le {η : ℝ} (hη : 0 < η) (hb : ∀ l, |(z l : ℝ)| ≤ b) (hs : ∀ l, √2 * b * η ≤ s l)
    (pos : ∀ l, 0 < s l) (j) : ‖kerVec z s i j‖ ≤ η⁻¹ := by
  have entry (k l) : ((z k : ℝ) / s l) ^ 2 ≤ η⁻¹ ^ 2 / 2 := by
    rw [div_pow, inv_pow, div_le_div_iff₀ (pow_pos (pos l) 2) two_pos, le_inv_mul_iff₀ (by positivity)]
    calc η ^ 2 * (z k ^ 2 * 2) = (√2 * |(z k : ℝ)| * η) ^ 2 := by
          rw [mul_pow, mul_pow, sq_sqrt zero_le_two, sq_abs]; ring
      _ ≤ (√2 * b * η) ^ 2 := by gcongr; exact hb k
      _ ≤ s l ^ 2 := by gcongr; exacts [by positivity [(abs_nonneg _).trans (hb k)], hs l]
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖kerVec z s i j‖ ^ 2 = (z (i.succAbove j) / s i) ^ 2 + (z i / s (i.succAbove j)) ^ 2 := by
        simp [EuclideanSpace.real_norm_sq_eq, i.sum_univ_succAbove, kerVec_self, kerVec_succAbove]
    _ ≤ η⁻¹ ^ 2 := by linarith [entry i (i.succAbove j), entry (i.succAbove j) i]

variable (pos : ∀ l, 0 < s l)
include pos

/-- `(S⁻¹ Z) ⊗ Λ` is a sublattice of `L`. -/
private theorem latTensor_le_kerLat : latTensor Λ (spannedLattice (kerVec z s i)) ≤ kerLat Λ z s := by
  conv_lhs => rw [← Λ.span_eq, spannedLattice, latTensor, tensorBy_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨v, hv, _, ⟨j, rfl⟩, rfl⟩
  refine ⟨fun l => ?_, ?_⟩
  · simpa [kerVec, smul_smul, mul_div_cancel₀ _ (pos l).ne', Int.cast_smul_eq_zsmul] using Λ.smul_mem _ hv
  · have orth : ⟪kerVec z s i j, weights z s⟫_ℝ = 0 := by
      simp [PiLp.inner_apply, i.sum_univ_succAbove, kerVec_self, kerVec_succAbove, weights, mul_assoc,
        mul_div_cancel₀ _ (pos _).ne', mul_comm (z i : ℝ)]
    rw [evalAt_tmul, orth, zero_smul]

variable (hi : z i ≠ 0)
include hi

private theorem linearIndependent_kerVec : LinearIndependent ℝ (kerVec z s i) :=
  Fintype.linearIndependent_iff.2 fun g hg j => by
    simpa [Finset.sum_apply, kerVec_succAbove, (pos _).ne', hi] using congrArg (· (i.succAbove j)) hg

/-- The sublattice spans the kernel of `Z`. -/
private theorem mem_sp_latTensor {X : Tens F (Fin (m + 1))} (hX : ∀ l, X l ∈ linearSpan Λ)
    (ker : evalAt X (weights z s) = 0) :
    X ∈ linearSpan (latTensor Λ (spannedLattice (kerVec z s i))) := by
  have z_ne : (z i : ℝ) ≠ 0 := mod_cast hi
  have s_ne (l) : s l ≠ 0 := (pos l).ne'
  suffices expand : X = ∑ j, tmul ((s (i.succAbove j) / z i) • X (i.succAbove j)) (kerVec z s i j) by
    rw [expand]
    exact sum_mem fun j _ => mem_linearSpan_tensorBy (Submodule.smul_mem _ _ (hX _))
      (Submodule.subset_span (mem_spannedLattice_self _ j))
  ext l : 1
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  induction l using i.succAboveCases with
  | x =>
    rw [evalAt_apply, i.sum_univ_succAbove, add_eq_zero_iff_eq_neg] at ker
    refine smul_right_injective F (mul_ne_zero z_ne (s_ne i)) (ker.trans ?_)
    simp only [Finset.smul_sum, ← Finset.sum_neg_distrib, tmul_apply, kerVec_self, smul_smul, ← neg_smul, weights]
    exact Finset.sum_congr rfl fun j _ => congrArg (· • _) (by field_simp [s_ne])
  | p l => simp [kerVec_succAbove, smul_smul, s_ne, hi]

end FullRank

/-- `L` spans the kernel of `Z`. -/
private theorem mem_sp_kerLat (hz : z ≠ 0) (pos : ∀ i, 0 < s i) {X : Tens F (Fin m)} (hX : ∀ i, X i ∈ linearSpan Λ)
    (ker : evalAt X (weights z s) = 0) : X ∈ linearSpan (kerLat Λ z s) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 i.pos
  exact Submodule.span_mono (latTensor_le_kerLat pos) (mem_sp_latTensor pos hi hX ker)

/-- `ρ(L + x') = ρ(x' - x) ρ(L + x)` and `ρ(x' - x) = ρ_s(ȳ)`, where `x' - x = Zᵀ Z x' / s²` and `ȳ = Z x'`. -/
private theorem rhoCoset_eq_mul {ζ : Vec (Fin m)} (hζ : ζ ≠ 0) {L : Submodule ℤ (Tens F (Fin m))}
    (hL : ∀ U ∈ L, evalAt U ζ = 0) {W : Submodule ℝ F} {X : Tens F (Fin m)} (hX : X ∈ subTensor W (Fin m)) :
    ∃ X₀ ∈ subTensor W (Fin m),
      evalAt X₀ ζ = 0 ∧ rhoCoset 1 L X = gaussianWeight ‖ζ‖ (evalAt X ζ) * rhoCoset 1 L X₀ := by
  have norm_ne : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.2 hζ
  let N : Tens F (Fin m) := tmul ((‖ζ‖ ^ 2)⁻¹ • evalAt X ζ) ζ
  have ker : evalAt (X - N) ζ = 0 := by
    rw [map_sub, LinearMap.sub_apply, evalAt_tmul, real_inner_self_eq_norm_sq, smul_inv_smul₀ (by positivity), sub_self]
  have orth (U) (hU : evalAt U ζ = 0) : ⟪N, U⟫_ℝ = 0 := by rw [inner_tmul_left, hU, inner_zero_right]
  have rho_eq : gaussianWeight 1 N = gaussianWeight ‖ζ‖ (evalAt X ζ) := by
    rw [gaussianWeight, gaussianWeight, norm_tmul, norm_smul, norm_inv, norm_pow, norm_norm]
    congr 2
    field_simp
  refine ⟨X - N, sub_mem hX (tmul_mem_subTensor (W.smul_mem _ (evalAt_mem hX ζ)) ζ), ker, ?_⟩
  rw [rhoCoset, rhoCoset, ← tsum_mul_left, ← rho_eq]
  refine tsum_congr fun U => ?_
  rw [← gaussianWeight_add_of_inner_eq_zero (orth _ (by rw [LinearMap.map_add₂, hL U U.2, ker, add_zero])),
    ← add_sub_assoc, add_sub_cancel]

variable [FiniteDimensional ℝ F]

open Classical in
theorem real_dgauss (h : IsDiscreteLattice Λ) {s : ℝ} (hs : 0 < s) (c x : F) :
    (cosetLaw Λ s c).real x = if x - c ∈ Λ then gaussianWeight s x / rhoCoset s Λ c else 0 := by
  split_ifs with hx
  · exact real_cosetLaw h hs hx
  · exact PMF.real_eq_zero (mt (mem_support_cosetLaw h hs).1 hx)

/-- `L` is a lattice of rank at most `m rk Λ`, as it lies in `Λ' = (S⁻¹ ℤ^m) ⊗ Λ`. -/
private theorem isLat_kerLat (h : IsDiscreteLattice Λ) (pos : ∀ i, 0 < s i) :
    IsDiscreteLattice (kerLat Λ z s) ∧ latticeRank (kerLat Λ z s) ≤ latticeRank Λ * m := by
  let p (i : Fin m) : Vec (Fin m) := EuclideanSpace.single i (s i)⁻¹
  have indep : LinearIndependent ℝ p := Fintype.linearIndependent_iff.2 fun g hg i => by
    simpa [p, Finset.sum_apply, Pi.single_apply, (pos i).ne'] using congrArg (· i) hg
  obtain ⟨isLat, rk_eq, -⟩ := isLat_latTensor h (P := spannedLattice p) (isLat_span indep)
  have le : kerLat Λ z s ≤ latTensor Λ (spannedLattice p) := fun X hX => by
    have expand : X = ∑ i, tmul (s i • X i) (p i) := by
      ext j
      simp [p, Finset.sum_apply, smul_smul, (pos j).ne', ite_smul]
    exact expand ▸ sum_mem fun i _ => Submodule.subset_span ⟨_, hX.1 i, _, mem_spannedLattice_self p i, rfl⟩
  exact ⟨isLat.mono le,
    (isLat.rk_mono le).trans_eq (by rw [rk_eq, spannedLattice, (isBasis_spannedLattice indep).latticeRank_eq])⟩

/-- `η(L) ≤ 1` -/
private theorem smooth_kerLat (h : IsDiscreteLattice Λ) (h0 : Λ ≠ ⊥) (hε : 0 < ε) (hz : z ≠ 0)
    (hb : ∀ i, |(z i : ℝ)| ≤ b) (hs : ∀ i, √2 * b * smoothingParameter ε Λ ≤ s i) (pos : ∀ i, 0 < s i) :
    IsSmooth ε 1 (kerLat Λ z s) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 i.pos
  have hη : 0 < smoothingParameter ε Λ := eta_pos h h0 hε
  have indep : LinearIndependent ℝ (kerVec z s i) := linearIndependent_kerVec pos hi
  have sublattice :
      IsSmooth ε ((smoothingParameter ε Λ)⁻¹ * smoothingParameter ε Λ) (latTensor Λ (spannedLattice (kerVec z s i))) :=
    (isSmooth_of_smoothing_le hε h h0 le_rfl).tensor hε hη (inv_pos.2 hη) h ⟨indep, rfl⟩
      (maxGramSchmidtNorm_le_of_norm_le (by positivity) (norm_kerVec_le hη hb hs pos))
  rw [inv_mul_cancel₀ hη.ne'] at sublattice
  rw [← one_mul (1 : ℝ)]
  refine sublattice.of_img hε one_pos one_pos (isLat_latTensor h (isLat_span indep)).1 (A := .id) (by simp)
    (isLat_kerLat h pos).1 ((Submodule.map_id _).trans_le (latTensor_le_kerLat pos)) fun X hX => ?_
  rw [linearSpan_linearImage, Submodule.map_id]
  refine mem_sp_latTensor pos hi (fun l => ?_) hX.2
  exact ((linearSpan Λ).smul_mem_iff (pos l).ne').1 (Submodule.subset_span (hX.1 l))

omit [FiniteDimensional ℝ F] in
/-- The tuples with the same image `ȳ` form a coset `L + x'`. -/
private theorem fibers (pos : ∀ i, 0 < s i) : Fibers (fun y : Fin m → Λ => unscale s fun i => y i + c i)
    (fun y => ∑ i, z i • (y i + c i)) (kerLat Λ z s) := by
  have s_ne (i) : s i ≠ 0 := (pos i).ne'
  refine ⟨fun x y e => funext fun i => Subtype.ext ?_, fun x y => ?_, fun x X hX => ?_⟩
  · simpa [unscale, s_ne] using congrArg (· i) e
  · rw [← sub_eq_zero]
    refine .trans ?_ (and_iff_right fun i => by simpa [unscale, s_ne, ← smul_sub] using sub_mem (x i).2 (y i).2).symm
    simp [app_weights, unscale, s_ne, Finset.sum_add_distrib]
  · exact ⟨fun i => ⟨_, hX.1 i⟩ + x i, PiLp.ext fun i => by simp [unscale, s_ne, add_assoc]⟩

/-! ## Theorem 3.3 -/

private theorem pos_of_le_width (h : IsDiscreteLattice Λ) (h0 : Λ ≠ ⊥) (hε : 0 < ε) (hz : z ≠ 0)
    (hb : ∀ i, |(z i : ℝ)| ≤ b) (hs : ∀ i, √2 * b * smoothingParameter ε Λ ≤ s i) :
    (∀ i, 0 < s i) ∧ 0 < ‖weights z s‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  have b_pos : 0 < b := (abs_pos.2 (mod_cast hi)).trans_le (hb i)
  have pos (j) : 0 < s j := lt_of_lt_of_le (by positivity [eta_pos h h0 hε]) (hs j)
  exact ⟨pos, norm_pos_iff.2 fun e => mul_ne_zero (Int.cast_ne_zero.2 hi) (pos i).ne' (congrArg (· i) e)⟩

/-- [MP13] Theorem 3.3, with an explicit bound for the statistical distance. -/
theorem convolution (h : IsDiscreteLattice Λ) (h0 : Λ ≠ ⊥) (hε : 0 < ε) (hz : z ≠ 0) (hb : ∀ i, |(z i : ℝ)| ≤ b)
    (hc : ∀ i, c i ∈ linearSpan Λ) (hs : ∀ i, √2 * b * smoothingParameter ε Λ ≤ s i) :
    (sumLaw Λ z s c).totalVariation (cosetLaw (((Finset.univ.gcd z : ℤ) : ℝ) • Λ) √(∑ i, (z i * s i) ^ 2)
      (∑ i, z i • c i)) ≤
      4 * latticeRank Λ * m * ε := by
  rcases le_or_gt 1 (4 * latticeRank Λ * m * ε) with big | small
  · exact (PMF.tv_le_one ..).trans big
  obtain ⟨pos, width_pos⟩ := pos_of_le_width h h0 hε hz hb hs
  obtain ⟨hL, rk_le⟩ := isLat_kerLat (z := z) h pos
  have smooth : flatness (kerLat Λ z s) 1 ≤ 2 * (latticeRank Λ * m * ε) :=
    calc _ ≤ (1 + ε) ^ latticeRank (kerLat Λ z s) - 1 := by
          simpa [flatness] using (smooth_kerLat h h0 hε hz hb hs pos).gaussianMass_dual_le one_pos hL
      _ ≤ (1 + ε) ^ (latticeRank Λ * m) - 1 := by gcongr; linarith
      _ ≤ _ := mod_cast one_add_pow_sub_one_le (n := latticeRank Λ * m) hε.le (by push_cast; nlinarith)
  rw [← norm_weights]
  set Y : Submodule ℤ F := ((Finset.univ.gcd z : ℤ) : ℝ) • Λ
  have hY : IsDiscreteLattice Y := h.smul _
  have image (y : Fin m → Λ) : evalAt (unscale s fun i => y i + c i) (weights z s) = ∑ i, z i • (y i + c i) := by
    simp [app_weights, unscale, (pos _).ne']
  have in_coset (y : Fin m → Λ) : ∑ i, z i • (y i + c i) - ∑ i, z i • c i ∈ Y :=
    mem_gcd_smul.2 ⟨fun i => y i, fun i => (y i).2, by simp [Finset.sum_add_distrib]⟩
  choose X hX ker split using fun y : Fin m → Λ => rhoCoset_eq_mul (norm_pos_iff.1 width_pos) (L := kerLat Λ z s)
    (fun _ hU => hU.2) (W := linearSpan Λ) (X := unscale s fun i => y i + c i) <| mem_subTensor.2 fun i =>
      Submodule.smul_mem _ _ (add_mem (Submodule.subset_span (y i).2) (hc i))
  have tuples : Proportional 1 (PMF.pi fun i => latticeGaussian Λ (s i) (-c i))
      fun y => .ofReal (gaussianWeight 1 (unscale s fun i => y i + c i)) :=
    .of_real_eq (inv_pos.2 (Finset.univ.prod_pos fun i _ => rhoCoset_pos h (pos i) (c i))) fun y => by
      simp [PMF.real_pi, latticeGaussian_real h (pos _), gaussianWeight_unscale, div_eq_inv_mul,
        Finset.prod_mul_distrib]
  have flat := nearConst_rhoCoset_of_mem hL one_pos smooth 0 fun y => by
    simpa using mem_sp_kerLat hz pos (mem_subTensor.1 (hX y)) (ker y)
  have target : Proportional 1 (fun y : Fin m → Λ => cosetLaw Y ‖weights z s‖ (∑ i, z i • c i) (∑ i, z i • (y i + c i)))
      fun y => .ofReal (gaussianWeight ‖weights z s‖ (∑ i, z i • (y i + c i))) :=
    (Proportional.ofReal_of_eq (inv_pos.2 (rhoCoset_pos hY width_pos _)) fun y =>
      (real_cosetLaw hY width_pos (in_coset y)).trans (div_eq_inv_mul ..)).congr
      (fun _ => (PMF.ofReal_real _ _).symm) fun _ => rfl
  have cosets : Proportional (nearRatio _)
      (fun y : Fin m → Λ => ∑' U : kerLat Λ z s, .ofReal (gaussianWeight 1 (U + unscale s fun i => y i + c i)))
      fun y => .ofReal (gaussianWeight ‖weights z s‖ (∑ i, z i • (y i + c i))) :=
    (flat.proportional.mul_left _).congr (fun y => by
      rw [← ofReal_rhoCoset hL one_pos, split, image, ENNReal.ofReal_mul (gaussianWeight_pos ..).le]) fun _ =>
        (mul_one _).symm
  -- `Pr[y = ȳ] = ρ(L + x') / ρ(Λ' + c')`
  have near := (fibers pos).proportional_map (w := fun X => .ofReal (gaussianWeight 1 X)) tuples
    (cosets.trans_one target.symm) fun y out => by
    refine (PMF.apply_eq_zero_iff ..).2 fun possible => out ?_
    obtain ⟨v, hv, sum_eq⟩ := mem_gcd_smul.1 ((mem_support_cosetLaw hY width_pos).1 possible)
    exact ⟨fun i => ⟨v i, hv i⟩, by simp [Finset.sum_add_distrib, sum_eq]⟩
  simp only [sumLaw, cosetLaw_eq Λ, ← PMF.map_pi, PMF.map_comp]
  exact ((one_mul (nearRatio _) ▸ near).tv_le_two_mul (by positivity)).trans_eq (by ring)

/-- [MP13] Theorem 3.3, «in particular»: `gcd(z) = 1` and `∑ z_i c_i ∈ Λ`. -/
theorem convolution_of_gcd_eq_one (h : IsDiscreteLattice Λ) (h0 : Λ ≠ ⊥) (hε : 0 < ε) (hz : Finset.univ.gcd z = 1)
    (hb : ∀ i, |(z i : ℝ)| ≤ b) (hc : ∀ i, c i ∈ linearSpan Λ) (mem : ∑ i, z i • c i ∈ Λ)
    (hs : ∀ i, √2 * b * smoothingParameter ε Λ ≤ s i) :
    (sumLaw Λ z s c).totalVariation (cosetLaw Λ √(∑ i, (z i * s i) ^ 2) 0) ≤ 4 * latticeRank Λ * m * ε := by
  have z_ne : z ≠ 0 := fun e => by simp [e, Finset.gcd_eq_zero_iff.2] at hz
  have width_pos : 0 < √(∑ i, (z i * s i) ^ 2) := norm_weights ▸ (pos_of_le_width h h0 hε z_ne hb hs).2
  simpa only [hz, Int.cast_one, one_smul, cosetLaw_congr h width_pos (c' := 0) (by rwa [sub_zero])] using
    convolution h h0 hε z_ne hb hc hs

/-! ## Lemma 3.6, first item -/

/-- The second moment of a combination of independent vectors, as in [MR07] Lemma 2.11. -/
private theorem ex_normSq_sum_le {μ : Fin m → PMF F} {l δ : ℝ} (finite : ∀ i, (μ i).HasEx (‖·‖ ^ 2))
    (square : ∀ i, (μ i).expectation (‖·‖ ^ 2) ≤ l) (mean : ∀ i, ‖∑' x, (μ i).real x • x‖ ≤ δ) :
    ((PMF.pi μ).HasEx fun y => ‖∑ i, z i • y i‖ ^ 2) ∧
      ((PMF.pi μ).expectation fun y => ‖∑ i, z i • y i‖ ^ 2) ≤ (∑ i, (z i : ℝ) ^ 2) * (l + m * δ ^ 2) := by
  borelize F
  let P := Measure.pi fun i => (μ i).toMeasure
  have eval (i) : MeasurePreserving (fun y : Fin m → F => y i) P (μ i).toMeasure := measurePreserving_eval _ i
  have memLp (i) : MemLp (fun y : Fin m → F => y i) 2 P :=
    ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2
      ((μ i).integrable_iff_summable.2 (finite i))).comp_measurePreserving (eval i)
  have integrable (i j) : Integrable (fun y : Fin m → F => z i * z j * ⟪y i, y j⟫_ℝ) P :=
    (((memLp i).norm.integrable_mul (memLp j).norm).mono' (by fun_prop)
      (.of_forall fun y => norm_inner_le_norm ..)).const_mul _
  have expand (y : Fin m → F) : ‖∑ i, z i • y i‖ ^ 2 = ∑ i, ∑ j, z i * z j * ⟪y i, y j⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, real_inner_smul_right, mul_assoc,
      mul_left_comm]
  have term (i j) : ∫ y, z i * z j * ⟪y i, y j⟫_ℝ ∂P ≤
      (if i = j then (z i : ℝ) ^ 2 * l else 0) + |(z i : ℝ)| * |(z j : ℝ)| * δ ^ 2 := by
    rw [integral_const_mul]
    split_ifs with e
    · subst e
      simp only [real_inner_self_eq_norm_sq, ← sq]
      rw [integral_comp_eval (f := (‖·‖ ^ 2)) (by fun_prop), PMF.integral_eq_ex]
      exact le_add_of_le_of_nonneg (by gcongr; exact square i) (by positivity)
    · have mean_eq (k) : ∫ y, y k ∂P = ∑' x, (μ k).real x • x :=
        integral_eval.trans ((μ k).integral_toMeasure fun x => x)
      have indep : ∫ y, ⟪y i, y j⟫_ℝ ∂P = ⟪∫ y, y i ∂P, ∫ y, y j ∂P⟫_ℝ :=
        ((iIndepFun_pi fun _ => aemeasurable_id).indepFun e).integral_bilin
          ((memLp i).integrable one_le_two) ((memLp j).integrable one_le_two) (innerSL ℝ)
      rw [indep, mean_eq, mean_eq, zero_add, sq]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      gcongr
      exact (abs_real_inner_le_norm ..).trans
        (mul_le_mul (mean i) (mean j) (norm_nonneg _) ((norm_nonneg _).trans (mean i)))
  rw [PMF.HasEx, ← PMF.integrable_iff_summable, ← PMF.integral_eq_ex, PMF.toMeasure_pi]
  simp only [expand]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable i j, ?_⟩
  have cauchy : (∑ i, |(z i : ℝ)|) ^ 2 ≤ m * ∑ i, (z i : ℝ) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |(z i : ℝ)|)
  calc _ = ∑ i, ∑ j, ∫ y, z i * z j * ⟪y i, y j⟫_ℝ ∂P := by
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable i j]
        exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => integrable i j
    _ ≤ ∑ i, ∑ j, ((if i = j then (z i : ℝ) ^ 2 * l else 0) + |(z i : ℝ)| * |(z j : ℝ)| * δ ^ 2) := by
        gcongr with i _ j _
        exact term i j
    _ = (∑ i, (z i : ℝ) ^ 2) * l + (∑ i, |(z i : ℝ)|) ^ 2 * δ ^ 2 := by
        rw [sq (∑ _, _), Finset.sum_mul_sum]
        simp [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ (∑ i, (z i : ℝ) ^ 2) * l + (m * ∑ i, (z i : ℝ) ^ 2) * δ ^ 2 := by gcongr
    _ = _ := by ring

/-- Moments as in [MR07] Lemmas 4.2 and 4.3 (there for `s ≥ 2 η`), for `s ≥ √2 η`. -/
private theorem moments (h : IsDiscreteLattice Λ) (h0 : Λ ≠ ⊥) (hε : 0 < ε) (hε' : ε ≤ 1 / 100) {c : F}
    (hc : c ∈ linearSpan Λ) {s : ℝ} (hs : √2 * smoothingParameter ε Λ ≤ s) :
    (cosetLaw Λ s c).expectation (‖·‖ ^ 2) ≤ latticeRank Λ / 2 * s ^ 2 ∧
      ‖∑' x, (cosetLaw Λ s c).real x • x‖ ≤ 0.7 * ε * s := by
  have s_pos : 0 < s := lt_of_lt_of_le (by positivity [eta_pos h h0 hε]) hs
  have hL : IsDiscreteLattice (s⁻¹ • Λ) := h.smul _
  have smooth : flatness (s⁻¹ • Λ) (1 / √2) ≤ ε := by
    rw [flatness_le_iff hL (by positivity) hε, eta_smul (inv_pos.2 s_pos), inv_mul_le_iff₀ s_pos, mul_one_div,
      le_div_iff₀' (by positivity)]
    exact hs
  rw [flatness, one_div_one_div] at smooth
  have mem : s⁻¹ • c ∈ linearSpan (s⁻¹ • Λ) := linearSpan_smul (inv_ne_zero s_pos.ne') Λ ▸ Submodule.smul_mem _ _ hc
  have scaled : cosetLaw Λ s c = (cosetLaw (s⁻¹ • Λ) 1 (s⁻¹ • c)).map (s • ·) := by
    rw [map_smul_cosetLaw hL one_pos s_pos, smul_inv_smul₀ s_pos.ne', smul_inv_smul₀ s_pos.ne', mul_one]
  constructor
  · obtain ⟨-, -, trace⟩ := moments_cosetLaw hL smooth (by linarith) mem 0 0
    have rk_pos : (1 : ℝ) ≤ latticeRank Λ := mod_cast h.one_le_rk_iff.2 h0
    have quarter : latticeRank Λ / (2 * π) ≤ latticeRank Λ / 4 := by gcongr; linarith [pi_gt_three]
    rw [h.rk_smul (inv_ne_zero s_pos.ne')] at trace
    simp only [scaled, PMF.ex_map_eq, norm_smul, mul_pow, PMF.ex_const_mul, norm_eq_abs, sq_abs, mul_comm _ (s ^ 2)]
    gcongr
    linarith [(abs_le.1 trace).2]
  · borelize F
    rw [scaled, ← PMF.integral_toMeasure, ← PMF.toMeasure_map _ _ (by fun_prop),
      integral_map (by fun_prop) (by fun_prop), integral_smul, PMF.integral_toMeasure, norm_smul,
      norm_of_nonneg s_pos.le, mul_comm]
    gcongr
    exact norm_mean_cosetLaw_le hL smooth (by linarith) mem

/-- [MP13] Lemma 3.6, first item: the length ([MR07] Lemmas 2.11 and 4.3). -/
theorem ex_normSq_sumLaw (h : IsDiscreteLattice Λ) (h0 : Λ ≠ ⊥) (hε : 0 < ε) (hε' : ε ≤ 1 / 100) (hm : m * ε ≤ 1)
    (hc : ∀ i, c i ∈ linearSpan Λ) (hs : ∀ i, √2 * smoothingParameter ε Λ ≤ s i) {r : ℝ} (hr : ∀ i, s i ≤ r) :
    (sumLaw Λ z s c).HasEx (‖·‖ ^ 2) ∧ (sumLaw Λ z s c).expectation (‖·‖ ^ 2) ≤
      (∑ i, (z i : ℝ) ^ 2) * latticeRank Λ * r ^ 2 := by
  have pos (i) : 0 < s i := lt_of_lt_of_le (by positivity [eta_pos h h0 hε]) (hs i)
  have rk_pos : (1 : ℝ) ≤ latticeRank Λ := mod_cast h.one_le_rk_iff.2 h0
  obtain ⟨finite, le⟩ :=
    ex_normSq_sum_le (z := z) (μ := fun i => cosetLaw Λ (s i) (c i)) (l := latticeRank Λ / 2 * r ^ 2)
    (δ := 0.7 * ε * r) (fun i => Mild.summable_cosetLaw h (pos i) (by fun_prop) _)
    (fun i => (moments h h0 hε hε' (hc i) (hs i)).1.trans (by gcongr; exacts [(pos i).le, hr i]))
    fun i => (moments h h0 hε hε' (hc i) (hs i)).2.trans (by gcongr; exact hr i)
  rw [sumLaw, PMF.HasEx.map_iff, PMF.ex_map_eq, mul_assoc]
  refine ⟨finite, le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  calc latticeRank Λ / 2 * r ^ 2 + m * (0.7 * ε * r) ^ 2 = (latticeRank Λ / 2 + 0.49 * (m * ε) * ε) * r ^ 2 := by ring
    _ ≤ (latticeRank Λ / 2 + 0.49 * 1 * (1 / 100)) * r ^ 2 := by gcongr
    _ ≤ latticeRank Λ * r ^ 2 := by gcongr; linarith

/-- [MP13] Lemma 3.6, first item: proper subspaces ([Reg09] Lemma 3.15 for cosets). -/
theorem pr_sumLaw_mem (h : IsDiscreteLattice Λ) (hε : 0 < ε) (hε' : ε ≤ 1 / 100) (hz : z ≠ 0)
    (hc : ∀ i, c i ∈ linearSpan Λ) (hs : ∀ i, √2 * smoothingParameter ε Λ ≤ s i) {H : Submodule ℝ F}
    (hH : ¬linearSpan Λ ≤ H) : (sumLaw Λ z s c).prob H ≤ 9 / 10 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  have z_ne : (z i : ℝ) ≠ 0 := mod_cast hi
  have s_pos : 0 < s i := lt_of_lt_of_le (by positivity [eta_pos h (fun e => hH (by simp [e, linearSpan])) hε]) (hs i)
  have root : (1.4 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  have smooth : flatness Λ (s i / √2) ≤ ε :=
    (flatness_le_iff h (by positivity) hε).2 ((le_div_iff₀' (by positivity)).2 (hs i))
  rw [sumLaw, PMF.pr_map]
  refine PMF.pr_pi_le_of_update i fun y => ?_
  let rest : F := ∑ j ∈ Finset.univ \ {i}, z j • y j
  have affine (x) (hx : ∑ j, z j • Function.update y i x j ∈ H) : x - -((z i : ℝ)⁻¹ • rest) ∈ H := by
    simp only [Function.apply_update (fun j (x : F) => z j • x) y i x,
      Finset.sum_update_of_mem (Finset.mem_univ i)] at hx
    rwa [← H.smul_mem_iff z_ne, sub_neg_eq_add, smul_add, smul_inv_smul₀ z_ne, Int.cast_smul_eq_zsmul]
  calc _ ≤ (cosetLaw Λ (s i) (c i)).prob {x | x - -((z i : ℝ)⁻¹ • rest) ∈ H} := PMF.pr_mono _ affine
    _ ≤ (1 + ε) / (1 - ε) / √2 := pr_cosetLaw_affine_le h s_pos (hc i) (by linarith) smooth (by linarith) hH _
    _ ≤ (1 + 1 / 100) / (1 - 1 / 100) / 1.4 := by gcongr
    _ ≤ 9 / 10 := by norm_num

end QL.MP13

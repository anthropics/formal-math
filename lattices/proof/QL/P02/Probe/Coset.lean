/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Probe.Steps
import QL.Lattice.Smoothing.Closure
import QL.P02.Hidden
import QL.P02.Haar.Hom
import QL.P02.Probe.Walk
import QL.Num.Logs.Basic
import QL.Lattice.Gauss.Law.Basic
import QL.Analysis.Matrix.Projector
import QL.Lattice.Euclid.Flag.Basic
public import QL.LinAlg.Euclid.Norm

/-! # Paper 2, Section 14.3: smoothing parameters of tensor products, a coset of matrices -/

public section

namespace QL.P02.Rand

open Euclid Module InnerProductSpace Real Submodule Matrix End MeasureTheory
open scoped Matrix.Norms.L2Operator Pointwise

variable {n : ℕ} {M M'' Y : Submodule ℤ (Vec (Fin n))} {σ e ε s' a μ : ℝ} {U U₀ : RMat n} {x v : Vec (Fin n)}

/-! ## Smoothing parameters of tensor products -/

theorem finite_eligible (n : ℕ) : {H : IMat n | Eligible H}.Finite :=
  (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _).subset fun _ h i j =>
    abs_le.1 (h.query.abs_le i j)

theorem dual_yLat {H : IMat n} (hH : H.det ≠ 0) : dual (yLat H) = (dilation n : ℝ)⁻¹ • latI H := by
  rw [dual_smul (by positivity), (full_latI hH).isLattice.dual_dual]

/-- PAPER. P02 Definition 14.5: the maximum exists, and `η_ε̄(M''; ∅) = 0`. -/
theorem etaOn_spec {E : Set (IMat n)} (hE : ∀ H ∈ E, Eligible H) : etaOn e M'' (∅ : Set (IMat n)) = 0 ∧ (E.Nonempty →
    IsGreatest ((fun H => smoothingParameter e (latTensor M'' ((dilation n : ℝ)⁻¹ • latI H))) '' E)
      (etaOn e M'' E)) := by
  refine ⟨Real.iSup_of_isEmpty _, fun ne => ?_⟩
  set f := fun H : IMat n => smoothingParameter e (latTensor M'' ((dilation n : ℝ)⁻¹ • latI H))
  have finite : (f '' E).Finite := ((finite_eligible n).subset hE).image f
  rw [show etaOn e M'' E = sSup (f '' E) from congrArg sSup (Set.image_eq_range f E).symm]
  exact ⟨(ne.image _).csSup_mem finite, fun _ => le_csSup finite.bddAbove⟩

theorem etaOn_le_iff {E : Set (IMat n)} (hE : ∀ H ∈ E, Eligible H) {x : ℝ} (hx : 0 ≤ x) :
    etaOn e M'' E ≤ x ↔ ∀ H ∈ E, smoothingParameter e (latTensor M'' ((dilation n : ℝ)⁻¹ • latI H)) ≤ x := by
  obtain ⟨empty, greatest⟩ := etaOn_spec (e := e) (M'' := M'') hE
  obtain rfl | ne := E.eq_empty_or_nonempty
  · simpa [empty] using hx
  · rw [isLUB_le_iff (greatest ne).isLUB, mem_upperBounds, Set.forall_mem_image]

theorem one_le_of_ne_bot (hM : IsDiscreteLattice M'') (h0 : M'' ≠ ⊥) : 1 ≤ n :=
  (Nat.one_le_iff_ne_zero.2 (hM.rk_eq_zero_iff.not.2 h0)).trans hM.rk_le_fin

/-- PAPER. P02, sentence after Definition 14.5: the bound for `η_ε̄(M'' ⊗ Y^*)` as a bound for the mass of `𝒩^*`, where
`𝒩 = r⁻¹ σ⁻¹ M'' ⊗ Y^*`. -/
theorem smoothing_le_iff (hn : 1 ≤ n) (hM : IsDiscreteLattice M'') (_h0 : M'' ≠ ⊥) (hY : IsFullRankLattice Y)
    (hσ : 0 < σ) (he : 0 < e) :
    smoothingParameter e (latTensor M'' (dual Y)) ≤ rW n * σ / √2 ↔
      gaussianMass √2 ((dual ((rW n * σ)⁻¹ • latTensor M'' (dual Y)) : Set (MS n)) \ {0}) ≤ e := by
  have tensor := (isLat_latTensor hM hY.dual.isLattice).1
  rw [← flatness_le_iff tensor (by positivity) he, flatness_eq, gaussianMass_dual_inv_smul (by positivity), inv_div]

/-- PAPER. P02 (14.6). -/
theorem smoothing_tensor_le (hM : IsDiscreteLattice M'') (h0 : M'' ≠ ⊥) (hY : IsFullRankLattice Y) (hε : 0 < ε)
    (hs : 0 < s') (hM' : IsSmooth ε s' M'') (_small : (1 + ε) ^ (n ^ 2) - 1 ≤ 10⁻¹ ^ 3) {u : Fin n → Vec (Fin n)}
    (hu : IsFull (dual Y) u) (ha : ∀ i, ‖u i‖ ≤ a) (hμ : 1 ≤ μ) :
    smoothingParameter (((1 + ε) ^ (n ^ 2) - 1) ^ (μ ^ 2)) (latTensor M'' (dual Y)) ≤ μ * a * s' := by
  have hn := one_le_of_ne_bot hM h0
  have pos : 0 < a := (norm_pos_iff.2 (hu.indep.ne_zero ⟨0, hn⟩)).trans_le (ha _)
  obtain ⟨b, basis, short⟩ := exists_isBasis_gramSchmidtVector_le hY.dual.isLattice hu
  have tensor := (isLat_latTensor hM hY.dual.isLattice).1
  have smooth :=
    hM'.tensor hε hs pos hM basis
      (maxGramSchmidtNorm_le pos.le fun i => (short i).trans ((norm_gramSchmidtVector_le u i).trans (ha i)))
  have mass := smooth.rhoSet_scale_le hε (by positivity) tensor (rk_le_sq tensor) hμ le_rfl
  have error : 0 < (1 + ε) ^ (n ^ 2) - 1 := sub_pos.2 (one_lt_pow₀ (by linarith) (by positivity))
  rw [gaussianMass_dual_inv_smul (by positivity)] at mass
  rw [← flatness_le_iff tensor (by positivity) (rpow_pos_of_pos error _), flatness_eq]
  convert mass using 2
  field_simp

/-! ## The coordinates `X = (U - Id)/r` -/

/-- The lattice `𝒩 = r⁻¹ σ⁻¹ M'' ⊗ Y^*`. -/
@[expose] noncomputable def nLat (σ : ℝ) (M'' Y : Submodule ℤ (Vec (Fin n))) : Submodule ℤ (MS n) :=
  (rW n * σ)⁻¹ • latTensor M'' (dual Y)

/-- The points `X` with `‖U - Id‖ ≤ 0.9`. -/
@[expose] def nearX (n : ℕ) : Set (MS n) := {X | ‖toU X - 1‖ ≤ 0.9}

theorem phi_toU (hn : 1 ≤ n) (X : MS n) : phi (toU X) = (rW n)⁻¹ ^ (n ^ 2) * gaussianWeight 1 X := by
  rw [phi, ofMat_toU_sub, ← gaussianWeight_smul (rW_pos hn).ne' 1 X, mul_one]

theorem phi_pos (hn : 1 ≤ n) (U : RMat n) : 0 < phi U :=
  mul_pos (pow_pos (inv_pos.2 (rW_pos hn)) _) (gaussianWeight_pos _ _)

/-- As `U` runs through `𝒦`, the matrix `X` runs through a coset of `𝒩`. -/
theorem sub_mem_nLat (hn : 1 ≤ n) (hσ : 0 < σ) : toX U - toX U₀ ∈ nLat σ M'' Y ↔ U ∈ cosetOf σ M'' Y U₀ := by
  have hr := rW_pos hn
  rw [cosetOf, Set.mem_ofPred_eq, nLat, mem_smul_iff (by positivity), mem_smul_iff (by positivity), inv_inv, inv_inv,
    toX, toX, ← smul_sub, smul_smul, ← ofMat_sub, sub_sub_sub_cancel_right, mul_right_comm,
    mul_inv_cancel₀ hr.ne', one_mul]

theorem opNorm_cMat : ‖(cMat n).mat‖ ≤ 10 * √n := by
  refine (norm_smul (rW n)⁻¹ (1 : RMat n)).le.trans ?_
  rw [inv_rW, norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) l2_opNorm_one_le

theorem lin_mat_transpose_apply (X : MS n) (x : Vec (Fin n)) (j) : lin X.matᵀ x j = ⟪x, X j⟫_ℝ := by
  simp [PiLp.inner_apply, lin_apply, Tens.mat, mulVec, dotProduct]

theorem opNorm_mat_le (X : MS n) : ‖X.mat‖ ≤ ‖X‖ := (l2_opNorm_le_frob _).trans_eq (norm_ofMat _).symm

theorem opNorm_mat_add_le (X Z : MS n) : ‖(X + Z).mat‖ ≤ ‖X.mat‖ + ‖Z.mat‖ := norm_add_le X.mat Z.mat

theorem inner_score (hn : 1 ≤ n) (X : MS n) (x v : Vec (Fin n)) : ⟪lin (score (toU X))ᵀ x, v⟫_ℝ =
    2 * π * ⟪lin X.matᵀ x, lin (X + cMat n).matᵀ v⟫_ℝ - n * ⟪x, v⟫_ℝ := by
  rw [inner_lin, transpose_transpose, score_toU hn, lin, map_sub, map_smul, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, lin_one, lin_mul, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, inner_lin X.matᵀ, transpose_transpose]

theorem inner_score_eq_sum (hn : 1 ≤ n) (X : MS n) (x v : Vec (Fin n)) : ⟪lin (score (toU X))ᵀ x, v⟫_ℝ =
    2 * π * ∑ j, (⟪x, X j⟫_ℝ * ⟪v, (X + cMat n) j⟫_ℝ - ⟪x, v⟫_ℝ / (2 * π)) := by
  rw [inner_score hn, PiLp.inner_apply]
  simp only [lin_mat_transpose_apply, Finset.sum_sub_distrib, RCLike.inner_apply, conj_trivial, mul_comm ⟪x, X _⟫_ℝ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- On `𝒦°` we have `‖Ξ(U)‖ ≤ C n`, by (14.4); read on unit vectors `x`, `v`. -/
theorem abs_inner_score_le (near : ‖U - 1‖ ≤ 0.9) (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) :
    |⟪lin (score U)ᵀ x, v⟫_ℝ| ≤ 1200 * n :=
  (abs_inner_lin_le _ hx hv).trans (by linarith [opNorm_score_le near, n.cast_nonneg (α := ℝ)])

/-! ## The constant component `X_⊥` -/

/-- `X_⊥` -/
@[expose] noncomputable def perp (M'' : Submodule ℤ (Vec (Fin n))) (X : MS n) : MS n :=
  (subTensor (linearSpan M'') (Fin n))ᗮ.starProjection X

theorem perp_apply (X : MS n) (j) : perp M'' X j = (linearSpan M'')ᗮ.starProjection (X j) :=
  starProjection_subTensor_orthogonal X j

theorem evalAt_perp (X : MS n) (y) : evalAt (perp M'' X) y = (linearSpan M'')ᗮ.starProjection (evalAt X y) := by
  simp only [evalAt_apply, map_sum, map_smul, perp_apply]

theorem cosetOk_iff : CosetOk M'' U ↔ ∀ y, ‖(linearSpan M'')ᗮ.starProjection (lin (U - 1) y)‖ ≤ 1 / 2 * ‖y‖ := by
  simp only [CosetOk, ← projOn_orthogonal, l2_opNorm_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 2), lin_mul, lin_projOn]

theorem CosetOk.norm_evalAt_le (ok : CosetOk M'' U₀) (y) : ‖evalAt (perp M'' (toX U₀)) y‖ ≤ 5 * √n * ‖y‖ := by
  rw [evalAt_perp, toX, LinearMap.map_smul₂, evalAt_ofMat, map_smul, norm_smul, inv_rW,
    Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (cosetOk_iff.1 ok y) (by positivity)).trans_eq (by ring)

/-- `‖X_⊥‖ ≤ 1 / (2 r)` -/
theorem CosetOk.opNorm_le (ok : CosetOk M'' U₀) : ‖(perp M'' (toX U₀)).mat‖ ≤ 5 * √n :=
  (l2_opNorm_le_iff (by positivity)).2 fun y => by rw [← evalAt_ofMat]; exact ok.norm_evalAt_le y

/-- `‖X_⊥ + c‖ ≤ 1.5 / r` -/
theorem CosetOk.opNorm_add_le (ok : CosetOk M'' U₀) : ‖(perp M'' (toX U₀) + cMat n).mat‖ ≤ 15 * √n :=
  (opNorm_mat_add_le _ _).trans (by linarith [ok.opNorm_le, opNorm_cMat (n := n)])

/-- As `X_W` and `X_⊥` have orthogonal ranges, `‖U - Id‖² ≤ r² ‖X_W‖² + 1/4`. -/
theorem CosetOk.sq_norm_le (hn : 1 ≤ n) (ok : CosetOk M'' U₀) {Z : MS n}
    (hZ : Z ∈ subTensor (linearSpan M'') (Fin n)) :
    ‖toU (Z + perp M'' (toX U₀)) - 1‖ ^ 2 ≤ rW n ^ 2 * ‖Z.mat‖ ^ 2 + 1 / 4 := by
  refine (le_sqrt (norm_nonneg _) (by positivity)).1 ((l2_opNorm_le_iff (sqrt_nonneg _)).2 fun y => ?_)
  have along : ‖evalAt Z y‖ ≤ ‖Z.mat‖ * ‖y‖ := by grw [evalAt_eq_lin, norm_lin_le]
  have orth : ⟪evalAt Z y, evalAt (perp M'' (toX U₀)) y⟫_ℝ = 0 :=
    (mem_orthogonal _ _).1 (evalAt_perp (M'' := M'') _ y ▸ starProjection_apply_mem _ _) _ (evalAt_mem hZ y)
  have quarter : rW n ^ 2 * (5 * √n) ^ 2 = 1 / 4 := by logs [rW]
  refine le_of_sq_le_sq ?_ (by positivity)
  grw [← evalAt_ofMat, ofMat_toU_sub, LinearMap.map_smul₂, LinearMap.map_add₂, norm_smul,
    norm_of_nonneg (rW_pos hn).le, mul_pow, norm_add_sq_real, orth, along, ok.norm_evalAt_le y, mul_pow (√_),
    sq_sqrt (by positivity), ← quarter]
  exact le_of_eq (by ring)

/-- `U ∉ 𝒦°` implies `‖X_W‖ > 0.7 / r = 7 √n`, in contraposition. -/
theorem CosetOk.add_mem_nearX (hn : 1 ≤ n) (ok : CosetOk M'' U₀) {Z : MS n}
    (hZ : Z ∈ subTensor (linearSpan M'') (Fin n)) (le : ‖Z.mat‖ ≤ 7 * √n) : Z + perp M'' (toX U₀) ∈ nearX n := by
  have along : rW n ^ 2 * (7 * √n) ^ 2 = 0.7 ^ 2 := by logs [rW]
  refine le_of_sq_le_sq ((ok.sq_norm_le hn hZ).trans ?_) (by norm_num)
  grw [le, along]
  norm_num

/-- The pointwise bound behind the second moment, as `Xᵀ w = X_Wᵀ w`; `v` is any unit vector. -/
theorem CosetOk.sq_score_le (hn : 1 ≤ n) (ok : CosetOk M'' U₀) (mem : x ∈ linearSpan M'') (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
    (Z : MS n) : ⟪lin (score (toU (Z + perp M'' (toX U₀))))ᵀ x, v⟫_ℝ ^ 2 ≤ 20000 * ‖Z‖ ^ 4 + 20000 * n ^ 2 := by
  have along : lin (Z + perp M'' (toX U₀)).matᵀ x = lin Z.matᵀ x := by
    ext j
    rw [lin_mat_transpose_apply, lin_mat_transpose_apply, PiLp.add_apply, inner_add_right, perp_apply,
      (mem_orthogonal _ _).1 (starProjection_apply_mem _ _) _ mem, add_zero]
  have product : |⟪lin Z.matᵀ x, lin (Z + perp M'' (toX U₀) + cMat n).matᵀ v⟫_ℝ| ≤ ‖Z‖ * (‖Z‖ + 15 * √n) := by
    grw [abs_real_inner_le_norm, norm_lin_transpose_le _ hx, norm_lin_transpose_le _ hv, add_assoc, opNorm_mat_add_le,
      opNorm_mat_le Z, opNorm_mat_le Z, ok.opNorm_add_le]
  have unit : |⟪x, v⟫_ℝ| ≤ 1 := by simpa [hx, hv] using abs_real_inner_le_norm x v
  have bound : |⟪lin (score (toU (Z + perp M'' (toX U₀))))ᵀ x, v⟫_ℝ| ≤ 6.3 * (‖Z‖ * (‖Z‖ + 15 * √n)) + n := by
    grw [inner_score hn, along, abs_sub, abs_mul, abs_mul n.cast, product, unit, abs_of_pos two_pi_pos, Nat.abs_cast,
      mul_one, show 2 * π ≤ 6.3 by linarith [pi_lt_d2]]
  grw [← sq_abs, bound]
  obtain ⟨m, hm, e⟩ : ∃ m : ℝ, √n = m ∧ (n : ℝ) = m ^ 2 := ⟨_, rfl, (sq_sqrt n.cast_nonneg).symm⟩
  rw [hm, e]
  generalize ‖Z‖ = z
  nlinarith [sq_nonneg (6.3 * (z * (z + 15 * m)) - m ^ 2), sq_nonneg (z * (z - 15 * m)), sq_nonneg (z ^ 2 - m ^ 2),
    sq_nonneg (z ^ 2), sq_nonneg (m ^ 2)]

/-! ## The discrete Gaussian `D` on the coset -/

/-- The discrete Gaussian `D` on the coset of `𝒩` through which `X` runs. -/
noncomputable abbrev cosetGauss (σ : ℝ) (M'' Y : Submodule ℤ (Vec (Fin n))) (U₀ : RMat n) : PMF (MS n) :=
  cosetLaw (nLat σ M'' Y) 1 (toX U₀)

/-- The mass of `𝒦` under `φ`. -/
noncomputable abbrev cosetMass (σ : ℝ) (M'' Y : Submodule ℤ (Vec (Fin n))) (U₀ : RMat n) : ℝ :=
  (rW n)⁻¹ ^ (n ^ 2) * rhoCoset 1 (nLat σ M'' Y) (toX U₀)

attribute [sign] CosetInput

namespace CosetInput

variable (h : CosetInput M M'' Y σ e U₀)
include h

theorem one_le : 1 ≤ n := one_le_of_large h.large

theorem isLat : IsDiscreteLattice M'' := h.whole.isLattice.mono h.sub

theorem width_pos : 0 < rW n * σ := mul_pos (rW_pos h.one_le) h.pos

theorem isLat_nLat : IsDiscreteLattice (nLat σ M'' Y) :=
  (isLat_latTensor h.isLat h.full.dual.isLattice).1.smul _

theorem sp_nLat : linearSpan (nLat σ M'' Y) = subTensor (linearSpan M'') (Fin n) :=
  (linearSpan_smul (inv_ne_zero h.width_pos.ne') _).trans
  ((isLat_latTensor h.isLat h.full.dual.isLattice).2.2 h.full.dual.top)

theorem flat : gaussianMass √2 ((dual (nLat σ M'' Y) : Set (MS n)) \ {0}) ≤ e :=
  (smoothing_le_iff h.one_le h.isLat h.ne_bot h.full h.pos h.error_pos).1 h.smooth

theorem flat_one : gaussianMass 1 ((dual (nLat σ M'' Y) : Set (MS n)) \ {0}) ≤ 10⁻¹ ^ 3 :=
  (gaussianMass_subset_mono_width h.isLat_nLat.isLat_dual one_pos (one_le_sqrt.2 one_le_two) Set.sdiff_subset).trans
    (h.flat.trans h.error_le)

@[sign] theorem cosetMass_pos : 0 < cosetMass σ M'' Y U₀ :=
  mul_pos (pow_pos (inv_pos.2 (rW_pos h.one_le)) _) (rhoCoset_pos h.isLat_nLat one_pos _)

omit h in
/-- PAPER. P02 Lemma 14.6: the sums are finite. -/
theorem finite_cosetNear (h : CosetInput M M'' Y σ e U₀) : (cosetNear σ M'' Y U₀).Finite := by
  have hn := h.one_le
  refine ((h.isLat_nLat.finite_norm_le ((rW n)⁻¹ * (√n * 0.9) + ‖toX U₀‖)).image fun y => toU (y + toX U₀)).subset
    fun U hU => ⟨toX U - toX U₀, ⟨(sub_mem_nLat hn h.pos).2 hU.1, ?_⟩, by simp [toU_toX hn]⟩
  grw [norm_sub_le, toX, norm_smul, norm_of_nonneg (by positivity), norm_ofMat, frob_le_opNorm, hU.2]

/-- Sums over `𝒦°` with the weights `φ` are expectations under `D`. -/
theorem tsum_cosetNear (F : RMat n → ℝ) : ∑' U : cosetNear σ M'' Y U₀, phi U.1 * F U =
    cosetMass σ M'' Y U₀ * (cosetGauss σ M'' Y U₀).expectation ((nearX n).indicator fun X => F (toU X)) := by
  classical
  have hn := h.one_le
  let coord : MS n ≃ RMat n := ⟨fun y => toU (y + toX U₀), fun U => toX U - toX U₀, fun y => by simp [toX_toU hn],
    fun U => by simp [toU_toX hn]⟩
  have mem (y : MS n) : coord y ∈ cosetNear σ M'' Y U₀ ↔ y ∈ nLat σ M'' Y ∧ y + toX U₀ ∈ nearX n := by
    refine and_congr_left' ?_
    rw [← sub_mem_nLat hn h.pos]
    simp [coord, toX_toU hn]
  rw [ex_cosetLaw h.isLat_nLat one_pos, mul_assoc, mul_div_cancel₀ _ (rhoCoset_pos h.isLat_nLat one_pos _).ne',
    ← tsum_mul_left, tsum_subtype (cosetNear σ M'' Y U₀) fun U => phi U * F U, ← coord.tsum_eq]
  refine Eq.trans (tsum_congr fun y => ?_) (tsum_subtype (nLat σ M'' Y : Set (MS n)) fun y => (rW n)⁻¹ ^ (n ^ 2) *
    (gaussianWeight 1 (y + toX U₀) * (nearX n).indicator (fun X => F (toU X)) (y + toX U₀))).symm
  simp only [Set.indicator_apply, mem, SetLike.mem_coe, ite_and, ← mul_assoc, ← phi_toU hn]
  split_ifs <;> simp [coord]

theorem sub_perp_mem (X : MS n) : X - perp M'' X ∈ linearSpan (nLat σ M'' Y) := by
  rw [h.sp_nLat, perp, starProjection_orthogonal_val, sub_sub_cancel]
  exact starProjection_apply_mem _ _

/-- `X = X_W + X_⊥`, where `X_⊥` is constant. -/
theorem ex_cosetGauss (f : MS n → ℝ) : (cosetGauss σ M'' Y U₀).expectation f =
    (cosetLaw (nLat σ M'' Y) 1 (toX U₀ - perp M'' (toX U₀))).expectation fun Z => f (Z + perp M'' (toX U₀)) := by
  rw [← ex_cosetLaw_add h.isLat_nLat one_pos (h.sub_perp_mem _) (h.sp_nLat ▸ starProjection_apply_mem _ _),
    sub_add_cancel]

theorem perp_eq {X : MS n} (hX : X ∈ (cosetGauss σ M'' Y U₀).support) :
    (linearSpan (nLat σ M'' Y))ᗮ.starProjection X = perp M'' (toX U₀) := by
  have zero : (linearSpan (nLat σ M'' Y))ᗮ.starProjection (X - toX U₀) = 0 :=
    starProjection_orthogonal_apply_eq_zero (subset_span ((mem_support_cosetLaw h.isLat_nLat one_pos).1 hX))
  rw [map_sub, sub_eq_zero] at zero
  rw [zero, perp]
  simp only [h.sp_nLat]

/-- Under `D`, `U ∉ 𝒦°` has probability at most `e^(-50 n)`. -/
theorem pr_compl_nearX : (cosetGauss σ M'' Y U₀).prob (nearX n)ᶜ ≤ exp (-50 * n) := by
  have hn := h.one_le
  have large := large_real h.large
  set c := toX U₀ - perp M'' (toX U₀)
  have along : (cosetGauss σ M'' Y U₀).prob (nearX n)ᶜ ≤ (cosetLaw (nLat σ M'' Y) 1 c).prob {Z | 7 * √n ≤ ‖Z.mat‖} := by
    have shift (Z : MS n) : (nearX n)ᶜ.indicator (1 : MS n → ℝ) (Z + perp M'' (toX U₀)) =
        {Z | Z + perp M'' (toX U₀) ∉ nearX n}.indicator 1 Z := by
      classical simp [Set.indicator_apply]
    rw [← PMF.ex_indicator_one, h.ex_cosetGauss, funext shift, PMF.ex_indicator_one]
    refine PMF.pr_le_of_support fun Z hZ far => le_of_not_ge fun le => far (h.ok.add_mem_nearX hn ?_ le)
    have mem : Z - c + c ∈ linearSpan (nLat σ M'' Y) :=
      add_mem (subset_span ((mem_support_cosetLaw h.isLat_nLat one_pos).1 hZ)) (h.sub_perp_mem _)
    rwa [sub_add_cancel, h.sp_nLat] at mem
  have tail : opTail n 1 (7 * √n) ≤ exp (-(51 * n)) := opTail_le_exp (by logs [√n ^ 2 = n])
  have far := (mass_opNorm_le one_pos (show 0 < 7 * √n by positivity) h.isLat_nLat c).trans
    (mul_le_mul_of_nonneg_right tail (by positivity))
  have flat : gaussianMass 1⁻¹ ((dual (nLat σ M'' Y) : Set (MS n)) \ {0}) ≤ 1 / 3 := by
    rw [inv_one]
    linarith [h.flat_one]
  exact along.trans ((pr_cosetLaw_le_two_mul h.isLat_nLat one_pos (h.sub_perp_mem _) far (exp_pos _).le flat).trans
    (two_mul_exp_le (by linarith)))

/-- `X` is Gaussian along `𝒩`; by Lemma 5.6 with `r y` for `ζ`, `U y ∈ V'` has probability at most `0.72` under `D`. -/
theorem pr_mem_le {V' : Submodule ℝ (Vec (Fin n))} (hV : ¬∀ x ∈ M'', x ∈ V') {y : Vec (Fin n)} (hy : y ≠ 0) :
    (cosetGauss σ M'' Y U₀).prob {X | lin (toU X) y ∈ V'} ≤ 0.72 := by
  have avoid := (condGauss_cosetLaw h.isLat_nLat (toX U₀)).avoid h.isLat_nLat h.sp_nLat
    (h.flat.trans (h.error_le.trans (by norm_num))) (cMat n) (smul_ne_zero (rW_pos h.one_le).ne' hy) (S := V')
    fun le => hV fun x hx => le (subset_span hx)
  simp only [LinearMap.map_smul (evalAt _), ← LinearMap.map_smul₂, smul_add_cMat h.one_le, evalAt_ofMat, probReal_univ,
    mul_one] at avoid
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (PMF.toOuterMeasure_apply_le_toMeasure_apply _ _)).trans avoid

section
variable (mem : x ∈ linearSpan M'') (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
include mem hx hv

/-- Lemma 5.5 for the column `j`. -/
private theorem abs_ex_col_le (j : Fin n) :
    |(cosetGauss σ M'' Y U₀).expectation fun X => ⟪x, X j⟫_ℝ * ⟪v, (X + cMat n) j⟫_ℝ - ⟪x, v⟫_ℝ / (2 * π)| ≤
      e * (1 + |lin (perp M'' (toX U₀) + cMat n).matᵀ v j|) := by
  have moment : Integrable (fun X => ‖X‖ ^ 2) (cosetGauss σ M'' Y U₀).toMeasure :=
    (PMF.integrable_iff_summable _).2 (Mild.summable_cosetLaw h.isLat_nLat one_pos (by fun_prop) _)
  have stein := (condGauss_cosetLaw h.isLat_nLat (toX U₀)).stein h.isLat_nLat moment h.flat
    (h.error_le.trans (by norm_num)) (p := tmul x (.single j 1)) (p' := tmul v (.single j 1))
    (h.sp_nLat ▸ tmul_mem_subTensor mem _) ((norm_tmul_single x j).trans hx) ((norm_tmul_single v j).trans hv) (cMat n)
  have constant : ∀ᵐ X ∂(cosetGauss σ M'' Y U₀).toMeasure,
      1 + |⟪v, ((linearSpan (nLat σ M'' Y))ᗮ.starProjection X + cMat n) j⟫_ℝ| =
        1 + |lin (perp M'' (toX U₀) + cMat n).matᵀ v j| := by
    rw [← PMF.restrict_toMeasure_support]
    refine (ae_restrict_mem (PMF.support_countable _).measurableSet).mono fun X hX => ?_
    rw [h.perp_eq hX, lin_mat_transpose_apply]
  simp only [inner_tmul_single] at stein
  rw [show tmul v (EuclideanSpace.single j (1 : ℝ)) j = v by simp, PMF.integral_eq_ex,
    integral_congr_ae constant] at stein
  simpa using stein

/-- Lemma 5.5 for `Ξ(U)`. -/
theorem abs_ex_score_le :
    |(cosetGauss σ M'' Y U₀).expectation fun X => ⟪lin (score (toU X))ᵀ x, v⟫_ℝ| ≤ 101 * n * e := by
  have he := h.error_pos
  have across : ∑ j, |lin (perp M'' (toX U₀) + cMat n).matᵀ v j| ≤ √n * (15 * √n) := by
    grw [EuclideanSpace.sum_abs_le, Finset.card_fin, norm_lin_transpose_le _ hv, h.ok.opNorm_add_le]
  simp only [inner_score_eq_sum h.one_le]
  rw [PMF.ex_const_mul, PMF.HasEx.ex_sum fun j _ => Mild.summable_cosetLaw h.isLat_nLat one_pos (by fun_prop) _]
  calc _ ≤ 2 * π * e * (n + √n * (15 * √n)) := by
        grw [abs_mul, abs_of_pos two_pi_pos, Finset.abs_sum_le_sum_abs,
          Finset.sum_le_sum fun j _ => h.abs_ex_col_le mem hx hv j, ← Finset.mul_sum, Finset.sum_add_distrib, across]
        simp [mul_assoc]
    _ ≤ 101 * n * e := by
        grw [mul_left_comm √n, mul_self_sqrt n.cast_nonneg, pi_lt_d2]
        nlinarith [mul_nonneg n.cast_nonneg he.le]

/-- The second moment is at most `C n⁴`; so the matrices outside `𝒦°` contribute at most `e^(-20 n)` in every direction
`v`, by the Cauchy-Schwarz inequality. -/
theorem abs_ex_score_far_le :
    |(cosetGauss σ M'' Y U₀).expectation ((nearX n)ᶜ.indicator fun X => ⟪lin (score (toU X))ᵀ x, v⟫_ℝ)| ≤
      exp (-20 * n) := by
  have large := large_real h.large
  obtain ⟨four : PMF.HasEx _ fun Z => ‖Z‖ ^ 4, fourth⟩ :=
    ex_norm_four_le h.one_le h.isLat_nLat (h.flat_one.trans (by norm_num)) (h.sub_perp_mem (toX U₀))
  have bound (X : MS n) :
      ⟪lin (score (toU X))ᵀ x, v⟫_ℝ ^ 2 ≤ 20000 * ‖X - perp M'' (toX U₀)‖ ^ 4 + 20000 * n ^ 2 := by
    simpa using h.ok.sq_score_le h.one_le mem hx hv (X - perp M'' (toX U₀))
  have majorant : (cosetGauss σ M'' Y U₀).HasEx fun X => 20000 * ‖X - perp M'' (toX U₀)‖ ^ 4 + 20000 * n ^ 2 :=
    Mild.summable_cosetLaw h.isLat_nLat one_pos (by fun_prop) _
  have square : (cosetGauss σ M'' Y U₀).HasEx fun X => ⟪lin (score (toU X))ᵀ x, v⟫_ℝ ^ 2 :=
    majorant.of_le fun X _ => (abs_sq _).trans_le (bound X)
  have moment : ((cosetGauss σ M'' Y U₀).expectation fun X => ⟪lin (score (toU X))ᵀ x, v⟫_ℝ ^ 2) ≤
      (200 * n ^ 2) ^ 2 := by
    refine (PMF.ex_le_ex fun X _ => bound X).trans ?_
    simp only [h.ex_cosetGauss, add_sub_cancel_right]
    clear majorant square
    grw [PMF.HasEx.ex_add, PMF.ex_const_mul, PMF.ex_const, fourth, cMom, Nat.cast_one]
    nlinarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ n by linarith) (show 2 ≤ 4 by norm_num)]
  have rare : (cosetGauss σ M'' Y U₀).prob (nearX n)ᶜ ≤ exp (-25 * n) ^ 2 := h.pr_compl_nearX.trans (by logs)
  exact (abs_ex_indicator_le square (fun _ _ => le_rfl) (by positivity) (by positivity) moment rare).trans (by logs)

theorem ex_score_near_le :
    (cosetGauss σ M'' Y U₀).expectation ((nearX n).indicator fun X => ⟪lin (score (toU X))ᵀ x, v⟫_ℝ) ≤
    101 * n * e + exp (-20 * n) := by
  have hasEx : (cosetGauss σ M'' Y U₀).HasEx fun X => ⟪lin (score (toU X))ᵀ x, v⟫_ℝ := by
    simp only [inner_score_eq_sum h.one_le]
    exact Mild.summable_cosetLaw h.isLat_nLat one_pos (by fun_prop) _
  linarith [hasEx.ex_indicator_add_compl (nearX n), le_of_abs_le (h.abs_ex_score_le mem hx hv),
    neg_le_of_abs_le (h.abs_ex_score_far_le mem hx hv)]

end

/-! ## Weights close to `φ` -/

variable {w : RMat n → ℝ} (hw : ∀ U ∈ cosetNear σ M'' Y U₀, |w U / phi U - 1| ≤ 2⁻¹ ^ (9 * n))
include hw

theorem abs_sub_phi_le (hU : U ∈ cosetNear σ M'' Y U₀) : |w U - phi U| ≤ 2⁻¹ ^ (9 * n) * phi U := by
  have pos := phi_pos h.one_le U
  rw [← div_le_iff₀ pos, ← abs_of_pos pos, ← abs_div, abs_of_pos pos, sub_div, div_self pos.ne']
  exact hw U hU

theorem weight_mem (hU : U ∈ cosetNear σ M'' Y U₀) : 0.999 * phi U ≤ w U ∧ w U ≤ 1.001 * phi U := by
  have small := inv_pow_le_of_large h.large (i := 9 * n) (by omega)
  have close : |w U - phi U| ≤ 0.001 * phi U :=
    (h.abs_sub_phi_le hw hU).trans (mul_le_mul_of_nonneg_right (by linarith) (phi_pos h.one_le U).le)
  exact ⟨by linarith [neg_le_of_abs_le close], by linarith [le_of_abs_le close]⟩

theorem tsum_phi_le : 0.999 * ∑' U : cosetNear σ M'' Y U₀, phi U.1 ≤ ∑' U : cosetNear σ M'' Y U₀, w U := by
  have := h.finite_cosetNear.to_subtype
  rw [← tsum_mul_left]
  exact Summable.of_finite.tsum_le_tsum (fun U => (h.weight_mem hw U.2).1) .of_finite

/-- A lower bound for the total weight of `𝒦°`. -/
theorem cosetMass_le : 0.998 * cosetMass σ M'' Y U₀ ≤ ∑' U : cosetNear σ M'' Y U₀, w U := by
  have total :
      ∑' U : cosetNear σ M'' Y U₀, phi U.1 = cosetMass σ M'' Y U₀ * (cosetGauss σ M'' Y U₀).prob (nearX n) := by
    simpa only [mul_one, PMF.ex_indicator_const] using h.tsum_cosetNear fun _ => 1
  have far := h.pr_compl_nearX.trans (exp_le_of_large h.large (by linarith [large_real h.large]))
  rw [PMF.pr_compl] at far
  refine le_trans ?_ (h.tsum_phi_le hw)
  rw [total]
  nlinarith [h.cosetMass_pos]

end CosetInput

variable {w : RMat n → ℝ}

/-- PAPER. P02 Lemma 14.6 (a). -/
theorem coset_avoid (h : CosetInput M M'' Y σ e U₀) (hw : ∀ U ∈ cosetNear σ M'' Y U₀, |w U / phi U - 1| ≤ 2⁻¹ ^ (9 * n))
    {V' : Submodule ℝ (Vec (Fin n))} (hV : ¬∀ x ∈ M'', x ∈ V') {y : Vec (Fin n)} (hy : y ≠ 0) :
    ∑' U : cosetNear σ M'' Y U₀, {U | lin U y ∈ V'}.indicator w U ≤ 0.73 * ∑' U : cosetNear σ M'' Y U₀, w U := by
  have := h.finite_cosetNear.to_subtype
  have mass := h.cosetMass_pos
  have event :
      (cosetGauss σ M'' Y U₀).expectation ((nearX n).indicator fun X => {U | lin U y ∈ V'}.indicator 1 (toU X)) ≤
      0.72 := by
    refine le_trans ?_ ((PMF.ex_indicator_one ..).trans_le (h.pr_mem_le hV hy))
    exact PMF.ex_le_ex
      (fun X _ => Set.indicator_le_self' (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) X)
      (((PMF.Bdd.indicator_one _).comp _).indicator _).hasEx
  calc ∑' U : cosetNear σ M'' Y U₀, {U | lin U y ∈ V'}.indicator w U
      ≤ 1.001 * ∑' U : cosetNear σ M'' Y U₀, phi U.1 * {U | lin U y ∈ V'}.indicator 1 U.1 := by
        rw [← tsum_mul_left]
        refine Summable.of_finite.tsum_le_tsum (fun U => ?_) .of_finite
        by_cases mem : lin U.1 y ∈ V' <;> simp [mem, (h.weight_mem hw U.2).2]
    _ ≤ 1.001 * (cosetMass σ M'' Y U₀ * 0.72) := by grw [h.tsum_cosetNear, event]
    _ ≤ 0.73 * ∑' U : cosetNear σ M'' Y U₀, w U := by linarith [h.cosetMass_le hw]

/-- PAPER. P02 Lemma 14.6 (b). -/
theorem coset_score (h : CosetInput M M'' Y σ e U₀) (hw : ∀ U ∈ cosetNear σ M'' Y U₀, |w U / phi U - 1| ≤ 2⁻¹ ^ (9 * n))
    (mem : x ∈ linearSpan M'') (hx : ‖x‖ = 1) : ‖∑' U : cosetNear σ M'' Y U₀, w U • lin (score U)ᵀ x‖ ≤
    (110 * n * e + exp (-5 * n)) * ∑' U : cosetNear σ M'' Y U₀, w U := by
  have := h.finite_cosetNear.fintype
  have large := large_real h.large
  have mass_le := h.cosetMass_le hw
  have phi_le := h.tsum_phi_le hw
  set W := ∑' U : cosetNear σ M'' Y U₀, w U
  have weight : 0 ≤ W := le_trans (by positivity) mass_le
  refine norm_le_of_inner (by positivity) fun v hv => ?_
  have replace : ⟪∑' U : cosetNear σ M'' Y U₀, w U • lin (score U)ᵀ x, v⟫_ℝ ≤
      ∑' U : cosetNear σ M'' Y U₀, phi U.1 * ⟪lin (score U.1)ᵀ x, v⟫_ℝ +
        2⁻¹ ^ (9 * n) * (1200 * n) * ∑' U : cosetNear σ M'' Y U₀, phi U.1 := by
    simp only [tsum_fintype, sum_inner, real_inner_smul_left, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun U _ => sub_le_iff_le_add'.1 ?_
    grw [← sub_mul, le_abs_self (_ * _), abs_mul, h.abs_sub_phi_le hw U.2, abs_inner_score_le U.2.2 hx hv,
      mul_right_comm]
  have errors : 2⁻¹ ^ (9 * n) * (1200 * n) + exp (-20 * n : ℝ) ≤ 1 / 2 * exp (-5 * n : ℝ) := by logs
  have sums : cosetMass σ M'' Y U₀ ≤ 1.01 * W ∧ ∑' U : cosetNear σ M'' Y U₀, phi U.1 ≤ 1.01 * W :=
    ⟨by linarith, by linarith⟩
  grw [replace, h.tsum_cosetNear fun U => ⟪lin (score U)ᵀ x, v⟫_ℝ, h.ex_score_near_le mem hx hv, sums.1, sums.2]
  nlinarith [mul_nonneg (show 0 ≤ n * e by positivity) weight, mul_nonneg (exp_pos (-5 * n : ℝ)).le weight,
    mul_le_mul_of_nonneg_right errors weight]

end QL.P02.Rand

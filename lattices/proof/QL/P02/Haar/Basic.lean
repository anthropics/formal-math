/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P02.Background.Basic
public import QLStatement.P02.Lemmas.Steps
public import QL.Num.Special.Exp
import QL.Analysis.Matrix.Spectral
public import QL.Lattice.Smoothing.Smooth
public import QL.Lattice.Euclid.Tensor
import QL.Num.Logs.Basic
public import QL.Gauss.Weight.TailFn
public import QL.Lattice.Euclid.Integer.Columns
import QL.Lattice.Reduce.Reduced
public import QL.Text.Alg.Value.Det
public import QL.Analysis.Matrix.NearOne
public import QL.Algo.Lattice.Basis.Lists

/-! # Paper 2, Section 13: numbers, lattices of matrices -/

public section

namespace QL.P02.Rand

open Euclid Module InnerProductSpace Real Submodule MeasureTheory Matrix End
open scoped ENNReal Matrix.Norms.L2Operator Pointwise

/-! ## Section 13: first facts on the notation of Part 2 -/

variable {n : ℕ}

instance : Countable (QMat n) := inferInstanceAs (Countable (Fin n → Fin n → ℚ))
instance : Countable (IMat n) := inferInstanceAs (Countable (Fin n → Fin n → ℤ))

/-- A rational matrix as a point of the space of matrices. -/
@[expose] noncomputable def toMS (U : QMat n) : MS n := ofMat (matR U)

/-- The lattice of the matrices whose columns lie in `Λ`. -/
noncomputable abbrev colLat (Λ : Submodule ℤ (Vec (Fin n))) : Submodule ℤ (MS n) := latTensor Λ (integerLattice (Fin n))

/-- `positivity` knows the parameters and the Gaussian masses. -/
@[positivity dilation _, rW _, phi _, gaussianWeight _ _, gaussianMass _ _, tailFn _, frob _] meta def evalRand :=
  unfoldPositivity

/-- GUARD. P02 Section 2.1: the two notations for the lattice of the columns of a rational matrix agree. -/
theorem lat_eq_latM {d : ℕ} (B : RatMatrix d n) : Common.latticeOf B = latM (matR B) := rfl

/-- PAPER. P02 Section 13, a tie, not printed: the two notations for the lattice `H ℤ^n` of an integer matrix agree. -/
theorem lat_ratM (H : IMat n) : Common.latticeOf (ratM H) = latI H := congrArg latM (map_intCast_map (Rat.castHom ℝ) H)

theorem Typical.le_lam {H : IMat n} (h : Typical H) : dilation n * √n / 10 ≤ successiveMinimum (latI H) 1 :=
  lat_ratM H ▸ h.primal

theorem Typical.le_lam_dual {H : IMat n} (h : Typical H) :
    √n / (10 * dilation n) ≤ successiveMinimum (Euclid.dual (latI H)) 1 :=
  lat_ratM H ▸ h.dual

/-! ## Part 2: the inequalities between explicit functions of `n ≥ C` -/

section
variable {i : ℕ} {x : ℝ}

theorem one_le_of_large (hn : nZero ≤ n) : 1 ≤ n := le_trans (by decide) hn

theorem large_real (hn : nZero ≤ n) : (1000 : ℝ) ≤ n := by exact_mod_cast hn

/-- PAPER. P02 Section 13, the example `n⁹ e^(-n) ≤ 10⁻³`. -/
theorem pow_nine_mul_exp_le (hn : nZero ≤ n) : n ^ 9 * exp (-n) ≤ 10⁻¹ ^ 3 := by logs [large_real hn]

theorem exp_le_of_large (hn : nZero ≤ n) (h : x + n ≤ 0) : exp x ≤ 10⁻¹ ^ 30 := by logs [large_real hn]

theorem exp_neg_four_pow_le (hn : nZero ≤ n) : exp (-4 ^ n : ℝ) ≤ 10⁻¹ ^ 30 :=
  exp_le_of_large hn (by logs [(n : ℝ) ≤ 4 ^ n])

theorem inv_pow_le_of_large (hn : nZero ≤ n) (h : n ≤ i) : (2⁻¹ : ℝ) ^ i ≤ 10⁻¹ ^ 30 := by logs [large_real hn]

/-- `2^(1/n) ≤ 1.08` -/
theorem two_rpow_inv_le (hn : nZero ≤ n) : (2 : ℝ) ^ (n : ℝ)⁻¹ ≤ 1.08 := by logs [large_real hn]

/-- `𝔅(t) ≤ e^(-2t²)` for `t ≥ 2`. -/
theorem tailFn_le_exp (h : 2 ≤ x) : tailFn x ≤ exp (-2 * x ^ 2) := by logs [tailFn]

theorem sqrt_log_le (hn : 1 ≤ n) : √(log (2 * n + 4) / π) ≤ 4 * n :=
  sqrt_le_iff.2 ⟨by positivity, by logs⟩

/-- A number between `(1 - t)^n` and `(1 + t)^n` has `|lg x| ≤ 2 n t`, for `0 ≤ t ≤ 1/32`. -/
theorem abs_logb_le {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 32) (lo : (1 - t) ^ n ≤ x) (hi : x ≤ (1 + t) ^ n) :
    |logb 2 x| ≤ 2 * n * t := by
  have pos : 0 < x := lt_of_lt_of_le (pow_pos (by linarith) n) lo
  exact abs_le.2 (by logs)

end

/-! ## Section 13.1: matrices, their norms and their lattices -/

variable {Y : Submodule ℤ (Vec (Fin n))} {A : RMat n} {t : ℝ}

theorem frob_le_opNorm (A : RMat n) : frob A ≤ √n * ‖A‖ := by simpa using frob_le_sqrt_mul A

/-! ### The lattices `A ℤ^n` -/

theorem img_lin_injective (hA : A.det ≠ 0) : Function.Injective (linearImage (lin A) : Submodule ℤ _ → _) :=
  map_injective_of_injective (f := (lin A).restrictScalars ℤ) (lin_injective hA.isUnit)

/-- `n` independent vectors of norm at most `t` bound `λ_n`. -/
theorem lam_le_of_latM_le (hn : 1 ≤ n) (hA : A.det ≠ 0) (le : latM A ≤ Y)
    (short : ∀ j, ‖(WithLp.toLp 2 (A.col j) : Vec (Fin n))‖ ≤ t) : successiveMinimum Y n ≤ t :=
  lam_le_of_linearIndependent hn (Fintype.card_fin n).ge (latM_le.1 le) (indep_col_iff.2 hA) short

theorem det_inv_ne_zero {K : Type} [Field K] {A : Matrix (Fin n) (Fin n) K} (hA : A.det ≠ 0) :
    A⁻¹.det ≠ 0 := by simp [hA]

/-! ### Rational and integer matrices -/

variable {B : QMat n} {H N : IMat n}

theorem det_matR_ne (h : B.det ≠ 0) : (matR B).det ≠ 0 := (det_map_ne_zero Rat.cast_injective).2 h
theorem det_realM_ne (h : N.det ≠ 0) : (realM N).det ≠ 0 := (det_map_ne_zero Int.cast_injective).2 h
theorem det_ratM_ne (h : N.det ≠ 0) : (ratM N).det ≠ 0 := (det_map_ne_zero Int.cast_injective).2 h
theorem toMS_injective : Function.Injective (toMS : QMat n → MS n) :=
  ofMat_injective.comp (Matrix.map_injective Rat.cast_injective)

theorem isBasis_cols (h : B.det ≠ 0) : IsBasis (fam (cols B)) (Common.latticeOf B) :=
  lat_eq_latL B ▸ (indep_cols_iff.2 h).isBasis

theorem cols_ofCols {B : List (QVec n)} (h : B.length = n) : cols (ofCols B) = B := by
  refine List.ext_getElem (by simp [h]) fun i h₁ h₂ => ?_
  simp only [cols, List.getElem_ofFn]
  funext k
  simp [ofCols, padRows, h₂]

theorem vecR_mem_lat {u : QVec n} : toSpace u ∈ Common.latticeOf B ↔ u ∈ listSpan ℤ (cols B) := by
  rw [mem_spanZ, ← lat_eq_latL]

theorem lat_mul (A B : QMat n) : Common.latticeOf (A * B) = linearImage (lin (matR A)) (Common.latticeOf B) := by
  rw [lat_eq_latM, lat_eq_latM, matR, Matrix.map_mul, latM_mul]

theorem lat_smul (c : ℚ) (B : QMat n) : Common.latticeOf (c • B) = (c : ℝ) • Common.latticeOf B := Common.latP_smul c B

theorem full_ratLat (h : B.det ≠ 0) : IsFullRankLattice (Common.latticeOf B) := isFullRankLattice_latM (det_matR_ne h)

theorem full_latI (h : H.det ≠ 0) : IsFullRankLattice (latI H) := isFullRankLattice_latM (det_realM_ne h)

theorem covol_lat (h : B.det ≠ 0) : covolume (Common.latticeOf B) = |(B.det : ℝ)| :=
  (Common.isBasis_iff_det.2 h).covol_eq

theorem covol_latI (h : H.det ≠ 0) : covolume (latI H) = |(H.det : ℝ)| := by
  rw [covol_latM (det_realM_ne h), det_map_ringHom, eq_intCast]

theorem dual_lat (h : B.det ≠ 0) : dual (Common.latticeOf B) = Common.latticeOf B⁻¹ᵀ :=
  (Common.isBasis_iff_det.2 h).lat_inv_transpose.symm

theorem dual_latI (h : H.det ≠ 0) : dual (latI H) = Common.latticeOf (ratM H)⁻¹ᵀ := by
  rw [← lat_ratM, dual_lat (det_ratM_ne h)]

theorem nd_latI_pow (h : H.det ≠ 0) : normalizedDet (latI H) ^ n = |(H.det : ℝ)| :=
  (full_latI h).nd_pow_fin.trans (covol_latI h)

@[sign] theorem nd_latI_pos (h : H.det ≠ 0) : 0 < normalizedDet (latI H) := (full_latI h).isLattice.nd_pos

/-! ### Gram-Schmidt norms, reduced bases -/

theorem gsOf_le_iff (hB : B.det ≠ 0) {r : ℚ} (hr : 0 ≤ r) : gsOf B ≤ r ↔ gsMaxSq (cols B) ≤ r ^ 2 := by
  rw [← Rat.cast_le (K := ℝ), (indep_cols_iff.2 hB).gsMaxSq_eq, Rat.cast_pow,
    sq_le_sq₀ (maxGramSchmidtNorm_nonneg _) (by positivity)]

theorem gsOf_smul_le {c : ℚ} (hc : 0 ≤ c) (B : QMat n) : gsOf (c • B) ≤ c * gsOf B := by
  rw [gsOf, show cols (c • B) = (cols B).map (c • ·) by rw [cols, cols, List.map_ofFn]; rfl]
  exact gsMax_scale_le hc _

theorem gsOf_one_le : gsOf (1 : QMat n) ≤ 1 := by
  rw [gsOf, fam_cols, maxGramSchmidtNorm_comp_cast]
  exact maxGramSchmidtNorm_le_of_norm_le zero_le_one fun i =>
    (norm_col_le (matR 1) i).trans (by simpa using l2_opNorm_one_le)

theorem cols_redOf (h : B.det ≠ 0) : cols (redOf B) = lll (cols B) :=
  cols_ofCols ((indep_cols_iff.2 h).lll.2.2.1.trans (length_cols B))

theorem det_redOf_ne (h : B.det ≠ 0) : (redOf B).det ≠ 0 := indep_cols_iff.1 (cols_redOf h ▸ (indep_cols_iff.2 h).lll.1)

theorem lat_redOf (h : B.det ≠ 0) : Common.latticeOf (redOf B) = Common.latticeOf B := by
  rw [lat_eq_latL, cols_redOf h, (indep_cols_iff.2 h).lll.2.1, ← lat_eq_latL]

theorem isRed_redOf (h : B.det ≠ 0) :
    IsSiegelReduced fun j => (WithLp.toLp 2 ((matR (redOf B)).col j) : Vec (Fin n)) := by
  exact (isSiegelReduced_cast _).1 (fam_cols _ ▸ cols_redOf h ▸ (indep_cols_iff.2 h).lll.2.2.2.1)

/-- `R` is an LLL-reduced basis of the lattice with the basis `B`. -/
structure Reduces (R B : QMat n) : Prop where
  lat : Common.latticeOf R = Common.latticeOf B
  red : IsSiegelReduced fun j => (WithLp.toLp 2 ((matR R).col j) : Vec (Fin n))

theorem reduces_redOf (h : B.det ≠ 0) : Reduces (redOf B) B := ⟨lat_redOf h, isRed_redOf h⟩

variable {R : QMat n} (h : Reduces R B)
include h

theorem Reduces.det_ne (hB : B.det ≠ 0) : R.det ≠ 0 := fun zero => by
  obtain ⟨N, rfl⟩ := Common.latP_le_latP_iff.1 h.lat.ge
  exact hB (by rw [det_mul, zero, zero_mul])

theorem Reduces.norm_col_le (j) : ‖WithLp.toLp 2 ((matR R).col j)‖ ≤ √n * gsOf R := by
  rw [gsOf, fam_cols, maxGramSchmidtNorm_comp_cast]
  exact h.red.size.norm_le j

/-- An LLL-reduced basis has Gram-Schmidt norms at most `2^((n-1)/2) λ_n`, by Fact 2.1 (a). -/
theorem Reduces.gsOf_le (hn : 1 ≤ n) (hB : B.det ≠ 0) :
    gsOf R ≤ √2 ^ (n - 1) * successiveMinimum (Common.latticeOf B) n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have basis := (isBasis_col (det_matR_ne (h.det_ne hB))).indep
  have last := (h.red.lam_mem ⟨basis, h.lat⟩ (.last n)).1
  simp only [Fin.val_last, Nat.sub_self, pow_zero, inv_one, one_mul] at last
  rw [gsOf, fam_cols, maxGramSchmidtNorm_comp_cast]
  exact h.red.maxGramSchmidtNorm_le_of_last rfl last le_rfl

end QL.P02.Rand

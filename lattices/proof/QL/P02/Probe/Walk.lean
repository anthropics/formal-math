/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Probe.Algorithm
import QL.P02.Haar.Hom
import QL.P02.Background.Basic
import QL.Num.Logs.Basic
import QL.Lattice.Euclid.Sub.Primitive
import QL.LinAlg.Matrix.Inverse
public import QL.Prob.Distance.Rules

/-! # Paper 2, Sections 14 to 17: the dual oracle; what holds in every run -/

public section

namespace QL.P02.Rand

open Euclid Module Real Submodule Matrix End
open scoped Matrix.Norms.L2Operator Pointwise

/-! ## Section 15: the distribution `𝒟_ℒ`, the map `ℒ ↦ A ℒ^*`, the vectors in the answers of the dual oracle -/

section
variable {n : ℕ} {H A : IMat n} {α : Type}

theorem rowsIn_iff_le : RowsIn (latI H) A ↔ Common.latticeOf (ratM Aᵀ) ≤ Common.latticeOf (ratM H) := by
  rw [lat_ratM, lat_ratM]
  exact latM_le.symm

/-- A matrix with columns in `ℒ` has integer entries. -/
theorem eq_ratM_of_le {U : QMat n} (le : Common.latticeOf U ≤ Common.latticeOf (ratM H)) :
    U = ratM (Uᵀ.map Rat.num)ᵀ := by
  obtain ⟨N, rfl⟩ := Common.latP_le_latP_iff.1 le
  rw [← Matrix.map_mul]
  ext
  simp [-Int.cast_sum]

theorem colsLaw_congr {B B' : QMat n} (e : Common.latticeOf B = Common.latticeOf B') : colsLaw B = colsLaw B' := by
  have span : listSpan ℤ (cols B) = listSpan ℤ (cols B') :=
    Submodule.ext fun x => by rw [← vecR_mem_lat, ← vecR_mem_lat, e]
  have point : ptLaw B = ptLaw B' := funext₂ fun s c =>
    congrArg (fun X : Submodule ℤ (QVec n) =>
      (gaussianLaw fun x : X => ‖toSpace x.1 - c‖ ^ 2 / s ^ 2).map Subtype.val) span
  unfold colsLaw
  rw [point]

theorem drawRows_exact (h : H.det ≠ 0) : drawRows (exact n) H = rowsLaw H := by
  simp only [drawRows, exact_reduce, exact_step, pure_bind]
  change (colsLaw (redOf (ratM H)) √((sOne n ^ 2 : ℚ) : ℝ) (matR ((dilation n ^ 2 : ℚ) • 1))).map _ = _
  rw [sqrt_cast_sq (by positivity), matR, map_smul_ringHom, Matrix.map_one _ (map_zero _) (map_one _),
    colsLaw_congr (lat_redOf (det_ratM_ne h)), map_pow, map_natCast, rowsLaw]

theorem pr_rowsLaw (H : IMat n) (X : Set (IMat n)) : (rowsLaw H).prob X =
    (colsLaw (ratM H) (sOne n) ((dilation n ^ 2 : ℝ) • 1)).prob {U | ∃ A ∈ X, U = ratM Aᵀ} := by
  rw [rowsLaw, PMF.pr_map]
  refine le_antisymm (PMF.pr_le_of_support fun U hU m => ⟨_, m, eq_ratM_of_le (lat_le_of_mem_support hU)⟩)
    (PMF.pr_mono _ ?_)
  rintro _ ⟨A, m, rfl⟩
  rwa [Set.mem_preimage, show (ratM Aᵀ)ᵀ = ratM A from rfl, Matrix.map_num_intCast]

theorem norm_toMS_sub (A : IMat n) (c : ℝ) : ‖toMS (ratM Aᵀ) - ofMat (c • 1)‖ = ‖ofMat (realM A - c • 1)‖ := by
  rw [toMS, ← ofMat_sub, norm_ofMat, norm_ofMat, ← frob_transpose (realM A - _), transpose_sub, transpose_smul,
    transpose_one, matR, map_intCast_map]
  rfl

open Classical in
/-- The probabilities under `𝒟_ℒ`, with the normalizing constant. -/
theorem rowsLaw_real (h : H.det ≠ 0) (A : IMat n) : (rowsLaw H).real A =
    if RowsIn (latI H) A then gaussianWeight (sOne n) (ofMat (realM A - (dilation n ^ 2 : ℝ) • 1)) /
      rhoCoset (sOne n) (colLat (latI H)) (-ofMat ((dilation n ^ 2 : ℝ) • 1)) else 0 := by
  rw [← PMF.pr_singleton, pr_rowsLaw, show {U | ∃ A' ∈ ({A} : Set (IMat n)), U = ratM A'ᵀ} = {ratM Aᵀ} by ext; simp,
    PMF.pr_singleton, colsLaw_real (det_ratM_ne h) (by positivity), Set.indicator_apply, SetLike.mem_coe,
    toMS_mem_colLat, ← rowsIn_iff_le, lat_ratM, gaussianWeight, norm_toMS_sub, ite_div, zero_div, gaussianWeight]

open Classical in
/-- PAPER. P02 Section 15: `𝒟_ℒ` assigns to each matrix `A` whose rows lie in `ℒ` a probability proportional to
`ρ_s₁(A - S² Id)`. -/
theorem rowsLaw_proportional (h : H.det ≠ 0) : ∃ c > 0, ∀ A, (rowsLaw H).real A =
    if RowsIn (latI H) A then c * gaussianWeight (sOne n) (ofMat (realM A - (dilation n ^ 2 : ℝ) • 1)) else 0 :=
  ⟨_, inv_pos.2 (rhoCoset_pos (s := sOne n) (colLat_full (full_latI h)).1 (by positivity) _), fun A => by
    rw [rowsLaw_real h, div_eq_inv_mul]⟩

theorem mem_support_rowsLaw (h : H.det ≠ 0) : A ∈ (rowsLaw H).support ↔ RowsIn (latI H) A := by
  obtain ⟨c, pos, law⟩ := rowsLaw_proportional h
  rw [PMF.mem_support_iff_real, law]
  split_ifs with hA
  · exact iff_of_true (by positivity) hA
  · simp [hA]

/-- An integer matrix of nonzero determinant generates a sublattice of `ℤ^n` of finite index. -/
theorem exists_subs_latI (h : H.det ≠ 0) : ∃ L : Subs (integerLattice (Fin n)), L.1 = latI H := by
  have index := relIndex_latM (B := 1) (by simp) H
  rw [Matrix.one_mul, latM_one] at index
  exact ⟨⟨latI H, latI_le_intLat H, index.trans_ne (Int.natAbs_ne_zero.2 h)⟩, rfl⟩

/-- A sublattice of `ℤ^n` of finite index has an integer basis. -/
private theorem Subs.exists_latI (L : Subs (integerLattice (Fin n))) : ∃ H, IsHermiteForm H ∧ latI H = L.1 := by
  obtain ⟨L, le, fin⟩ := L
  rw [← latM_one] at le fin
  obtain ⟨H, ⟨hermite, basis, -⟩, -⟩ := existsUnique_hnf (by simp) le fin
  rw [Matrix.one_mul] at basis
  exact ⟨H, hermite, basis⟩

/-- PAPER. P02 Lemma 15.1 (a). -/
theorem exists_dualImage (hn : 1 ≤ n) (L : Subs (integerLattice (Fin n))) (hA : A.det ≠ 0) (rows : RowsIn L A) :
    ∃ L' : Subs (integerLattice (Fin n)), L'.1 = dualImage A L ∧ RowsIn L' Aᵀ ∧ dualImage Aᵀ L' = L ∧
      normalizedDet L.1 * normalizedDet L'.1 = |(A.det : ℝ)| ^ (n : ℝ)⁻¹ := by
  obtain ⟨H, hermite, basis⟩ := L.exists_latI
  rw [← basis] at rows ⊢
  have hH : (realM H).det ≠ 0 := det_realM_ne hermite.det_ne_zero
  obtain ⟨N, factor⟩ : ∃ N : IMat n, realM Aᵀ = realM H * realM N := latM_le_iff.1 (latM_le.2 rows)
  have factor' : realM A = realM Nᵀ * realM Hᵀ := (congrArg transpose factor).trans (transpose_mul ..)
  have dets : |(A.det : ℝ)| = |(H.det : ℝ)| * |(Nᵀ.det : ℝ)| := by
    simpa [det_map_ringHom, abs_mul] using congrArg (|det ·|) factor
  have hN : Nᵀ.det ≠ 0 := fun zero => hA (by simpa [zero] using dets)
  have image : dualImage A (latI H) = latI Nᵀ := by
    rw [dualImage, dual_latM hH, ← latM_mul, factor', transpose_nonsing_inv]
    exact congrArg latM (mul_nonsing_inv_cancel_right _ _ (det_realM_ne (det_transpose H ▸ hermite.det_ne_zero)).isUnit)
  have hA' : (realM Aᵀ).det ≠ 0 := det_realM_ne (by rwa [det_transpose])
  have dual_eq : dual (latI Nᵀ) = latM (realM N)⁻¹ := by rw [dual_latM (det_realM_ne hN), transpose_nonsing_inv]; rfl
  have pulled : latM (realM N)⁻¹ = linearImage (lin (realM Aᵀ)⁻¹) (latI H) := by
    rw [← latM_mul, factor, Matrix.mul_inv_rev, nonsing_inv_mul_cancel_right _ _ hH.isUnit]
  have back : dualImage Aᵀ (latI Nᵀ) = latI H := by
    rw [dualImage, dual_eq, pulled, ← latM_mul, ← latM_mul, mul_nonsing_inv_cancel_left _ _ hA'.isUnit]
  have columns : RowsIn (latI Nᵀ) Aᵀ := latM_le.1 ((congrArg latM factor').trans_le (latM_mul_realM_le ..))
  obtain ⟨L', lattice⟩ := exists_subs_latI hN
  refine ⟨L', lattice.trans image.symm, lattice ▸ columns, lattice ▸ back, ?_⟩
  have pos : 0 < normalizedDet (latI H) * normalizedDet (latI Nᵀ) :=
    mul_pos (nd_latI_pos hermite.det_ne_zero) (nd_latI_pos hN)
  rw [lattice, dets, ← nd_latI_pow hermite.det_ne_zero, ← nd_latI_pow hN, ← mul_pow]
  exact (pow_rpow_inv_natCast pos.le (by omega)).symm

/-- `flip H A` is the Hermite normal form of `ℒ' = A ℒ^*`, with the claims of Lemma 15.1 (a). -/
structure IsFlip (H A : IMat n) : Prop where
  hermite : IsHermiteForm (flip H A)
  lat_eq : latI (flip H A) = dualImage A (latI H)
  rows : RowsIn (latI (flip H A)) Aᵀ
  img_dual : dualImage Aᵀ (latI (flip H A)) = latI H
  nd_mul_nd : normalizedDet (latI H) * normalizedDet (latI (flip H A)) = |(A.det : ℝ)| ^ (n : ℝ)⁻¹
  /-- The index of `A ℒ^*` is `|det N| = |det A| / |det H|`, where `Aᵀ = H N`. -/
  det_mul_det : |(H.det : ℝ)| * (flip H A).det = |(A.det : ℝ)|

theorem flip_spec (h : H.det ≠ 0) (hA : A.det ≠ 0) (rows : RowsIn (latI H) A) (hn : 1 ≤ n) : IsFlip H A := by
  have hA' : (ratM Aᵀ).det ≠ 0 := det_ratM_ne (by rwa [det_transpose])
  obtain ⟨hermite, lattice, -, index⟩ := dualHnf_spec (det_ratM_ne h) hA' (rowsIn_iff_le.1 rows)
  have factor : Aᵀ = H * coords (ratM H) (ratM Aᵀ) :=
    (Matrix.map_injective Int.cast_injective)
    ((eq_mul_coords (det_ratM_ne h) (rowsIn_iff_le.1 rows)).trans (Matrix.map_mul ..).symm)
  have dets : |H.det| * (flip H A).det = |A.det| := by
    rw [flip, index, ← abs_mul, ← det_mul, ← factor, det_transpose]
  rw [lat_ratM, show (ratM Aᵀ)ᵀ = ratM A from rfl, matR, map_intCast_map] at lattice
  obtain ⟨L, hL⟩ := exists_subs_latI h
  obtain ⟨L', hL', claims⟩ := exists_dualImage hn L hA (hL ▸ rows)
  rw [hL', hL] at claims
  rw [dualImage, ← lattice] at claims
  exact ⟨hermite, lattice, claims.1, claims.2.1, claims.2.2, mod_cast dets⟩

theorem nearS_iff : NearS A ↔ frob (realM A - (dilation n ^ 2 : ℝ) • 1) ≤ tZero n * dilation n ^ 2 := by
  rw [frob_eq_sqrt, sqrt_le_iff, and_iff_right (by positivity), NearS, ← Rat.cast_le (K := ℝ)]
  simp [Matrix.one_apply, apply_ite ((↑) : ℚ → ℝ)]

/-- `A` is nonsingular, and its singular values lie in `[1 - t₀, 1 + t₀] S²`: the largest is `‖A‖`, the least is
`1/‖A⁻¹‖`, and the product of all is `|det A|`. -/
structure NearNorms (A : IMat n) : Prop where
  det_ne : A.det ≠ 0
  norm_le : ‖realM A‖ ≤ (1 + tZero n) * dilation n ^ 2
  norm_inv_le : ‖(realM A)⁻¹‖ ≤ ((1 - tZero n) * dilation n ^ 2 : ℝ)⁻¹
  le_det : (1 - tZero n : ℝ) ^ n ≤ |(A.det : ℝ)| / (dilation n ^ 2) ^ n
  det_le : |(A.det : ℝ)| / (dilation n ^ 2) ^ n ≤ (1 + tZero n : ℝ) ^ n

/-- In the proof of Lemma 15.1: a matrix with `χ(A) = 1` has singular values near `S²`. -/
theorem NearS.norms (hn : nZero ≤ n) (h : NearS A) : NearNorms A := by
  have hS : (0 : ℝ) < dilation n ^ 2 := by positivity
  have near : ‖(dilation n ^ 2 : ℝ)⁻¹ • realM A - 1‖ ≤ tZero n := by
    rw [← inv_smul_smul₀ hS.ne' (1 : RMat n), ← smul_sub, norm_smul, norm_of_nonneg (by positivity),
      inv_mul_le_iff₀' hS]
    exact (l2_opNorm_le_frob _).trans (nearS_iff.1 h)
  have small : (tZero n : ℝ) < 1 := by linarith [tZero_le hn]
  have norm := norm_le_of_near_one near
  have inv := norm_inv_le_of_near_one near small
  have lower := le_abs_det_of_near_one near small
  have upper := abs_det_le_of_near_one near
  have hA : (realM A).det ≠ 0 := fun z => det_ne_zero_of_near_one near small (by rw [det_smul, z, mul_zero])
  rw [norm_smul, norm_of_nonneg (by positivity), inv_mul_le_iff₀' hS] at norm
  rw [Matrix.inv_smul_of_ne
    (by positivity), inv_inv, norm_smul, norm_of_nonneg hS.le, ← le_div_iff₀' hS, div_eq_mul_inv,
    ← mul_inv] at inv
  rw [det_smul, abs_mul, Fintype.card_fin, abs_of_pos (by positivity), det_map_ringHom, eq_intCast, inv_pow,
    ← div_eq_inv_mul] at lower upper
  exact ⟨(det_map_ne_zero Int.cast_injective).1 hA, norm, inv, lower, upper⟩

/-- PAPER. P02, after Lemma 15.1: a matrix `A` with `χ(A) = 1` is nonsingular. -/
theorem NearS.det_ne (hn : nZero ≤ n) (h : NearS A) : A.det ≠ 0 := (h.norms hn).det_ne

/-- `|det A|^(1/n) = nd(ℒ) nd(ℒ') ∈ [1 - t₀, 1 + t₀] S²` -/
theorem NearS.nd_mul_nd_mem (hn : nZero ≤ n) (h : NearS A) (flips : IsFlip H A) :
    normalizedDet (latI H) * normalizedDet (latI (flip H A)) ∈
    Set.Icc ((1 - tZero n) * dilation n ^ 2 : ℝ) ((1 + tZero n) * dilation n ^ 2) := by
  rw [flips.nd_mul_nd]
  constructor <;> logs [(h.norms hn).le_det, (h.norms hn).det_le, (h.norms hn).det_ne, tZero_le hn, large_real hn]

theorem mirror_exact (h : H.det ≠ 0) (ask : IMat n → PMF α) : mirror (exact n) ask H =
    (rowsLaw H).bind fun A =>
      if NearS A then (ask (flip H A)).map fun a => some (A, flip H A, a) else .pure none := by
  simp only [← drawRows_exact h, mirror, exact_failIf, exact_step, pure_bind, ite_not]
  rfl

theorem mem_support_mirror (h : H.det ≠ 0) {ask : IMat n → PMF α} {x} :
    some x ∈ (mirror (exact n) ask H).support ↔
      RowsIn (latI H) x.1 ∧ NearS x.1 ∧ x.2.1 = flip H x.1 ∧ x.2.2 ∈ (ask x.2.1).support := by
  obtain ⟨A, H', a⟩ := x
  simp only [mirror_exact h, PMF.mem_support_bind_iff, mem_support_rowsLaw h]
  constructor
  · rintro ⟨A, rows, answer⟩
    split_ifs at answer with near
    · obtain ⟨a, ha, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 answer
      exact ⟨rows, near, rfl, ha⟩
    · simp at answer
  · rintro ⟨rows, near, rfl, ha⟩
    exact ⟨A, rows, ite_eq_left near ▸ (PMF.mem_support_map_iff ..).2 ⟨a, ha, rfl⟩⟩

/-- PAPER. P02 Algorithm 15.2: the oracle is queried on `HNF(A ℒ^*)`, where `A ℒ^* = A H⁻ᵀ ℤ^n`. -/
theorem mirror_query (hn : nZero ≤ n) (hH : Eligible H) {ask : IMat n → PMF α} {H' : IMat n} {a : α}
    (answer : some (A, H', a) ∈ (mirror (exact n) ask H).support) :
    IsHermiteForm H' ∧ latI H' = dualImage A (latI H) ∧ dualImage A (latI H) = Common.latticeOf (ratM A * (ratM H)⁻¹ᵀ) ∧
      a ∈ (ask H').support := by
  obtain ⟨rows, near, rfl : H' = flip H A, ha⟩ := (mem_support_mirror hH.hnf.det_ne_zero).1 answer
  have flips := flip_spec hH.hnf.det_ne_zero (near.det_ne hn) rows (one_le_of_large hn)
  exact ⟨flips.hermite, flips.lat_eq, by rw [lat_mul, matR, map_intCast_map, dualImage,
    dual_latI hH.hnf.det_ne_zero], ha⟩

/-- What holds of every query, to the given oracle or through the dual oracle. -/
structure Query {n : ℕ} (H : IMat n) : Prop where
  hermite : IsHermiteForm H
  det_le : H.det ≤ 4 * dilation n ^ n

theorem _root_.QL.IsHermiteForm.abs_le_det (h : IsHermiteForm H) (i j) : |H i j| ≤ H.det := by
  have diagonal : H i i ≤ H.det := by
    rw [h.det_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact le_mul_of_one_le_right (h.pos i).le (Finset.prod_pos fun i _ => h.pos i)
  obtain lt | rfl | lt := lt_trichotomy i j
  · obtain ⟨nonneg, reduced⟩ := h.reduced i j lt
    rw [abs_of_nonneg nonneg]
    exact reduced.le.trans diagonal
  · rwa [abs_of_pos (h.pos i)]
  · simp [h.upper i j lt, h.det_pos.le]

/-- The end of the proof of Corollary 16.6: all determinants are at most `2^(C n²)`. -/
theorem Query.det_le_two_pow (h : Query H) : H.det ≤ 2 ^ (2 + 14 * n * n) :=
  h.det_le.trans_eq (by simp [dilation, pow_add, pow_mul])

theorem Query.abs_le (h : Query H) (i j) : |H i j| ≤ 2 ^ (2 + 14 * n * n) :=
  (h.hermite.abs_le_det i j).trans h.det_le_two_pow

theorem Eligible.query (h : Eligible H) : Query H := ⟨h.hnf, h.range.2.le.trans (by gcongr; norm_num)⟩

/-- The end of the proof of Corollary 16.6: `A ℒ^*` has determinant `|det A| / det ℒ`, which is at most `4 S^n`. -/
theorem Eligible.query_flip (hn : nZero ≤ n) (h : Eligible H) (rows : RowsIn (latI H) A) (near : NearS A) :
    Query (flip H A) := by
  have flips : IsFlip H A := flip_spec h.hnf.det_ne_zero (near.det_ne hn) rows (one_le_of_large hn)
  have hermite : IsHermiteForm (flip H A) := flips.hermite
  have small : (n : ℝ) * tZero n ≤ 2⁻¹ := by logs [tZero_cast n]
  have growth : (1 + tZero n : ℝ) ^ n - 1 ≤ 2 * (n * tZero n) :=
    one_add_pow_sub_one_le (by positivity) (by linarith)
  have product : (H.det : ℝ) * (flip H A).det ≤ 2 * (dilation n ^ n) ^ 2 := by
    rw [← abs_of_pos h.hnf.det_cast_pos, flips.det_mul_det, ← pow_mul, mul_comm n,
      pow_mul, ← div_le_iff₀ (by positivity)]
    linarith [(near.norms hn).det_le]
  have index : ((flip H A).det : ℝ) ≤ 4 * dilation n ^ n := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < dilation n ^ n)
    nlinarith [h.range.cast.1, hermite.det_cast_pos]
  exact ⟨hermite, mod_cast index⟩

/-- PAPER. P02 Corollary 15.3 (b); `g'` is `g_*`. -/
theorem mirror_vec (hn : nZero ≤ n) {g g' : ℝ} (hg : 0 < g) (hg' : 0 < g') (hH : Eligible H) {ask : IMat n → PMF α}
    {H' : IMat n} {a : α} (answer : some (A, H', a) ∈ (mirror (exact n) ask H).support) :
    let L' := dualImage A (latI H)
    (∀ u' ∈ L', u' ≠ 0 → ‖u'‖ ≤ g * normalizedDet L' → lin (realM A)⁻¹ u' ∈ dual (latI H) ∧ lin (realM A)⁻¹ u' ≠ 0 ∧
      ‖lin (realM A)⁻¹ u'‖ ≤ 1.01 * g / normalizedDet (latI H)) ∧
    ∀ w' ∈ dual L', ‖w'‖ ≤ g' / normalizedDet L' →
      (dilation n : ℝ)⁻¹ • lin (realM Aᵀ) w' ∈ (dilation n : ℝ)⁻¹ • latI H ∧
      ‖(dilation n : ℝ)⁻¹ • lin (realM Aᵀ) w'‖ ≤ 1.1 * g' := by
  obtain ⟨rows, near, -⟩ := (mem_support_mirror hH.hnf.det_ne_zero).1 answer
  have norms : NearNorms A := near.norms hn
  have flips : IsFlip H A := flip_spec hH.hnf.det_ne_zero norms.det_ne rows (one_le_of_large hn)
  have unit : IsUnit (realM A).det := (det_realM_ne norms.det_ne).isUnit
  obtain ⟨le_product, product_le⟩ := near.nd_mul_nd_mem hn flips
  have nd_pos : 0 < normalizedDet (latI H) := nd_latI_pos hH.hnf.det_ne_zero
  have nd_pos' : 0 < normalizedDet (latI (flip H A)) := nd_latI_pos flips.hermite.det_ne_zero
  have S_pos : (0 : ℝ) < dilation n := by positivity
  have small : (tZero n : ℝ) ≤ 10⁻¹ ^ 30 := tZero_le hn
  intro L'
  rw [show L' = latI (flip H A) from flips.lat_eq.symm]
  refine ⟨fun u' mem ne short => ⟨?_, ?_, ?_⟩, fun w' mem short => ⟨⟨_, flips.img_dual ▸ ⟨_, mem, rfl⟩, rfl⟩, ?_⟩⟩
  · obtain ⟨y, hy, rfl⟩ := flips.lat_eq ▸ mem
    rwa [LinearMap.restrictScalars_apply, ← lin_mul, nonsing_inv_mul _ unit, lin_one]
  · exact (map_ne_zero_iff _ (lin_injective (isUnit_nonsing_inv_det _ unit))).2 ne
  · have low_pos : (0 : ℝ) < (1 - tZero n) * dilation n ^ 2 := mul_pos (by linarith) (by positivity)
    have ratio : (1 + tZero n) * dilation n ^ 2 ≤ 1.01 * ((1 - tZero n) * dilation n ^ 2 : ℝ) := by
      rw [← mul_assoc]
      gcongr
      linarith
    calc ‖lin (realM A)⁻¹ u'‖ ≤ ((1 - tZero n) * dilation n ^ 2 : ℝ)⁻¹ * (g * normalizedDet (latI (flip H A))) := by
          grw [norm_lin_le, norms.norm_inv_le, short]
      _ = g * (normalizedDet (latI H) * normalizedDet (latI (flip H A))) / ((1 - tZero n) * dilation n ^ 2) /
        normalizedDet (latI H) := by field_simp
      _ ≤ 1.01 * g / normalizedDet (latI H) := by
          grw [product_le, ratio, mul_left_comm, ← mul_assoc, mul_div_cancel_right₀ _ low_pos.ne']
  · have norm_le : ‖realM Aᵀ‖ ≤ (1 + tZero n) * dilation n ^ 2 := (l2_opNorm_transpose (realM A)).trans_le norms.norm_le
    have nd_le : normalizedDet (latI H) ≤ 2 ^ (n : ℝ)⁻¹ * dilation n := (hH.range.nd_mem (one_le_of_large hn)).2.le
    have le_nd : (1 - tZero n) * dilation n ≤ 1.08 * normalizedDet (latI (flip H A)) := by
      grw [nd_le, two_rpow_inv_le hn] at le_product
      exact le_of_mul_le_mul_right (by linarith) S_pos
    have ratio : (1 + tZero n) * dilation n ≤ 1.1 * normalizedDet (latI (flip H A)) := by nlinarith
    calc ‖(dilation n : ℝ)⁻¹ • lin (realM Aᵀ) w'‖
        ≤ (dilation n : ℝ)⁻¹ * ((1 + tZero n) * dilation n ^ 2 * (g' / normalizedDet (latI (flip H A)))) := by
          grw [norm_smul, norm_of_nonneg (by positivity), norm_lin_le, norm_le, short]
      _ = (1 + tZero n) * dilation n * (g' / normalizedDet (latI (flip H A))) := by field_simp
      _ ≤ 1.1 * normalizedDet (latI (flip H A)) * (g' / normalizedDet (latI (flip H A))) := by gcongr
      _ = 1.1 * g' := by field_simp

variable (hn : nZero ≤ n) (h : Eligible H) (rows : RowsIn (latI H) A) (near : NearS A) {g : ℝ} (hg : 0 < g) {u : QVec n}
include h rows near

/-- Every matrix with rows in `ℒ` and `χ(A) = 1` occurs in an answer of the dual oracle. -/
private theorem mem_support_of_near : some (A, flip H A, ()) ∈ (mirror (exact n) (fun _ => .pure ()) H).support :=
  (mem_support_mirror h.hnf.det_ne_zero).2 ⟨rows, near, rfl, by simp⟩

include hn hg

/-- Corollary 15.3 (b), first claim, for rational vectors and the basis that the dual oracle hands on. -/
theorem valid_inv_mulVec
    (short : toSpace u ∈ latI (flip H A) ∧ u ≠ 0 ∧ ‖toSpace u‖ ≤ g * normalizedDet (latI (flip H A))) :
    Valid g H ((ratM A)⁻¹ *ᵥ u) := by
  have answer := mem_support_of_near h rows near
  have image : toSpace ((ratM A)⁻¹ *ᵥ u) = lin (realM A)⁻¹ (toSpace u) := by
    rw [vecR_mulVec, matR, ← inv_map_ringHom, map_intCast_map]
  rw [(mirror_query hn h answer).2.1] at short
  obtain ⟨mem, ne, le⟩ := (mirror_vec hn hg hg h answer).1 _ short.1 (vecR_ne_zero short.2.1) short.2.2
  rw [← image, ← lat_ratM] at mem le
  exact ⟨mem, fun zero => ne (by rw [← image, zero, map_zero toSpace]), le⟩

/-- Corollary 15.3 (b), second claim, in the same form. -/
theorem short_transpose_mulVec
    (short : toSpace u ∈ dual (latI (flip H A)) ∧ ‖toSpace u‖ ≤ g / normalizedDet (latI (flip H A))) :
    toSpace ((dilation n : ℚ)⁻¹ • (ratM A)ᵀ *ᵥ u) ∈ (dilation n : ℝ)⁻¹ • latI H ∧
      ‖toSpace ((dilation n : ℚ)⁻¹ • (ratM A)ᵀ *ᵥ u)‖ ≤ 1.1 * g := by
  have answer := mem_support_of_near h rows near
  rw [(mirror_query hn h answer).2.1] at short
  rw [toSpace_smul, vecR_mulVec, show (ratM A)ᵀ = ratM Aᵀ from rfl, matR, map_intCast_map, Rat.cast_inv,
    Rat.cast_natCast]
  exact (mirror_vec hn hg hg h answer).2 _ short.1 short.2

end

/-! ## Sections 14 to 17: what holds in every run of the query procedure

One walk through each text serves all judgments that compare two runs: supports, distances, random bits, oracle
calls. -/

universe u v

/-- `J t t' d c P` compares two runs whose outputs satisfy `P` and that have at most `d` instructions that draw, uniform
bits not counted; `c`: they may query. -/
structure Judge (m : Type → Type u) (m' : Type → Type v) [Monad m] [Monad m'] where
  J : ∀ {α : Type}, m α → m' α → ℕ → Bool → (α → Prop) → Prop
  pure : ∀ {α d c} {P : α → Prop} {a}, P a → J (pure a) (pure a) d c P
  bind : ∀ {α β t t' d d' c} {P : α → Prop} {Q : β → Prop} {k k'}, J t t' d false P →
    (∀ a, P a → J (k a) (k' a) d' c Q) → J (t >>= k) (t' >>= k') (d' + d) c Q
  map : ∀ {α β t t' d c} {P : α → Prop} {Q : β → Prop} {f : α → β}, J t t' d c P → (∀ a, P a → Q (f a)) →
    J (t >>= fun a => Pure.pure (f a)) (t' >>= fun a => Pure.pure (f a)) d c Q
  mono : ∀ {α t t' d d' c} {P Q : α → Prop}, J t t' d c P → d ≤ d' → (∀ a, P a → Q a) → J t t' d' c Q

variable {m : Type → Type u} {m' : Type → Type v} [Monad m] [Monad m'] {𝒥 : Judge m m'} {α β : Type} {d d' : ℕ}
  {c : Bool}

theorem Judge.ite (𝒥 : Judge m m') {p : Prop} [Decidable p] {t₁ t₂ : m α} {t₁' t₂' : m' α} {P : α → Prop}
    (h₁ : p → 𝒥.J t₁ t₁' d c P) (h₂ : ¬p → 𝒥.J t₂ t₂' d c P) :
    𝒥.J (if p then t₁ else t₂) (if p then t₁' else t₂') d c P := by
  split <;> simp_all

theorem Judge.fail (𝒥 : Judge m m') {P : α → Prop} : 𝒥.J (Pure.pure none) (Pure.pure none) d c fun o => ∀ a ∈ o, P a :=
  𝒥.pure nofun

theorem Judge.orFail (𝒥 : Judge m m') {t : m (Option α)} {t' : m' (Option α)} {P : α → Prop} {Q : β → Prop} {k k'}
    (h : 𝒥.J t t' d false fun o => ∀ a ∈ o, P a) (hk : ∀ a, P a → 𝒥.J (k a) (k' a) d' c fun o => ∀ b ∈ o, Q b) :
    𝒥.J (t >>= orFail k) (t' >>= orFail k') (d' + d) c fun o => ∀ b ∈ o, Q b :=
  𝒥.bind h fun
    | none, _ => 𝒥.fail
    | some a, ha => hk a (ha a rfl)

variable {n : ℕ} {B U₁ : QMat n} {H : IMat n} {g g' s σ : ℚ}

/-- The samples of `D` and `D'` are related. -/
structure Draws.Sound (𝒥 : Judge m m') (D : Draws m n) (D' : Draws m' n) : Prop where
  step : ∀ {α} [Enc α] l (a : α), 𝒥.J (D.step l a) (D'.step l a) 0 false (· = a)
  last : ∀ {α β} [Enc β] {t t' d c l} {P : α → Prop} {Q : β → Prop} {f : α → β}, 𝒥.J t t' d c P →
    (∀ a, P a → Q (f a)) → 𝒥.J (t >>= fun a => D.step l (f a)) (t' >>= fun a => D'.step l (f a)) d c Q
  lastMap : ∀ {α β γ} [Enc β] {t t' d c l} {P : α → Prop} {Q : γ → Prop} {f : α → β} {g : α → β → γ}, 𝒥.J t t' d c P →
    (∀ a, P a → Q (g a (f a))) → 𝒥.J (t >>= fun a => D.step l (f a) >>= fun x => pure (g a x))
      (t' >>= fun a => D'.step l (f a) >>= fun x => pure (g a x)) d c Q
  reduce : ∀ {B}, B.det ≠ 0 → 𝒥.J (D.reduce B) (D'.reduce B) 0 false (· = redOf B)
  orth : ∀ G L, 𝒥.J (D.orth G L) (D'.orth G L) 0 false (· = gsFrom G L)
  bit : 𝒥.J D.bit D'.bit 0 false ⊤
  bits : ∀ p, 𝒥.J (D.bits p) (D'.bits p) 0 false (· < 2 ^ p)
  cols : ∀ {B sq} C,
    ColsOk B sq → 𝒥.J (D.cols B sq C) (D'.cols B sq C) 1 false fun U => Common.latticeOf U ≤ Common.latticeOf B
  zetas : 𝒥.J D.zetas D'.zetas 1 false fun z => ∀ i, 1 ≤ z i
  unif : ∀ {a}, 1 ≤ a → 𝒥.J (D.unif a) (D'.unif a) 1 false (· < a)
  bern : ∀ {θ}, 0 ≤ θ → θ ≤ 1 → 𝒥.J (D.bern θ) (D'.bern θ) 1 false ⊤
  bernW : ∀ {τ}, 0 < τ → 𝒥.J (D.bernW τ) (D'.bernW τ) 1 false ⊤
  hnf : ∀ {d}, (∀ i, 1 ≤ d i) → 𝒥.J (D.hnf d) (D'.hnf d) 1 false IsHermiteForm

/-- The oracles are related on all queries. -/
@[expose] def Judge.Asks (𝒥 : Judge m m') (ask : IMat n → m α) (ask' : IMat n → m' α) : Prop :=
  ∀ H, Query H → 𝒥.J (ask H) (ask' H) 0 true ⊤

theorem dualSol_eq_some {a u} : dualSol g H a = some u ↔ a = some (u, true) ∧ u ≠ 0 ∧ ShortDual g H u := by
  obtain _ | ⟨v, _ | _⟩ := a <;>
    simp only [dualSol, Option.bind, Option.ite_none_right_eq_some, sol_hermiteSVPOrDual_iff] <;> simp
  exact ⟨by rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩, by rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩⟩

theorem primalSol_eq_some {a u} : primalSol (n := n) g a = some u ↔ ∃ A H' u', a = some (A, H', some (u', false)) ∧
    (HermiteSVPOrDual n g).IsSolution (ratM H') (u', false) ∧ (ratM A)⁻¹ *ᵥ u' = u := by
  simp [primalSol, Option.bind_eq_some_iff]

theorem pairSol_eq_some {a u} : pairSol (n := n) g g' a = some u ↔
    ∃ A H' x, a = some (A, H', some x) ∧ (PrimalDualPair n g g').IsSolution (ratM H') x ∧ (ratM A)⁻¹ *ᵥ x.1 = u := by
  simp [pairSol, Option.bind_eq_some_iff]

theorem ShortDual.valid (hg : 0 < g) (hH : H.det ≠ 0) {u} (h : ShortDual g H u) (h0 : u ≠ 0) : Valid g H u := by
  have := (full_ratLat (det_ratM_ne hH)).isLattice.nd_pos
  refine ⟨h.1, h0, h.2.trans ?_⟩
  gcongr
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

namespace Draws.Sound

variable {D : Draws m n} {D' : Draws m' n} (h : D.Sound 𝒥 D')
include h

variable {Q : β → Prop} {k : α → m β} {k' : α → m' β} {l : List ℕ}

theorem step_bind [Enc α] {a : α} (hk : 𝒥.J (k a) (k' a) d c Q) : 𝒥.J (D.step l a >>= k) (D'.step l a >>= k') d c Q :=
  𝒥.bind (h.step l a) fun _ e => e ▸ hk

theorem reduce_bind {k : QMat n → m β} {k'} (hB : B.det ≠ 0) (hk : 𝒥.J (k (redOf B)) (k' (redOf B)) d c Q) :
    𝒥.J (D.reduce B >>= k) (D'.reduce B >>= k') d c Q := 𝒥.bind (h.reduce hB) fun _ e => e ▸ hk

theorem draw [Enc α] {t t'} {P : α → Prop} (ht : 𝒥.J t t' d false P) : 𝒥.J (D.draw l t) (D'.draw l t') d false P :=
  h.last ht fun _ => id

theorem failIf {p : Prop} [Decidable p] {t t'} {P : α → Prop} (ht : ¬p → 𝒥.J t t' d c fun o => ∀ a ∈ o, P a) :
    𝒥.J (D.failIf l p t) (D'.failIf l p t') d c fun o => ∀ a ∈ o, P a :=
  h.step_bind (𝒥.ite (fun _ => 𝒥.fail) fun passed => ht (by simpa using passed))

theorem noise (hB : ProbeInput B s σ) : 𝒥.J (noise D s σ) (noise D' s σ) 1 false ⊤ :=
  𝒥.mono (h.cols _ (colsOk_noise hB)) le_rfl fun _ _ => trivial

theorem firstEntry {x : ℚ} (hx : 0 < x) : 𝒥.J (firstEntry D x) (firstEntry D' x) 2 false fun o => ∀ d ∈ o, 1 ≤ d :=
  h.step_bind <| h.step_bind <| h.failIf fun ne => 𝒥.bind (h.unif (Nat.pos_of_ne_zero ne)) fun j _ => h.step_bind <|
    𝒥.map (h.draw (h.bern (by positivity) (keep_le_one hx j))) fun _ _ => by simp +contextual; omega

theorem sparsify {m₀ : ℚ} (hm : 0 < m₀) : 𝒥.J (sparsify D m₀) (sparsify D' m₀) 4 false fun o => ∀ H ∈ o,
    IsHermiteForm H :=
  𝒥.bind (h.draw h.zetas) fun _ hz => h.step_bind <| 𝒥.orFail (h.firstEntry (div_prod_pos hm hz)) fun _ hd =>
    𝒥.map (h.draw (h.hnf (one_le_withFirst hd hz))) (by simp)

theorem sampleWn : 𝒥.J (sampleWn D) (sampleWn D') 5 false fun o => ∀ _ ∈ o, True :=
  𝒥.orFail (h.sparsify (by positivity)) fun _ hH =>
    𝒥.map (h.draw (h.bernW (div_pos (mod_cast hH.det_pos) (by positivity)))) fun _ _ _ _ => trivial

theorem testEligible (hH : IsHermiteForm H) :
    𝒥.J (testEligible D H H.det) (testEligible D' H H.det) 0 false fun b => b = true ↔ Eligible H :=
  h.reduce_bind (det_ratM_ne hH.det_ne_zero) <| h.reduce_bind (by simpa using det_ratM_ne hH.det_ne_zero) <|
    𝒥.mono (h.step ..) le_rfl fun _ e => by rw [e, decide_eq_true_iff, eligible_iff hH]

section
variable (hn : 1 ≤ n) (hB : B.det ≠ 0) (hs : 0 < s)
include hn hB hs

theorem rounding (hH : H.det ≠ 0) :
    𝒥.J (rounding D B s U₁ H) (rounding D' B s U₁ H) 1 false fun o => ∀ x ∈ o, Rounded B H x :=
  have hB' := det_redOf_ne (det_mul_ratM_ne hB hH)
  h.step_bind <| h.reduce_bind (det_mul_ratM_ne hB hH) <| h.failIf fun test => h.step_bind <|
    𝒥.bind (d' := 0) (h.draw (h.cols _ (colsOk_round hn hB' hs ((test_iff hB' hs).1 test)))) fun U le =>
      h.failIf fun ne => 𝒥.pure (by simpa using ⟨rfl, ne, le⟩)

theorem toRound : 𝒥.J (toRound D B s U₁) (toRound D' B s U₁) 5 false
    fun o => ∀ x ∈ o, ∃ H, IsHermiteForm H ∧ Rounded B H x :=
  h.step_bind <| h.failIf fun _ => 𝒥.orFail (h.sparsify (by positivity)) fun H hH =>
    𝒥.mono (h.rounding hn hB hs hH.det_ne_zero) le_rfl fun _ ho x hx => ⟨H, hH, ho x hx⟩

omit hn hs in
theorem stepFour (hH : H.det ≠ 0) {x} (hx : Rounded B H x) : 𝒥.J (stepFour D x) (stepFour D' x) 1 false
    fun o => ∀ q ∈ o, q = (dualHnf x.1 x.2, x.2) ∧ Reached B q.1 q.2 := by
  have := det_coords_ne (hx.det_smul_ne hB hH) hx.det_ne hx.le
  obtain ⟨hermite, -, -, index⟩ := dualHnf_spec (hx.det_smul_ne hB hH) hx.det_ne hx.le
  refine h.step_bind <| h.step_bind <| 𝒥.bind (d' := 0) (h.draw (h.bernW (by positivity))) fun _ _ =>
    𝒥.ite (fun _ => h.step_bind <| 𝒥.map (index ▸ h.testEligible hermite) fun _ test => ?_) fun _ => 𝒥.fail
  simpa [test] using fun el => ⟨rfl, hx.reached hB hH el⟩

theorem toQuery : 𝒥.J (toQuery D B s U₁) (toQuery D' B s U₁) 6 false fun o => ∀ q ∈ o, Reached B q.1 q.2 :=
  𝒥.orFail (h.toRound hn hB hs) fun _ ⟨_, hH, hx⟩ =>
    𝒥.mono (h.stepFour hB hH.det_ne_zero hx) le_rfl fun _ ho q hq => (ho q hq).2

theorem course {first first' valid valid'} {P : QMat n → Prop} {V : IMat n → Option (QVec n) → Prop}
    (h₁ : 𝒥.J first first' d false P) (hv : ∀ H, Eligible H → 𝒥.J (valid H) (valid' H) d' c (V H)) :
    𝒥.J (course D first valid B s) (course D' first' valid' B s) (d' + 6 + d) c
      fun r => P r.1 ∧ ∀ q ∈ r.2, Reached B q.1 q.2.1 ∧ V q.1 q.2.2 :=
  𝒥.bind (h.draw h₁) fun _ hU => 𝒥.map (𝒥.orFail (h.toQuery hn hB hs) fun q hq =>
    𝒥.map (hv q.1 hq.eligible) fun _ hu => by simpa using ⟨hq, hu⟩) fun _ ho => ⟨hU, ho⟩

end

section
variable (hn : nZero ≤ n) (hH : Eligible H)
include hn hH

theorem drawRows : 𝒥.J (drawRows D H) (drawRows D' H) 1 false (RowsIn (latI H)) :=
  h.reduce_bind (det_ratM_ne hH.hnf.det_ne_zero) <| h.last (h.cols _ (hH.colsOk hn)) fun U le => by
    rw [lat_redOf (det_ratM_ne hH.hnf.det_ne_zero)] at le
    rwa [rowsIn_iff_le, ← eq_ratM_of_le le]

theorem mirror {ask : IMat n → m α} {ask'} (ha : 𝒥.Asks ask ask') :
    𝒥.J (mirror D ask H) (mirror D' ask' H) 1 true
      fun o => ∀ x ∈ o, RowsIn (latI H) x.1 ∧ NearS x.1 ∧ x.2.1 = flip H x.1 :=
  𝒥.bind (h.drawRows hn hH) fun _ rows => h.failIf fun near => h.step_bind <|
    𝒥.map (ha _ (hH.query_flip hn rows (not_not.1 near))) (by simp [rows, not_not.1 near])

theorem validPm {ask ask'} (ha : 𝒥.Asks ask ask') (b : Bool) :
    𝒥.J (validPm D ask g b H) (validPm D' ask' g b H) 1 true fun o => 0 < g → ∀ u ∈ o, Valid g H u := by
  refine 𝒥.ite (fun _ => h.last (h.mirror hn hH ha) fun o ho hg u hu => ?_) fun _ =>
    𝒥.mono (h.last (ha _ hH.query) fun o _ hg u hu => ?_) zero_le_one fun _ => id
  · obtain ⟨A, H', u', rfl, short, rfl⟩ := primalSol_eq_some.1 hu
    obtain ⟨rows, near, rfl : H' = flip H A⟩ := ho _ rfl
    exact valid_inv_mulVec hn hH rows near (by positivity) (lat_ratM _ ▸ short)
  · obtain ⟨-, ne, short⟩ := dualSol_eq_some.1 hu
    exact short.valid hg hH.hnf.det_ne_zero ne

theorem validPair {ask ask'} (ha : 𝒥.Asks ask ask') :
    𝒥.J (validPair D ask g g' H) (validPair D' ask' g g' H) 1 true fun o => 0 < g → ∀ u ∈ o, Valid g H u :=
  h.last (h.mirror hn hH ha) fun o ho hg u hu => by
    obtain ⟨A, H', x, rfl, pair, rfl⟩ := pairSol_eq_some.1 hu
    obtain ⟨rows, near, rfl : H' = flip H A⟩ := ho _ rfl
    exact valid_inv_mulVec hn hH rows near (by positivity) (lat_ratM _ ▸ pair.1)

end

/-- A run with an oracle and a test as in Algorithms 16.2 and 17.3. It has at most `8` instructions that draw, each
at most `n²` samples: the `C n²` samples of Appendix A.3. -/
theorem probe_noise (hB : ProbeInput B s σ) {valid valid'}
    (hv : ∀ H, Eligible H → 𝒥.J (valid H) (valid' H) 1 true fun o => 0 < g → ∀ u ∈ o, Valid g H u) :
    𝒥.J (Rand.probe D (Rand.noise D s σ) valid B s) (Rand.probe D' (Rand.noise D' s σ) valid' B s) 8 true
      fun r => 0 < g → ∀ w ∈ r.2, toSpace w ∈ Common.latticeOf B := by
  refine h.lastMap (h.course hB.one_le hB.det_ne hB.pos (h.noise hB) hv) fun r hr hg w hw => ?_
  obtain ⟨q, hq, hw⟩ := Option.bind_eq_some_iff.1 hw
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hw
  exact smul_mulVec_mem (hr.2 q hq).1.mem ((hr.2 q hq).2 hg u hu).1

theorem probePm (hB : ProbeInput B σ σ) {ask ask'} (ha : 𝒥.Asks ask ask') :
    𝒥.J (probePm D ask g B σ) (probePm D' ask' g B σ) 8 true fun r =>
      0 < g → ∀ w ∈ r.2, toSpace w ∈ Common.latticeOf B :=
  𝒥.bind (h.draw h.bit) fun b _ => h.probe_noise hB fun _ hH => h.validPm hB.large hH ha b

theorem probePair (hB : ProbeInput B s σ) {ask ask'} (ha : 𝒥.Asks ask ask') :
    𝒥.J (Rand.probe D (Rand.noise D s σ) (Rand.validPair D ask g g') B s)
      (Rand.probe D' (Rand.noise D' s σ) (Rand.validPair D' ask' g g') B s) 8 true
      fun r => 0 < g → ∀ w ∈ r.2, toSpace w ∈ Common.latticeOf B :=
  h.probe_noise hB fun _ hH => h.validPair hB.large hH ha

end Draws.Sound

/-! ### Supports and distances of the distributions -/

/-- `μ` is concentrated on `P`. -/
@[expose] def Supp (μ : PMF α) (P : α → Prop) : Prop := ∀ a ∈ μ.support, P a

section
variable {μ : PMF α} {P P' : α → Prop} {Q : β → Prop}

theorem Supp.pure {a : α} (h : P a) : Supp (.pure a) P := fun _ ha => (PMF.mem_support_pure_iff ..).1 ha ▸ h

theorem Supp.bind (h : Supp μ P) {k : α → PMF β} (hk : ∀ a, P a → Supp (k a) Q) : Supp (μ.bind k) Q := fun b hb =>
  have ⟨a, ha, hb⟩ := (PMF.mem_support_bind_iff ..).1 hb
  hk a (h a ha) b hb

theorem Supp.map (h : Supp μ P) {f : α → β} (hf : ∀ a, P a → Q (f a)) : Supp (μ.map f) Q :=
  h.bind fun a ha => .pure (hf a ha)

theorem Supp.mono (h : Supp μ P) (hP : ∀ a, P a → P' a) : Supp μ P' := fun a ha => hP a (h a ha)

end

/-- The second distribution is concentrated on `P`, and the first is within `d e` of it. -/
@[expose] def nearJudge {e : ℝ} (he : 0 ≤ e) : Judge PMF PMF where
  J ν μ d _ P := ν.totalVariation μ ≤ d * e ∧ Supp μ P
  pure h := ⟨(PMF.tv_self _).trans_le (by positivity), .pure h⟩
  bind h hk := by
    refine ⟨?_, h.2.bind fun a ha => (hk a ha).2⟩
    rw [PMF.tv_comm, Nat.cast_add, add_mul, add_comm]
    exact PMF.tv_bind_bind_le ((PMF.tv_comm ..).trans_le h.1) fun a ha => (PMF.tv_comm ..).trans_le (hk a (h.2 a ha)).1
  map h hf := ⟨(PMF.tv_map_le ..).trans h.1, h.2.map hf⟩
  mono h le hP := ⟨h.1.trans (by gcongr), h.2.mono hP⟩

theorem nearJudge_self {e : ℝ} {he : 0 ≤ e} {μ : PMF α} {P : α → Prop} (h : ∀ a ∈ μ.support, P a) :
    (nearJudge he).J μ μ d c P := ⟨(PMF.tv_self _).trans_le (by positivity), h⟩

theorem nearJudge_asks {e : ℝ} {he : 0 ≤ e} (ask : IMat n → PMF α) : (nearJudge he).Asks ask ask :=
  fun _ _ => nearJudge_self fun _ _ => trivial

/-- What holds of every exact sample. -/
theorem sound_exact : (exact n).Sound (nearJudge le_rfl) (exact n) where
  step _ _ := (nearJudge _).pure rfl
  last := (nearJudge _).map
  lastMap h hf := by simpa only [exact_step, pure_bind] using (nearJudge _).map h hf
  reduce _ := (nearJudge _).pure rfl
  orth _ _ := (nearJudge _).pure rfl
  bit := nearJudge_self fun _ _ => trivial
  bits _ := nearJudge_self fun _ => (mem_support_uniformBelow Nat.one_le_two_pow).1
  cols _ _ := nearJudge_self fun _ => lat_le_of_mem_support
  zetas := nearJudge_self fun _ hz i => (zetasLaw_pos hz i).1
  unif ha := nearJudge_self fun _ => (mem_support_uniformBelow ha).1
  bern _ _ := nearJudge_self fun _ _ => trivial
  bernW _ := nearJudge_self fun _ _ => trivial
  hnf hd := nearJudge_self fun _ hH => (mem_support_hnfLaw hd hH).1

variable {valid : IMat n → PMF (Option (QVec n))}

/-- After Algorithm 14.1: the query is eligible, and `Ũ ∈ Hom(Y, M)` for `Y = S ℒ^*`. -/
theorem course_support (hn : 1 ≤ n) (hB : B.det ≠ 0) (hs : 0 < s) {first} {r : Run n}
    (h : r ∈ (course (exact n) first valid B s).support) :
    r.1 ∈ first.support ∧ ∀ q ∈ r.2, Reached B q.1 q.2.1 ∧ q.2.2 ∈ (valid q.1).support :=
  (sound_exact.course (d := 0) (d' := 0) (c := true) hn hB hs (nearJudge_self fun _ => id)
    fun _ _ => nearJudge_self fun _ => id).2 r h

/-- PAPER. P02, before Definition 13.6: the query procedure queries only eligible lattices, and the test with the LLL
algorithm decides whether a lattice is eligible. -/
theorem eligible_of_query (hn : 1 ≤ n) (hB : B.det ≠ 0) (hs : 0 < s) :
    (∀ U₁ H U, some (H, U) ∈ (toQuery (exact n) B s U₁).support → Eligible H) ∧
      ∀ H : IMat n, IsHermiteForm H → ∀ b ∈ (testEligible (exact n) H H.det).support, b = true ↔ Eligible H :=
  ⟨fun _ _ _ h => ((sound_exact.toQuery hn hB hs).2 _ h _ rfl).eligible, fun _ hH => (sound_exact.testEligible hH).2⟩

/-- PAPER. P02 Algorithm 14.1, output: the returned vector lies in `M`. -/
theorem vec_mem (hn : 1 ≤ n) (hB : B.det ≠ 0) (hs : 0 < s) {g : ℝ} (hv : ValidOk g valid) {first} {r : Run n}
    (hr : r ∈ (course (exact n) first valid B s).support) {w} (hw : w ∈ r.vec) : toSpace w ∈ Common.latticeOf B :=
    by
  obtain ⟨q, hq, hw⟩ := Option.bind_eq_some_iff.1 hw
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hw
  obtain ⟨reached, answer⟩ := (course_support hn hB hs hr).2 q hq
  exact smul_mulVec_mem reached.mem (lat_ratM _ ▸ (hv _ reached.eligible _ answer u hu).1)

/-- PAPER. P02 Algorithm 16.2: a valid answer determines a vector `u` as Algorithm 14.1 asks; for `𝔟 = 1` by Corollary
15.3 (b). -/
theorem validOk_validPm (hn : nZero ≤ n) (hg : 0 < g) (ask : IMat n → PMF (Option (QVec n × Bool))) (b : Bool) :
    ValidOk g (validPm (exact n) ask g b) := fun _ hH o ho =>
  (sound_exact.validPm hn hH (nearJudge_asks ask) b).2 o ho hg

/-- PAPER. P02, before Algorithm 17.3: a valid answer determines the vector `A⁻¹ u' ∈ ℒ^*` that the query procedure
needs, by Corollary 15.3 (b). -/
theorem validOk_validPair (hn : nZero ≤ n) (hg : 0 < g) (ask : IMat n → PMF (Option (QVec n × (Fin n → QVec n)))) :
    ValidOk g (validPair (exact n) ask g g') := fun _ hH o ho =>
  (sound_exact.validPair hn hH (nearJudge_asks ask)).2 o ho hg

end QL.P02.Rand

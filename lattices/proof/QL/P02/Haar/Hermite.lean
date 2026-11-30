/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Special.Zeta
public import QL.P02.Haar.Basic
public import QL.Lattice.Euclid.Integer.Hermite
import QL.Num.Logs.Basic
import QL.Num.Series.Harmonic
public import QL.Prob.Uniform.Range

/-! # Paper 2, Section 13.2: Hermite normal forms and the distribution `𝒲_n` -/

public section

namespace QL.P02

open Euclid Real Matrix MeasureTheory End
open scoped ENNReal

variable {n j m D : ℕ} {H N : Rand.IMat n} {B : Rand.RMat n} {M' : Submodule ℤ (Vec (Fin n))}

@[sign] theorem _root_.QL.IsHermiteForm.det_cast_pos (h : IsHermiteForm H) : (0 : ℝ) < H.det := Int.cast_pos.2 h.det_pos

/-- The weight `m^(-k)` of a sublattice of index `m = det H`. -/
theorem _root_.QL.IsHermiteForm.inv_natAbs_pow (h : IsHermiteForm H) (k : ℕ) :
    (H.det.natAbs : ℝ≥0∞)⁻¹ ^ k = .ofReal ((H.det : ℝ)⁻¹ ^ k) := by
  rw [ENNReal.ofReal_pow (inv_pos.2 h.det_cast_pos).le, ENNReal.ofReal_inv_of_pos h.det_cast_pos,
    ← ENNReal.ofReal_natCast, Nat.cast_natAbs, abs_of_pos h.det_pos]

namespace Rand

/-- Every nonsingular integer matrix is `H R⁻¹` for exactly one pair with `H` in Hermite normal form and
`R ∈ GL_n(ℤ)`. -/
theorem existsUnique_mul (h : N.det ≠ 0) :
    ∃! p : IMat n × IMat n, IsHermiteForm p.1 ∧ IsUnit p.2.det ∧ N = p.1 * p.2⁻¹ := by
  obtain ⟨hermite, R, hR, e⟩ := exists_eq_hnfCols_mul h
  refine ⟨(hnfCols N, R⁻¹), ⟨hermite, isUnit_nonsing_inv_det R hR, by rwa [nonsing_inv_nonsing_inv R hR]⟩, ?_⟩
  rintro ⟨H, R'⟩ ⟨hH : IsHermiteForm H, hR' : IsUnit R'.det, e' : N = H * R'⁻¹⟩
  have lattice : latI H = latI N := by
    rw [e', latI, latI, realM, realM, Matrix.map_mul, latM_mul_unit _ (isUnit_nonsing_inv_det R' hR')]
  obtain rfl : H = hnfCols N := hH.unique hermite (lattice.trans (hnfCols_spec h).2.1.symm)
  obtain rfl : R'⁻¹ = R := (isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero hermite.det_ne_zero).left).left
    (e'.symm.trans e)
  exact Prod.ext rfl (nonsing_inv_nonsing_inv R' hR').symm

/-! ## Sublattices of finite index -/

private theorem smul_le : latM ((M'.toAddSubgroup.relIndex (latM B).toAddSubgroup : ℝ) • B) ≤ M' := by
  refine latM_le.2 fun j => ?_
  have multiple := AddSubgroup.nsmul_relIndex_mem M'.toAddSubgroup (K := (latM B).toAddSubgroup) (col_mem_latM B j)
  rwa [← Nat.cast_smul_eq_nsmul ℝ] at multiple

theorem relIndex_latM (hB : B.det ≠ 0) (N : IMat n) :
    (latM (B * realM N)).toAddSubgroup.relIndex (latM B).toAddSubgroup = N.det.natAbs := by
  by_cases hN : N.det = 0
  · rw [hN, Int.natAbs_zero]
    by_contra ne
    obtain ⟨Z, hZ⟩ := latM_le_iff.1 (smul_le (B := B) (M' := latM (B * realM N)))
    have dets := congrArg det hZ
    simp [det_map_ringHom, hN, hB, ne] at dets
  · have sub : (B * realM N).det ≠ 0 := det_mul B _ ▸ mul_ne_zero hB (det_realM_ne hN)
    have index := (isFullRankLattice_latM hB).isLattice.covol_eq_relIndex_mul (latM_mul_realM_le B N)
      ((isFullRankLattice_latM sub).rk_eq_fin.trans (isFullRankLattice_latM hB).rk_eq_fin.symm)
    rw [covol_latM sub, covol_latM hB, det_mul, abs_mul, mul_comm, mul_left_inj' (abs_ne_zero.2 hB),
      det_map_ringHom, eq_intCast] at index
    rw [← Nat.cast_inj (R := ℝ), ← index, Nat.cast_natAbs, Int.cast_abs]

/-- PAPER. P02 Section 13.2: every sublattice of `B ℤ^n` of finite index `m` is `B H ℤ^n` for exactly one `H` in Hermite
normal form, and `det H = m`. For `B = Id`, `H` is the Hermite normal form of the sublattice. -/
theorem existsUnique_hnf (hB : B.det ≠ 0) (le : M' ≤ latM B)
    (fin : M'.toAddSubgroup.relIndex (latM B).toAddSubgroup ≠ 0) :
    ∃ H : IMat n, (IsHermiteForm H ∧ latM (B * realM H) = M' ∧
      H.det = M'.toAddSubgroup.relIndex (latM B).toAddSubgroup) ∧
      ∀ H', IsHermiteForm H' → latM (B * realM H') = M' → H' = H := by
  obtain ⟨A, hA, rfl⟩ := ((isFullRankLattice_latM hB).of_relIndex le fin).exists_latM
  obtain ⟨N, rfl⟩ := latM_le_iff.1 le
  obtain ⟨hermite, R, hR, e⟩ :=
    exists_eq_hnfCols_mul (N := N) fun zero => hA (by simp [det_map_ringHom, zero])
  have lattice : latM (B * realM (hnfCols N)) = latM (B * realM N) := by
    conv_rhs => rw [e, realM, Matrix.map_mul, ← Matrix.mul_assoc, latM_mul_unit _ hR]
  refine ⟨hnfCols N, ⟨hermite, lattice, ?_⟩, fun H hH e => hH.eq_of_latM hermite hB (e.trans lattice.symm)⟩
  rw [← lattice, relIndex_latM hB, Int.natAbs_of_nonneg hermite.det_pos.le]

theorem exists_subs (hB : B.det ≠ 0) (h : IsHermiteForm H) : ∃ M : Subs (latM B), M.1 = latM (B * realM H) := by
  have le := latM_mul_realM_le B H
  have fin := (relIndex_latM hB H).trans_ne (Int.natAbs_ne_zero.2 h.det_ne_zero)
  generalize latM (B * realM H) = X at *
  exact ⟨⟨X, le, fin⟩, rfl⟩

/-- A sum over the sublattices of finite index is a sum over the matrices in Hermite normal form. -/
theorem tsum_subs (hB : B.det ≠ 0) (f : Submodule ℤ (Vec (Fin n)) → ℕ → ℝ≥0∞) :
    ∑' M' : Subs (latM B), f M'.1 M'.index =
      ∑' H : {H : IMat n // IsHermiteForm H}, f (latM (B * realM H.1)) H.1.det.natAbs := by
  choose g val using fun H : {H : IMat n // IsHermiteForm H} => exists_subs hB H.2
  have inj : g.Injective := fun H H' e => Subtype.ext (H.2.eq_of_latM H'.2 hB (by rw [← val, ← val, e]))
  have surj : g.Surjective := fun M' =>
    have ⟨H, ⟨hermite, lattice, _⟩, _⟩ := existsUnique_hnf hB M'.2.1 M'.2.2
    ⟨⟨H, hermite⟩, Subtype.ext ((val _).trans lattice)⟩
  have bij : g.Bijective := ⟨inj, surj⟩
  rw [← (Equiv.ofBijective g bij).tsum_eq]
  simp only [Equiv.ofBijective_apply, Subs.index, val, relIndex_latM hB]

/-! ## The matrices with a given diagonal -/

/-- The entries that a matrix in Hermite normal form with diagonal `d` may have. -/
private def box (d : Fin n → ℕ) (p : Fin n × Fin n) : Finset ℕ :=
  if p.1 < p.2 then Finset.range (d p.1) else {if p.1 = p.2 then d p.1 else 0}

/-- The matrix with the given natural entries. -/
private def toMat (f : Fin n × Fin n → ℕ) : IMat n := of fun i j => f (i, j)

private theorem toMat_injective : Function.Injective (toMat : _ → IMat n) := fun f g e => funext fun p => by
  simpa [toMat] using congrFun₂ e p.1 p.2

private theorem hermite_iff {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i) :
    (IsHermiteForm H ∧ ∀ i, H i i = d i) ↔ ∃ f ∈ Fintype.piFinset (box d), toMat f = H := by
  simp only [Fintype.mem_piFinset]
  constructor
  · rintro ⟨h, diag⟩
    refine ⟨fun p => (H p.1 p.2).toNat, fun ⟨i, j⟩ => ?_, by ext i j; simp [toMat, h.nonneg]⟩
    rcases lt_trichotomy i j with lt | rfl | gt
    · simpa [box, lt, Int.toNat_lt (h.nonneg i j), ← diag] using (h.reduced i j lt).2
    · simp [box, diag]
    · simp [box, gt.not_gt, gt.ne', h.upper i j gt]
  · rintro ⟨f, hf, rfl⟩
    have diag (i) : f (i, i) = d i := by simpa [box] using hf (i, i)
    refine ⟨⟨fun i j gt => ?_, fun i => ?_, fun i j lt => ?_⟩, fun i => by simp [toMat, diag]⟩
    · simpa [box, toMat, gt.not_gt, gt.ne'] using hf (i, j)
    · simpa [toMat, diag] using Nat.lt_of_succ_le (hd i)
    · simpa [box, toMat, lt, diag] using hf (i, j)

private theorem prod_upper {M : Type} [CommMonoid M] (x : Fin n → M) :
    ∏ p : Fin n × Fin n, (if p.1 < p.2 then x p.1 else 1) = ∏ i, x i ^ (n - 1 - i) := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← Fin.card_Ioi]
  congr 2
  ext j
  simp

/-- PAPER. P02 Section 13.2: there are `∏ m_i^(n - i)` matrices in Hermite normal form with diagonal `(m_1, …, m_n)`. -/
theorem encard_hnf (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) :
    {H : IMat n | IsHermiteForm H ∧ ∀ i, H i i = d i}.encard = (∏ i, d i ^ (n - 1 - i) : ℕ) := by
  have image : {H : IMat n | IsHermiteForm H ∧ ∀ i, H i i = d i} = toMat '' (Fintype.piFinset (box d) : Finset _) :=
    Set.ext fun H => hermite_iff hd
  rw [image, toMat_injective.encard_image, Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, ← prod_upper]
  refine congrArg _ (Finset.prod_congr rfl fun p _ => ?_)
  unfold box
  split <;> simp

open Classical in
theorem hnfLaw_apply (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) (H : IMat n) :
    hnfLaw d H = if IsHermiteForm H ∧ ∀ i, H i i = d i then ∏ i, (d i : ℝ≥0∞)⁻¹ ^ (n - 1 - i) else 0 := by
  have entries (f : Fin n × Fin n → ℕ) : (PMF.pi fun p : Fin n × Fin n =>
      if p.1 < p.2 then uniformBelow (d p.1) else .pure (if p.1 = p.2 then d p.1 else 0)) f =
      if f ∈ Fintype.piFinset (box d) then ∏ i, (d i : ℝ≥0∞)⁻¹ ^ (n - 1 - i) else 0 := by
    simp only [PMF.pi_apply, ← prod_upper, Fintype.mem_piFinset, ← Fintype.prod_ite_zero]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases lt : p.1 < p.2 <;> simp [box, lt, uniformBelow_apply (hd _), PMF.pure_apply]
  change (PMF.map toMat _) H = _
  split_ifs with h
  · obtain ⟨f, hf, rfl⟩ := (hermite_iff hd).1 h
    rw [PMF.map_apply_of_injective _ toMat_injective, entries, ite_eq_left hf]
  · rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
    rintro ⟨f, hf, rfl⟩
    exact hf ((entries f).trans (ite_eq_right fun mem => h ((hermite_iff hd).2 ⟨f, mem, rfl⟩)))

/-! ## The values `ζ(j)` -/

private theorem summable_zeta (hj : 2 ≤ j) : Summable fun d : ℕ => 1 / (d : ℝ) ^ j := summable_one_div_nat_pow.2 hj

private theorem zeta_two_le : (riemannZeta (2 : ℕ)).re ≤ 2 :=
  (re_zeta_le 0 one_pos).trans (by norm_num)

private theorem one_le_Zn (n : ℕ) : 1 ≤ Zn n :=
  Finset.one_le_prod₀ fun _ hk => one_le_re_zeta (Finset.mem_Icc.1 hk).1

theorem Zn_succ_eq_prod (m : ℕ) : Zn (m + 1) = ∏ k : Fin m, (riemannZeta (k + 1 + 1 : ℕ)).re := by
  induction m with
  | zero => simp [Zn]
  | succ m ih => rw [Zn, Finset.prod_Icc_succ_top (by omega), ← Zn, ih, Fin.prod_univ_castSucc]; rfl

/-- PAPER. P02 Section 13: `Z_n < 2.3`. -/
theorem Zn_mem (n : ℕ) : 1 ≤ Zn n ∧ Zn n < 2.3 := by
  refine ⟨one_le_Zn n, ?_⟩
  cases n with
  | zero => norm_num [Zn]
  | succ m => simpa only [Zn_succ_eq_prod, Finset.prod_range] using prod_re_zeta_lt m

@[sign] theorem Zn_pos (n : ℕ) : 0 < Zn n := one_pos.trans_le (one_le_Zn n)

/-! ## The variables `d_j` -/

/-- The weights `d^(-j)`, `d ≥ 1`. -/
private noncomputable def zetaWeight (j d : ℕ) : ℝ≥0∞ := if d = 0 then 0 else (d : ℝ≥0∞)⁻¹ ^ j

/-- `ζ(j)` in `[0, ∞]`. -/
private noncomputable def zetaVal (j : ℕ) : ℝ≥0∞ := .ofReal (riemannZeta j).re

private theorem one_le_zetaVal (hj : 2 ≤ j) : 1 ≤ zetaVal j := ENNReal.one_le_ofReal.2 (one_le_re_zeta hj)

private theorem zetaVal_ne_top : zetaVal j ≠ ∞ := ENNReal.ofReal_ne_top

private theorem zetaVal_ne_zero (hj : 2 ≤ j) : zetaVal j ≠ 0 := (one_pos.trans_le (one_le_zetaVal hj)).ne'

private theorem tsum_zetaWeight (hj : 2 ≤ j) : tsum (zetaWeight j) = zetaVal j := by
  rw [zetaVal, ofReal_zeta hj, tsum_eq_zero_add' ENNReal.summable, zetaWeight, ite_eq_left rfl, zero_add]
  refine tsum_congr fun d => ?_
  rw [zetaWeight, ite_eq_right d.succ_ne_zero, one_div, ← inv_pow, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity), ← Nat.cast_succ, ENNReal.ofReal_natCast]

private theorem zetaLaw_apply (hj : 2 ≤ j) (d : ℕ) : zetaLaw j d = zetaWeight j d * (zetaVal j)⁻¹ := by
  rw [← tsum_zetaWeight hj]
  refine PMF.weighted_apply (w := zetaWeight j) ?_ ?_ d <;> rw [tsum_zetaWeight hj]
  exacts [zetaVal_ne_zero hj, zetaVal_ne_top]

theorem zetaLaw_real (hj : 2 ≤ j) (d : ℕ) :
    (zetaLaw j).real d = if d = 0 then 0 else (d : ℝ)⁻¹ ^ j / (riemannZeta j).re := by
  rw [PMF.real, zetaLaw_apply hj, ENNReal.toReal_mul, ENNReal.toReal_inv, zetaVal,
    ENNReal.toReal_ofReal (zero_le_one.trans (one_le_re_zeta hj)), zetaWeight]
  split_ifs <;> simp [div_eq_mul_inv]

/-- `Pr[d_j > m] ≤ ∑_(d > m) d⁻²` -/
private theorem pr_zetaLaw_le_tsum (hj : 2 ≤ j) (m : ℕ) :
    (zetaLaw j).prob {d | m < d} ≤ ∑' d : ℕ, 1 / ((d + (m + 1) : ℕ) : ℝ) ^ (1 + 1) := by
  have term (d : ℕ) : (zetaLaw j).real (d + (m + 1)) ≤ 1 / ((d + (m + 1) : ℕ) : ℝ) ^ (1 + 1) := by
    rw [zetaLaw_real hj, ite_eq_right (by omega), one_div, ← inv_pow]
    exact (div_le_self (by positivity) (one_le_re_zeta hj)).trans
      (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (mod_cast by omega)) hj)
  have shift : Function.support ({d | m < d}.indicator (zetaLaw j).real) ⊆ Set.range (· + (m + 1)) := fun d hd =>
    have lt : m < d := Set.support_indicator_subset hd
    ⟨d - (m + 1), Nat.sub_add_cancel lt⟩
  calc _ = ∑' d, (zetaLaw j).real (d + (m + 1)) := by
        rw [PMF.pr_eq_tsum, ← (add_left_injective (m + 1)).tsum_eq shift]
        exact tsum_congr fun d => Set.indicator_of_mem (show m < d + (m + 1) by omega) _
    _ ≤ _ := Summable.tsum_le_tsum term ((summable_nat_add_iff (m + 1)).2 (zetaLaw j).summable_real)
        ((summable_nat_add_iff (f := fun d : ℕ => 1 / (d : ℝ) ^ (1 + 1)) (m + 1)).2 (summable_zeta le_rfl))

private theorem tsum_inv_sq_le (hm : 1 ≤ m) : ∑' d : ℕ, 1 / ((d + (m + 1) : ℕ) : ℝ) ^ (1 + 1) ≤ (m : ℝ)⁻¹ := by
  simpa [add_assoc, add_left_comm] using tsum_one_div_pow_le (c := m) (mod_cast hm) le_rfl

/-- `Pr[d₂ > y] ≤ 2 / y`, because `∑_(d > y) d⁻² ≤ 2 / y` for `y ≥ 1`. -/
private theorem tail_two {y : ℝ} (hy : 0 < y) : (zetaLaw 2).prob {d | y < d} ≤ 2 / y := by
  rcases lt_or_ge y 1 with small | large
  · exact (PMF.pr_le_one ..).trans ((one_le_div hy).2 (by linarith))
  have floor : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using large)
  have half : y / 2 ≤ ⌊y⌋₊ := by linarith [Nat.lt_floor_add_one y, Nat.one_le_cast (α := ℝ).2 floor]
  have series : ∑' d : ℕ, 1 / ((d + (⌊y⌋₊ + 1) : ℕ) : ℝ) ^ (1 + 1) ≤ 2 / y :=
    (tsum_inv_sq_le floor).trans ((inv_anti₀ (by positivity) half).trans_eq (inv_div ..))
  simp only [← Nat.floor_lt hy.le]
  exact (pr_zetaLaw_le_tsum le_rfl _).trans series

/-- The mean of `d_(j+1)` is `ζ(j) / ζ(j+1)`. -/
private theorem mean_zetaLaw (hj : 2 ≤ j) : ∑' d : ℕ, zetaLaw (j + 1) d * d = zetaVal j * (zetaVal (j + 1))⁻¹ := by
  rw [← tsum_zetaWeight hj, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun d => ?_
  rw [zetaLaw_apply (by omega), mul_right_comm, zetaWeight, zetaWeight]
  split_ifs with zero
  · simp
  · rw [pow_succ, mul_assoc _ _ (d : ℝ≥0∞), ENNReal.inv_mul_cancel (by simpa using zero) (by simp), mul_one]

/-- `d₃ ⋯ d_n` has mean `∏_j ζ(j-1) / ζ(j) ≤ ζ(2)`. -/
private theorem mean_prod (m : ℕ) :
    ∑' z : Fin m → ℕ, (∏ i : Fin m, zetaLaw (i + 3) (z i)) * (∏ i, z i : ℕ) ≤ zetaVal 2 := by
  have telescope (m : ℕ) :
      (∏ i ∈ Finset.range m, zetaVal (i + 2) * (zetaVal (i + 2 + 1))⁻¹) * zetaVal (m + 2) = zetaVal 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, mul_assoc, mul_assoc, show m + 1 + 2 = m + 2 + 1 by ring,
        ENNReal.inv_mul_cancel (zetaVal_ne_zero (by omega)) zetaVal_ne_top, mul_one, ih]
  calc _ = ∏ i : Fin m, ∑' d : ℕ, zetaLaw (i + 2 + 1) d * d := by
        simp only [Nat.cast_prod, ← Finset.prod_mul_distrib]
        exact PMF.tsum_prod fun (i : Fin m) (d : ℕ) => zetaLaw (i + 3) d * d
    _ = ∏ i ∈ Finset.range m, zetaVal (i + 2) * (zetaVal (i + 2 + 1))⁻¹ := by
        rw [Finset.prod_range]
        exact Finset.prod_congr rfl fun i _ => mean_zetaLaw (by omega)
    _ ≤ zetaVal 2 := (le_mul_of_one_le_right' (one_le_zetaVal (by omega))).trans_eq (telescope m)

/-- Sums over tuples, the first entry apart. -/
private theorem tsum_cons (F : (Fin (m + 1) → ℕ) → ℝ≥0∞) :
    ∑' z, F z = ∑' (z : Fin m → ℕ) (a : ℕ), F (Fin.cons a z) := by
  rw [← (Fin.consEquiv fun _ => ℕ).tsum_eq F, ENNReal.tsum_prod', ENNReal.tsum_comm]
  rfl

/-- Expectations of functions of `d_*`. -/
private theorem tsum_zetasLaw (m : ℕ) (F : ℕ → ℝ≥0∞) : ∑' z, zetasLaw (m + 1) z * F (∏ i, z i) =
    ∑' z : Fin m → ℕ, (∏ i : Fin m, zetaLaw (i + 2) (z i)) * F (∏ i, z i) := by
  rw [tsum_cons]
  refine tsum_congr fun z => ?_
  rw [tsum_eq_single 1 fun a ha => by simp [zetasLaw, PMF.pi_apply, Fin.prod_univ_succ, ha]]
  simp [zetasLaw, PMF.pi_apply, Fin.prod_univ_succ]

theorem zetasLaw_pos {z : Fin n → ℕ} (hz : z ∈ (zetasLaw n).support) (i : Fin n) : 1 ≤ z i ∧ (i.1 = 0 → z i = 1) := by
  have mem := PMF.mem_support_pi.1 hz i
  split_ifs at mem with first
  · simp [(PMF.mem_support_pure_iff ..).1 mem]
  · refine ⟨Nat.pos_of_ne_zero fun zero => PMF.mem_support_iff_real.1 mem ?_, fun e => (first e).elim⟩
    rw [zetaLaw_real (by omega), ite_eq_left zero]

private theorem prod_pos_of_mem_support {z} (hz : z ∈ (zetasLaw n).support) : (0 : ℝ) < (∏ i, z i : ℕ) :=
  Nat.cast_pos.2 (Finset.prod_pos fun i _ => (zetasLaw_pos hz i).1)

/-- `Pr[d_* > y] ≤ 4 / y` -/
private theorem tail_prod (hn : 2 ≤ n) {y : ℝ} (hy : 0 < y) :
    (zetasLaw n).prob {z | y < (∏ i, z i : ℕ)} ≤ 4 / y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  have given (e : ℕ) : ∑' d, zetaLaw 2 d * (if y < (d * e : ℕ) then 1 else 0) ≤ e * .ofReal (2 / y) := by
    rcases e.eq_zero_or_pos with rfl | pos
    · simp [hy.not_gt]
    have cast : (0 : ℝ) < e := Nat.cast_pos.2 pos
    simp only [Nat.cast_mul, ← div_lt_iff₀ cast, PMF.tsum_mul_ite]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul cast.le]
    exact ENNReal.ofReal_le_ofReal ((tail_two (div_pos hy cast)).trans_eq (by field_simp))
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← PMF.tsum_mul_ite,
    tsum_zetasLaw (m + 1) fun x => if y < x then 1 else 0, tsum_cons]
  calc _ ≤ ∑' z : Fin m → ℕ, (∏ i : Fin m, zetaLaw (i + 3) (z i)) * (∏ i, z i : ℕ) * .ofReal (2 / y) := by
        refine ENNReal.tsum_le_tsum fun z => ?_
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, zero_add,
          mul_comm (zetaLaw 2 _) (Finset.prod ..), mul_assoc, ENNReal.tsum_mul_left]
        exact mul_le_mul_right (given _) _
    _ ≤ zetaVal 2 * .ofReal (2 / y) := by grw [ENNReal.tsum_mul_right, mean_prod]
    _ ≤ 2 * .ofReal (2 / y) := by
        gcongr
        exact (ENNReal.ofReal_le_ofReal zeta_two_le).trans_eq (ENNReal.ofReal_ofNat 2)
    _ = _ := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
        exact congrArg _ (by ring)

/-! ## Lemma 13.2 (a): sums over sublattices -/

/-- A sum over the matrices in Hermite normal form, by their diagonals. -/
private theorem tsum_diag (G : ℕ → ℝ≥0∞) : ∑' H : {H : IMat n // IsHermiteForm H}, G H.1.det.natAbs =
    ∑' d : Fin n → ℕ, if ∀ i, 1 ≤ d i then (∏ i, d i ^ (n - 1 - i) : ℕ) * G (∏ i, d i) else 0 := by
  let fiber (d : Fin n → ℕ) := {H : IMat n | IsHermiteForm H ∧ ∀ i, H i i = d i}
  have single (H : IMat n) : {H : IMat n | IsHermiteForm H}.indicator (fun H => G H.det.natAbs) H =
      ∑' d, (fiber d).indicator (fun _ => G (∏ i, d i)) H := by
    by_cases h : IsHermiteForm H
    · have diag (i) : H i i = (H i i).toNat := (Int.toNat_of_nonneg (h.nonneg i i)).symm
      have det : H.det.natAbs = ∏ i, (H i i).toNat := by
        rw [h.det_eq, Finset.prod_congr rfl fun i _ => diag i, ← Nat.cast_prod, Int.natAbs_natCast]
      rw [Set.indicator_of_mem (by exact h), tsum_eq_single fun i => (H i i).toNat, det]
      · rw [Set.indicator_of_mem (show H ∈ fiber _ from ⟨h, diag⟩)]
      · exact fun d hd => Set.indicator_of_notMem (fun mem => hd (funext fun i => by simp [mem.2 i])) _
    · simp [fiber, h]
  have empty (d : Fin n → ℕ) (hd : ¬∀ i, 1 ≤ d i) : fiber d = ∅ :=
    Set.eq_empty_of_forall_notMem fun H h => hd fun i => mod_cast (h.1.pos i).trans_eq (h.2 i)
  rw [show (∑' H : {H : IMat n // IsHermiteForm H}, G H.1.det.natAbs) = _ from
    tsum_subtype {H : IMat n | IsHermiteForm H} fun H => G H.det.natAbs, tsum_congr single, ENNReal.tsum_comm]
  refine tsum_congr fun d => ?_
  rw [← tsum_subtype, ENNReal.tsum_set_const]
  split_ifs with hd
  · rw [encard_hnf d hd, ENat.toENNReal_coe]
  · simp [empty d hd]

/-- The sum over the diagonals, as `m^(-n) ∏ m_i^(n - i) = ∏ m_i^(-i)`. -/
private theorem tsum_hermite (f : ℕ → ℝ≥0∞) :
    ∑' H : {H : IMat n // IsHermiteForm H}, (H.1.det.natAbs : ℝ≥0∞)⁻¹ ^ n * f H.1.det.natAbs =
      ∑' d : Fin n → ℕ, (∏ i : Fin n, zetaWeight (i + 1) (d i)) * f (∏ i, d i) := by
  rw [tsum_diag fun m => (m : ℝ≥0∞)⁻¹ ^ n * f m]
  refine tsum_congr fun d => ?_
  split_ifs with hd
  · have factor (i : Fin n) : (d i ^ (n - 1 - i) : ℕ) * (d i : ℝ≥0∞)⁻¹ ^ n = zetaWeight (i + 1) (d i) := by
      have ne : d i ≠ 0 := Nat.one_le_iff_ne_zero.1 (hd i)
      rw [zetaWeight, ite_eq_right ne, Nat.cast_pow,
        congrArg ((d i : ℝ≥0∞)⁻¹ ^ ·) (show n = n - 1 - i + (i + 1) by omega),
        pow_add, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by simpa using ne) (by simp), one_pow, one_mul]
    rw [← mul_assoc, Nat.cast_prod, Nat.cast_prod, ENNReal.prod_inv_distrib fun _ _ _ _ _ => .inr (by simp),
      ← Finset.prod_pow, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => factor i]
  · obtain ⟨i, hi⟩ := not_forall.1 hd
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_left (by omega) : zetaWeight (i + 1) (d i) = 0), zero_mul]

/-- PAPER. P02 Lemma 13.2 (a). -/
theorem tsum_index (hn : 1 ≤ n) (f : ℕ → ℝ≥0∞) :
    (ENNReal.ofReal (Zn n))⁻¹ * ∑' M : Subs (integerLattice (Fin n)), (M.index : ℝ≥0∞)⁻¹ ^ n * f M.index =
      ∑' z, zetasLaw n z * ∑' d : ℕ, f ((d + 1) * ∏ i, z i) / (d + 1 : ℕ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have normalization : ENNReal.ofReal (Zn (m + 1)) = ∏ i : Fin m, zetaVal (i + 2) := by
    rw [Zn_succ_eq_prod,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => zero_le_one.trans (one_le_re_zeta (by omega))]
    rfl
  have law (z : Fin m → ℕ) :
      ∏ i : Fin m, zetaWeight (i + 1 + 1) (z i) = .ofReal (Zn (m + 1)) * ∏ i : Fin m, zetaLaw (i + 2) (z i) := by
    rw [normalization, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [zetaLaw_apply (by omega), mul_left_comm, ENNReal.mul_inv_cancel (zetaVal_ne_zero (by omega)) zetaVal_ne_top,
      mul_one]
  rw [← latM_one, tsum_subs (by simp) fun _ m => (m : ℝ≥0∞)⁻¹ ^ _ * f m, tsum_hermite, tsum_cons,
    tsum_zetasLaw m fun x => ∑' d : ℕ, f ((d + 1) * x) / (d + 1 : ℕ), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, zero_add,
    mul_comm (zetaWeight 1 _), mul_assoc, ENNReal.tsum_mul_left]
  rw [law, mul_assoc, ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.2 (Zn_pos _)).ne' ENNReal.ofReal_ne_top,
    tsum_eq_zero_add' ENNReal.summable]
  simp [zetaWeight, div_eq_mul_inv, mul_comm]

/-! ## The function `ω(τ) / τ` and its Riemann sums -/

section
variable {τ x a b : ℝ}

theorem tent_mem (τ : ℝ) : 0 ≤ tent τ ∧ tent τ ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (abs_nonneg _))⟩

theorem tent_eq_zero (h : 0 < τ) : tent τ = 0 ↔ τ ≤ 1 / 2 ∨ 2 ≤ τ := by
  rw [tent, max_eq_left_iff, sub_nonpos, le_abs', logb_le_iff_le_rpow one_lt_two h, le_logb_iff_rpow_le one_lt_two h,
    rpow_neg_one, rpow_one, one_div]

theorem tent_inv (τ : ℝ) : tent τ⁻¹ = tent τ := by rw [tent, tent, logb_inv, abs_neg]

/-- `ω` has Lipschitz constant `1` with respect to `lg τ`. -/
theorem abs_tent_mul_sub_le (hτ : 0 < τ) (hx : 0 < x) : |tent (x * τ) - tent τ| ≤ |logb 2 x| := by
  rw [tent, tent, max_comm, max_comm 0, logb_mul hx.ne' hτ.ne']
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  simpa using abs_abs_sub_abs_le_abs_sub (logb 2 x + logb 2 τ) (logb 2 τ)

/-- The function `ω(τ) / τ`. -/
private noncomputable def dens (τ : ℝ) : ℝ := tent τ / τ

/-- The value at `1`, which is the maximum (`dens_mono`, `dens_anti`), is `1`. -/
private theorem dens_one : dens 1 = 1 := by simp [dens, tent]

private theorem dens_nonneg (h : 0 ≤ τ) : 0 ≤ dens τ := div_nonneg (tent_mem τ).1 h

/-- The function vanishes below `1/2`. -/
private theorem dens_low (h : 0 ≤ τ) (h' : τ ≤ 1 / 2) : dens τ = 0 := by
  rcases h.eq_or_lt with rfl | pos
  · simp [dens]
  · rw [dens, (tent_eq_zero pos).2 (.inl h'), zero_div]

/-- The function vanishes above `2`. -/
private theorem dens_high (h : 2 ≤ τ) : dens τ = 0 := by
  rw [dens, (tent_eq_zero (by linarith)).2 (.inr h), zero_div]

private theorem dens_left (h : 1 / 2 ≤ τ) (h' : τ ≤ 1) : dens τ = (1 + (log 2)⁻¹ * log τ) / τ := by
  have pos : 0 < τ := by linarith
  have low : -1 ≤ logb 2 τ := (le_logb_iff_rpow_le one_lt_two pos).2 (by rwa [rpow_neg_one, ← one_div])
  rw [dens, tent, abs_of_nonpos (logb_nonpos one_lt_two pos.le h'), max_eq_right (by linarith), sub_neg_eq_add, logb,
    inv_mul_eq_div]

private theorem dens_right (h : 1 ≤ τ) (h' : τ ≤ 2) : dens τ = (1 + -(log 2)⁻¹ * log τ) / τ := by
  have high : logb 2 τ ≤ 1 := (logb_le_iff_le_rpow one_lt_two (by linarith)).2 (by rwa [rpow_one])
  rw [dens, tent, abs_of_nonneg (logb_nonneg one_lt_two h), max_eq_right (by linarith), logb, neg_mul, inv_mul_eq_div,
    sub_eq_add_neg]

/-- The function increases on `[0, 1]`. -/
private theorem dens_mono (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : dens a ≤ dens b := by
  rcases le_total a (1 / 2) with low | high
  · exact (dens_low ha low).trans_le (dens_nonneg (ha.trans hab))
  have a_pos : 0 < a := by linarith
  have b_pos : 0 < b := by linarith
  have log_two : 0 < log 2 := log_pos one_lt_two
  have value : log 2 + log a ≤ a := by linarith [log_le_sub_one_of_pos a_pos, log_two_lt_d9]
  have slope : b - a ≤ log b - log a := by logs [one_sub_inv_le_log_of_pos (div_pos b_pos a_pos), b - a ≤ (b - a) / b]
  have cross : (log 2 + log a) * b ≤ (log 2 + log b) * a := by nlinarith
  rw [dens_left high (hab.trans hb), dens_left (high.trans hab) hb, div_le_div_iff₀ a_pos b_pos]
  convert mul_le_mul_of_nonneg_left cross (inv_pos.2 log_two).le using 1 <;> field_simp

/-- The function decreases on `[1, ∞)`. -/
private theorem dens_anti (ha : 1 ≤ a) (hab : a ≤ b) : dens b ≤ dens a := by
  refine div_le_div₀ (tent_mem a).1 (max_le_max le_rfl ?_) (by linarith) hab
  rw [abs_of_nonneg (logb_nonneg one_lt_two ha), abs_of_nonneg (logb_nonneg one_lt_two (ha.trans hab))]
  linarith [logb_le_logb_of_le one_lt_two (by linarith) hab]

/-- An increasing function on `[0, ∞)` with values in `[0, 1]`. -/
private structure Rising (u : ℝ → ℝ) : Prop where
  mono : MonotoneOn u (Set.Ici 0)
  nonneg : ∀ τ, 0 ≤ τ → 0 ≤ u τ
  le_one : ∀ τ, 0 ≤ τ → u τ ≤ 1

private theorem Rising.integrable {u : ℝ → ℝ} (h : Rising u) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable u volume a b := (h.mono.mono fun _ hx => (le_min ha hb).trans hx.1).intervalIntegrable

/-- Riemann sums with step size `1/x`. -/
private theorem Rising.sum_sub_integral_mem {u : ℝ → ℝ} (h : Rising u) (hx : 0 < x) (N : ℕ) :
    ∑ i ∈ Finset.range N, u ((i + 1 : ℕ) / x) - x * ∫ τ in (0 : ℝ)..N / x, u τ ∈ Set.Icc 0 1 := by
  have mono : MonotoneOn (fun t => u (t / x)) (Set.Icc 0 (0 + N)) := fun a ha b hb hab =>
    h.mono (div_nonneg ha.1 hx.le) (div_nonneg hb.1 hx.le) (by gcongr)
  have integral : ∫ t in (0 : ℝ)..N, u (t / x) = x * ∫ τ in (0 : ℝ)..N / x, u τ := by
    rw [intervalIntegral.integral_comp_div _ hx.ne', smul_eq_mul, zero_div]
  have lower : ∑ i ∈ Finset.range N, u (i / x) ≤ x * ∫ τ in (0 : ℝ)..N / x, u τ := by
    simpa only [← integral, zero_add] using mono.sum_le_integral
  have upper : x * ∫ τ in (0 : ℝ)..N / x, u τ ≤ ∑ i ∈ Finset.range N, u ((i + 1 : ℕ) / x) := by
    simpa only [← integral, zero_add] using mono.integral_le_sum
  have shift : ∑ i ∈ Finset.range N, u ((i + 1 : ℕ) / x) + u ((0 : ℕ) / x) = ∑ i ∈ Finset.range N,
      u (i / x) + u (N / x) :=
    (Finset.sum_range_succ' (fun i : ℕ => u (i / x)) N).symm.trans (Finset.sum_range_succ ..)
  exact ⟨by linarith, by linarith [h.nonneg ((0 : ℕ) / x) (by positivity), h.le_one (N / x) (by positivity)]⟩

/-- The increase of `ω(τ) / τ` on `[0, τ]`. -/
private noncomputable def rise (τ : ℝ) : ℝ := dens (min τ 1)

/-- The decrease of `ω(τ) / τ` on `[0, τ]`. -/
private noncomputable def fall (τ : ℝ) : ℝ := 1 - dens (max τ 1)

private theorem dens_eq : dens = fun τ => rise τ - fall τ := funext fun τ => by
  rcases le_total τ 1 with h | h <;> simp [rise, fall, h, dens_one]

private theorem rising_rise : Rising rise where
  mono _ ha _ _ le := dens_mono (le_min ha zero_le_one) (min_le_min_right _ le) (min_le_right ..)
  nonneg _ h := dens_nonneg (le_min h zero_le_one)
  le_one _ h := (dens_mono (le_min h zero_le_one) (min_le_right ..) le_rfl).trans_eq dens_one

private theorem rising_fall : Rising fall where
  mono _ _ _ _ le := sub_le_sub_left (dens_anti (le_max_right ..) (max_le_max_right _ le)) _
  nonneg _ _ := sub_nonneg.2 ((dens_anti le_rfl (le_max_right ..)).trans_eq dens_one)
  le_one _ _ := sub_le_self _ (dens_nonneg (zero_le_one.trans (le_max_right ..)))

private theorem integrable_dens (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable dens volume a b :=
  dens_eq ▸ (rising_rise.integrable ha hb).sub (rising_fall.integrable ha hb)

private theorem integral_dens_eq_zero (hab : a ≤ b) (h : ∀ τ ∈ Set.Icc a b, dens τ = 0) : ∫ τ in a..b, dens τ = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => 0) (Set.uIcc_of_le hab ▸ h), intervalIntegral.integral_zero]

private theorem integral_dens_of_eq {c : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ τ ∈ Set.Icc a b, dens τ = (1 + c * log τ) / τ) :
    ∫ τ in a..b, dens τ = log b + c / 2 * log b ^ 2 - (log a + c / 2 * log a ^ 2) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ => log τ + c / 2 * log τ ^ 2) (fun τ hτ => ?_)
    (integrable_dens ha.le (ha.le.trans hab))
  rw [Set.uIcc_of_le hab] at hτ
  have ne : τ ≠ 0 := (ha.trans_le hτ.1).ne'
  convert (hasDerivAt_log ne).add (((hasDerivAt_log ne).pow 2).const_mul (c / 2)) using 1
  rw [h τ hτ]
  ring

private theorem integral_dens {T : ℝ} (hT : 2 ≤ T) : ∫ τ in (0 : ℝ)..T, dens τ = log 2 := by
  have log_two : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  have split (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      ∫ τ in (0 : ℝ)..c, dens τ = (∫ τ in (0 : ℝ)..b, dens τ) + ∫ τ in b..c, dens τ :=
    (intervalIntegral.integral_add_adjacent_intervals (integrable_dens le_rfl hb) (integrable_dens hb hc)).symm
  rw [split 2 T zero_le_two (by linarith), split 1 2 zero_le_one zero_le_two, split (1 / 2) 1 (by norm_num) zero_le_one,
    integral_dens_eq_zero (by norm_num) fun τ hτ => dens_low hτ.1 hτ.2,
    integral_dens_of_eq (by norm_num) (by norm_num) fun τ hτ => dens_left hτ.1 hτ.2,
    integral_dens_of_eq one_pos one_le_two fun τ hτ => dens_right hτ.1 hτ.2,
    integral_dens_eq_zero hT fun τ hτ => dens_high hτ.1, one_div, log_inv, log_one]
  field

/-- The function `ω(τ) / τ` has integral `ln 2`. -/
theorem integral_tent_div :
    IntervalIntegrable (fun τ => tent τ / τ) volume 0 2 ∧ ∫ τ in (0 : ℝ)..2, tent τ / τ = log 2 :=
  ⟨integrable_dens le_rfl zero_le_two, integral_dens le_rfl⟩

/-- `Σ(x) = ∑_(d ≥ 1) ω(d / x) / d` -/
private noncomputable def riemannSum (x : ℝ) : ℝ := ∑' d : ℕ, tent ((d + 1 : ℕ) / x) / (d + 1 : ℕ)

private theorem hasSum_riemannSum (hx : 0 < x) {N : ℕ} (hN : 2 * x ≤ N + 1) :
    HasSum (fun d : ℕ => tent ((d + 1 : ℕ) / x) / (d + 1 : ℕ))
      (∑ d ∈ Finset.range N, tent ((d + 1 : ℕ) / x) / (d + 1 : ℕ)) := by
  refine hasSum_sum_of_ne_finset_zero fun d hd => ?_
  have large : (N : ℝ) ≤ d := mod_cast not_lt.1 (Finset.mem_range.not.1 hd)
  rw [(tent_eq_zero (by positivity)).2 (.inr ((le_div_iff₀ hx).2 (by push_cast; linarith))), zero_div]

private theorem riemannSum_nonneg (x : ℝ) : 0 ≤ riemannSum x :=
  tsum_nonneg fun _ => div_nonneg (tent_mem _).1 (by positivity)

/-- `Σ(x)` differs from `ln 2` by at most `1/x`. -/
private theorem abs_riemannSum_sub_le_inv (hx : 0 < x) : |riemannSum x - log 2| ≤ x⁻¹ := by
  set N := ⌈2 * x⌉₊
  have large : 2 * x ≤ N := Nat.le_ceil _
  have sum : x * riemannSum x =
      ∑ i ∈ Finset.range N, rise ((i + 1 : ℕ) / x) - ∑ i ∈ Finset.range N, fall ((i + 1 : ℕ) / x) := by
    rw [riemannSum, (hasSum_riemannSum hx (N := N) (by linarith)).tsum_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← congrFun dens_eq, dens]
    field_simp
  have integral : log 2 = (∫ τ in (0 : ℝ)..N / x, rise τ) - ∫ τ in (0 : ℝ)..N / x, fall τ := by
    rw [← integral_dens ((le_div_iff₀ hx).2 large), dens_eq]
    exact intervalIntegral.integral_sub (rising_rise.integrable le_rfl (by positivity))
      (rising_fall.integrable le_rfl (by positivity))
  obtain ⟨rise_low, rise_high⟩ := rising_rise.sum_sub_integral_mem hx N
  obtain ⟨fall_low, fall_high⟩ := rising_fall.sum_sub_integral_mem hx N
  rw [← one_div, le_div_iff₀' hx, ← abs_of_pos hx, ← abs_mul, abs_of_pos hx, mul_sub, sum, integral, abs_le]
  constructor <;> linarith

/-- `Σ(x)` differs from `ln 2` by at most `min {1, 1/x}`: for `x < 1` only the term with `d = 1` can be nonzero. -/
private theorem abs_riemannSum_sub_le (hx : 0 < x) : |riemannSum x - log 2| ≤ min 1 x⁻¹ := by
  refine le_min ?_ (abs_riemannSum_sub_le_inv hx)
  rcases lt_or_ge x 1 with small | large
  · have first : riemannSum x = tent ((0 + 1 : ℕ) / x) := by
      rw [riemannSum, (hasSum_riemannSum hx (N := 1) (by push_cast; linarith)).tsum_eq, Finset.sum_range_one]
      simp
    obtain ⟨low, high⟩ := tent_mem ((0 + 1 : ℕ) / x)
    exact first ▸ abs_le.2 ⟨by linarith [log_two_lt_d9], by linarith [log_two_gt_d9]⟩
  · exact (abs_riemannSum_sub_le_inv hx).trans (inv_le_one_of_one_le₀ large)

end

/-! ## Lemma 13.2 (b): the constant `c_𝒲` -/

variable {X : ℝ}

private theorem ofReal_min_one (t : ℝ) :
    ENNReal.ofReal (min 1 t) = ∫⁻ u in Set.Ioc (0 : ℝ) 1, if u < t then 1 else 0 := by
  have indicator : (fun u => if u < t then 1 else 0) = (Set.Iio t).indicator (1 : ℝ → ℝ≥0∞) :=
    funext fun u => by simp [Set.indicator_apply]
  rw [indicator, lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
  rcases le_or_gt t 1 with small | large
  · have meet : Set.Iio t ∩ Set.Ioc 0 1 = Set.Ioo 0 t :=
      Set.ext fun u => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans small⟩⟩
    rw [min_eq_right small, meet, volume_Ioo, sub_zero]
  · rw [min_eq_left large.le, Set.inter_eq_right.2 fun u hu => hu.2.trans_lt large, volume_Ioc, sub_zero]

/-- `Pr[d_* > u X] ≤ min {1, 4 / (u X)}` -/
private theorem tail_prod_le_min (hn : 2 ≤ n) (hX : 0 < X) {u : ℝ} (hu : 0 < u) :
    (zetasLaw n).prob {z | u < (∏ i, z i : ℕ) / X} ≤ min 1 (4 / (u * X)) := by
  simp only [lt_div_iff₀ hX]
  exact le_min (PMF.pr_le_one ..) (tail_prod hn (mul_pos hu hX))

private theorem min_le_rpow (hX : 0 < X) {u : ℝ} (hu : 0 < u) :
    min 1 (4 / (u * X)) ≤ (4 / X) ^ (3 / 4 : ℝ) * u ^ (-(3 / 4) : ℝ) := by
  rw [rpow_neg hu.le, ← div_eq_mul_inv, ← div_rpow (by positivity) hu.le, div_div, mul_comm X]
  rcases le_total 1 (4 / (u * X)) with large | small
  · exact (min_le_left ..).trans (one_le_rpow large (by norm_num))
  · exact (min_le_right ..).trans (self_le_rpow_of_le_one (by positivity) small (by norm_num))

/-- `E min {1, d_* / X} ≤ ∫₀¹ min {1, 4 / (u X)} du ≤ X^(-1/2)` for `X ≥ 16⁴` -/
private theorem ex_min_le (hn : 2 ≤ n) (hX : 16 ^ 4 ≤ X) :
    ((zetasLaw n).expectation fun z => min 1 ((∏ i, z i : ℕ) / X)) ≤ (√X)⁻¹ := by
  have pos : 0 < X := by linarith
  have range (z : Fin n → ℕ) : min 1 ((∏ i, z i : ℕ) / X) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, min_le_left ..⟩
  have meas (t : ℝ) : Measurable fun u : ℝ => if u < t then (1 : ℝ≥0∞) else 0 :=
    .ite measurableSet_Iio measurable_const measurable_const
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← PMF.HasEx.tsum_mul_ofReal fun z => (range z).1]
  calc _ = ∫⁻ u in Set.Ioc (0 : ℝ) 1, ∑' z, zetasLaw n z * if u < (∏ i, z i : ℕ) / X then 1 else 0 := by
        rw [lintegral_tsum fun z => ((meas _).const_mul _).aemeasurable]
        exact tsum_congr fun z => by rw [ofReal_min_one, lintegral_const_mul _ (meas _)]
    _ ≤ ∫⁻ u in Set.Ioc (0 : ℝ) 1, .ofReal (min 1 (4 / (u * X))) :=
        setLIntegral_mono' measurableSet_Ioc fun u hu =>
          (PMF.tsum_mul_ite ..).trans_le (ENNReal.ofReal_le_ofReal (tail_prod_le_min hn pos hu.1))
    _ ≤ ∫⁻ u in Set.Ioc (0 : ℝ) 1, .ofReal ((4 / X) ^ (3 / 4 : ℝ) * u ^ (-(3 / 4) : ℝ)) :=
        setLIntegral_mono' measurableSet_Ioc fun u hu => ENNReal.ofReal_le_ofReal (min_le_rpow pos hu.1)
    _ = .ofReal (∫ u in (0 : ℝ)..1, (4 / X) ^ (3 / 4 : ℝ) * u ^ (-(3 / 4) : ℝ)) := by
        rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).1.const_mul _)]
        exact ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => mul_nonneg (by positivity) (rpow_nonneg hu.1.le _)
    _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (.inl (by norm_num))]
        exact ENNReal.ofReal_le_ofReal (le_of_eq_of_le (b := (4 / X) ^ (3 / 4 : ℝ) * 4) (by norm_num) (by logs))

private theorem tsum_tent_div (hX : 0 < X) {e : ℕ} (he : (0 : ℝ) < e) :
    ∑' d : ℕ, ENNReal.ofReal (tent (((d + 1) * e : ℕ) / X)) / (d + 1 : ℕ) = .ofReal (riemannSum (X / e)) := by
  have summable := (hasSum_riemannSum (div_pos hX he) ((Nat.le_ceil _).trans (lt_add_one _).le)).summable
  rw [riemannSum, ENNReal.ofReal_tsum_of_nonneg (fun _ => div_nonneg (tent_mem _).1 (by positivity)) summable]
  refine tsum_congr fun d => ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, Nat.cast_mul, div_div_eq_mul_div]

private theorem weight_ne_top (H : IMat n) : latticeWeight n H ≠ ∞ := by
  unfold latticeWeight
  split <;> simp

private theorem tsum_weight : tsum (latticeWeight n) =
    ∑' M : Subs (integerLattice (Fin n)), (M.index : ℝ≥0∞)⁻¹ ^ n * .ofReal (tent (M.index / dilation n ^ n)) := by
  have support : Function.support (latticeWeight n) ⊆ {H | IsHermiteForm H} := fun H h => by_contra fun no =>
    h (ite_eq_right no)
  rw [← latM_one, tsum_subs (by simp) fun _ m => (m : ℝ≥0∞)⁻¹ ^ n * .ofReal (tent (m / dilation n ^ n)),
    ← tsum_subtype_eq_of_support_subset support]
  refine tsum_congr fun ⟨H, (h : IsHermiteForm H)⟩ => ?_
  rw [latticeWeight, ite_eq_left h, ENNReal.ofReal_mul (by positivity), h.inv_natAbs_pow, Nat.cast_natAbs,
    abs_of_pos h.det_pos]

/-- PAPER. P02 Section 13.2: `c_𝒲` is the sum over the sublattices of `ℤ^n` of finite index. -/
theorem cW_eq_tsum : cW n = (Zn n)⁻¹ *
    (∑' M : Subs (integerLattice (Fin n)),
      ENNReal.ofReal ((M.index : ℝ)⁻¹ ^ n * tent (M.index / dilation n ^ n))).toReal := by
  rw [cW, ← ENNReal.tsum_toReal_eq weight_ne_top, tsum_weight]
  refine congrArg (_ * ENNReal.toReal ·) (tsum_congr fun M => ?_)
  have index : (0 : ℝ) < M.index := Nat.cast_pos.2 (Nat.pos_of_ne_zero M.2.2)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos index,
    ENNReal.ofReal_natCast]

private theorem abs_riemannSum_div_sub_le {z} (hz : z ∈ (zetasLaw n).support) :
    |riemannSum (dilation n ^ n / (∏ i, z i : ℕ)) - log 2| ≤ min 1 ((∏ i, z i : ℕ) / (dilation n : ℝ) ^ n) :=
  (abs_riemannSum_sub_le (div_pos (by positivity) (prod_pos_of_mem_support hz))).trans_eq (by rw [inv_div])

private theorem hasEx_riemannSum : (zetasLaw n).HasEx fun z => riemannSum (dilation n ^ n / (∏ i, z i : ℕ)) := by
  refine (PMF.HasEx.const (1 + log 2)).of_le fun z hz => ?_
  have high := (abs_le.1 ((abs_riemannSum_div_sub_le hz).trans (min_le_left ..))).2
  rwa [abs_of_nonneg (riemannSum_nonneg _), ← sub_le_iff_le_add]

private theorem inv_mul_tsum_weight (hn : 1 ≤ n) : (ENNReal.ofReal (Zn n))⁻¹ * tsum (latticeWeight n) =
    .ofReal ((zetasLaw n).expectation fun z => riemannSum (dilation n ^ n / (∏ i, z i : ℕ))) := by
  rw [tsum_weight, tsum_index hn fun m => .ofReal (tent (m / dilation n ^ n)),
    ← hasEx_riemannSum.tsum_mul_ofReal fun _ => riemannSum_nonneg _]
  exact PMF.tsum_mul_congr fun z hz => tsum_tent_div (by positivity) (prod_pos_of_mem_support hz)

/-- `c_𝒲 = E Σ(S^n / d_*)`, by part (a). -/
private theorem cW_eq_ex (hn : 1 ≤ n) :
    cW n = (zetasLaw n).expectation fun z => riemannSum (dilation n ^ n / (∏ i, z i : ℕ)) := by
  rw [← ENNReal.toReal_ofReal (PMF.ex_nonneg fun _ => riemannSum_nonneg _), ← inv_mul_tsum_weight hn, cW,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (Zn_pos n).le, ENNReal.tsum_toReal_eq weight_ne_top]

private theorem le_dilation_pow (hn : nZero ≤ n) : (2 : ℝ) ^ 20 ≤ dilation n ^ n := by logs [dilation, large_real hn]

/-- PAPER. P02 Lemma 13.2 (b). -/
theorem cW_mem (hn : nZero ≤ n) : |cW n - log 2| ≤ (√(dilation n ^ n))⁻¹ ∧ 0.69 ≤ cW n ∧ cW n ≤ 0.7 := by
  have large := le_dilation_pow hn
  have range (z : Fin n → ℕ) : min 1 ((∏ i, z i : ℕ) / (dilation n : ℝ) ^ n) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, min_le_left ..⟩
  have close : |cW n - log 2| ≤ (√(dilation n ^ n))⁻¹ :=
    calc _ = |(zetasLaw n).expectation fun z => riemannSum (dilation n ^ n / (∏ i, z i : ℕ)) - log 2| := by
          rw [cW_eq_ex (one_le_of_large hn), hasEx_riemannSum.ex_sub, PMF.ex_const]
      _ ≤ (zetasLaw n).expectation fun z => min 1 ((∏ i, z i : ℕ) / (dilation n : ℝ) ^ n) :=
          PMF.abs_ex_le_ex fun _ => abs_riemannSum_div_sub_le
      _ ≤ _ := ex_min_le (le_trans (by decide) hn) (by linarith)
  have small : (√((dilation n : ℝ) ^ n))⁻¹ ≤ 1024⁻¹ := inv_anti₀ (by norm_num) (le_sqrt_of_sq_le (by linarith))
  obtain ⟨low, high⟩ := abs_le.1 (close.trans small)
  exact ⟨close, by linarith [log_two_gt_d9], by linarith [log_two_lt_d9]⟩

/-! ## The distribution `𝒲_n` -/

/-- PAPER. P02 Definition 12.2, implicit in the print: the weights have a positive and finite sum in every dimension. -/
theorem tsum_weight_ne (hn : 1 ≤ n) : tsum (latticeWeight n) ≠ 0 ∧ tsum (latticeWeight n) ≠ ∞ := by
  constructor
  · have pos : (0 : ℤ) < dilation n := by positivity
    have hermite : IsHermiteForm ((dilation n : ℤ) • (1 : IMat n)) :=
      ⟨fun i j lt => by simp [one_apply_ne lt.ne'], fun i => by simpa using pos,
        fun i j lt => by simpa [one_apply_ne lt.ne] using pos⟩
    refine fun zero => (ENNReal.tsum_eq_zero.1 zero ((dilation n : ℤ) • 1)).not_gt ?_
    rw [latticeWeight, ite_eq_left hermite, det_smul, det_one, mul_one, Fintype.card_fin, Int.cast_pow,
      Int.cast_natCast, div_self (by positivity), ENNReal.ofReal_pos]
    simp only [tent, logb_one, abs_zero, sub_zero, zero_le_one, max_eq_right, mul_one]
    positivity
  · refine fun top => ENNReal.ofReal_ne_top ((inv_mul_tsum_weight hn).symm.trans ?_)
    rw [top, ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)]

@[sign] theorem cW_pos (hn : 1 ≤ n) : 0 < cW n := by
  rw [cW, ← ENNReal.tsum_toReal_eq weight_ne_top]
  exact mul_pos (inv_pos.2 (Zn_pos n)) (ENNReal.toReal_pos (tsum_weight_ne hn).1 (tsum_weight_ne hn).2)

theorem randomLattice_eq (n : ℕ) : randomLattice n = (WnZ n).map ratM := rfl

/-- The weights are normalized by `Z_n c_𝒲`. -/
theorem WnZ_real (hn : 1 ≤ n) (H : IMat n) : (WnZ n).real H = (latticeWeight n H).toReal / (Zn n * cW n) := by
  have total : Zn n * cW n = (tsum (latticeWeight n)).toReal := by
    rw [cW, mul_inv_cancel_left₀ (Zn_pos n).ne', ENNReal.tsum_toReal_eq weight_ne_top]
  rw [total, WnZ, PMF.real_weighted (tsum_weight_ne hn).1 (tsum_weight_ne hn).2]

theorem WnZ_real_of_isHermite (hn : 1 ≤ n) (h : IsHermiteForm H) :
    (WnZ n).real H = (H.det : ℝ)⁻¹ ^ n * tent (H.det / dilation n ^ n) / (Zn n * cW n) := by
  rw [WnZ_real hn, latticeWeight, ite_eq_left h, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (tent_mem _).1)]

/-- PAPER. P02 Section 13.2: `𝒲_n(ℒ) = m^(-n) ω(m / S^n) / (Z_n c_𝒲)` for a sublattice `ℒ` of index `m` and its Hermite
normal form `H`. -/
theorem WnZ_real_of_subs (hn : 1 ≤ n) (L : Subs (integerLattice (Fin n))) (h : IsHermiteForm H) (hnf : latI H = L.1) :
    (WnZ n).real H = (L.index : ℝ)⁻¹ ^ n * tent (L.index / dilation n ^ n) / (Zn n * cW n) := by
  have index : L.index = H.det.natAbs := by
    rw [Subs.index, ← hnf, ← latM_one, ← relIndex_latM (B := 1) (by simp), Matrix.one_mul]
  rw [WnZ_real_of_isHermite hn h, index, Nat.cast_natAbs, abs_of_pos h.det_pos]

/-- PAPER. P02 Definition 12.2: the support of `𝒲_n`, where `S^n / 2 < m < 2 S^n`. -/
theorem mem_support_WnZ (hn : 1 ≤ n) : H ∈ (WnZ n).support ↔ IsHermiteForm H ∧ InRange H := by
  rw [PMF.mem_support_iff_real]
  by_cases h : IsHermiteForm H
  · have pos : (0 : ℝ) < dilation n ^ n := by positivity
    rw [WnZ_real_of_isHermite hn h, div_ne_zero_iff, and_iff_left (mul_pos (Zn_pos n) (cW_pos hn)).ne',
      mul_ne_zero_iff_left (by positivity), Ne, tent_eq_zero (by positivity), not_or, not_le, not_le, lt_div_iff₀ pos,
      div_lt_iff₀ pos, and_iff_right h, InRange, ← Int.cast_lt (R := ℝ), ← Int.cast_lt (R := ℝ)]
    push_cast
    exact and_congr_left' ⟨fun _ => by linarith, fun _ => by linarith⟩
  · simp [WnZ_real hn, latticeWeight, h]

end Rand

end QL.P02

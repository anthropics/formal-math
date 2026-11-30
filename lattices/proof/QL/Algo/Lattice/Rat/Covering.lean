/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Smoothing.Smooth
public import QL.Algo.Lattice.Rat.Basic
import QL.Lattice.Geometry.Transference
import QL.Lattice.Gauss.Tail.Basic
import QL.Lattice.Reduce.Nearest
import QL.Num.Interval.Tactic

/-! # Banaszczyk's transference theorem for the covering radius -/

public section

namespace QL.Euclid

open Real

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L : Submodule ℤ F} {t : F}

/-- The two tail bounds that the proof adds up. -/
private theorem tails_lt {n : ℕ} (hn : 2 ≤ n) : tailFn (3 / 5) ^ n + 2 * tailFn (5 / 6) ^ n < 1 := by
  have near : tailFn (3 / 5) ≤ 0.81 := by unfold tailFn; interval
  have far : tailFn (5 / 6) ≤ 0.39 := by unfold tailFn; interval
  have square {x a : ℝ} (h0 : 0 ≤ x) (le : x ≤ a) (h1 : a ≤ 1) : x ^ n ≤ a ^ 2 :=
    (pow_le_pow_left₀ h0 le n).trans (pow_le_pow_of_le_one (h0.trans le) h1 hn)
  linarith [square (tailFn_nonneg (by norm_num)) near (by norm_num), square (tailFn_nonneg (by norm_num)) far
    (by norm_num)]

/-- `2 λ₁(L*) μ(L) ≤ n` [Ban93, Theorem 2.2]. -/
theorem covering_transference (h : IsDiscreteLattice L) (ht : t ∈ linearSpan L) :
    2 * successiveMinimum (dual L) 1 * Metric.infDist t L ≤ latticeRank L := by
  have nonneg : 0 ≤ successiveMinimum (dual L) 1 := lam_nonneg ..
  rcases le_or_gt (latticeRank L) 1 with small | large
  · have root : √(latticeRank L) ≤ 1 := sqrt_le_one.2 (mod_cast small)
    calc 2 * successiveMinimum (dual L) 1 * Metric.infDist t L ≤
      2 * successiveMinimum (dual L) 1 * (√(latticeRank L) * successiveMinimum L (latticeRank L) / 2) := by
          gcongr
          exact distanceTo_le_sqrt_mul_lam h ht
      _ = √(latticeRank L) * (successiveMinimum L (latticeRank L) * successiveMinimum (dual L) 1) := by ring
      _ ≤ 1 * latticeRank L :=
        mul_le_mul root (lam_mul_lam_one_dual_le h) (mul_nonneg (lam_nonneg ..) nonneg) zero_le_one
      _ = latticeRank L := one_mul _
  by_contra! far
  have pos : 0 < successiveMinimum (dual L) 1 := lam_pos h.isLat_dual le_rfl (by rw [h.rk_dual]; omega)
  set s := 5 / 6 * √(latticeRank L) / successiveMinimum (dual L) 1 with width
  have hs : 0 < s := by positivity
  have tails := tails_lt large
  have tail₁ := pow_nonneg (tailFn_nonneg (t := 3 / 5) (by norm_num)) (latticeRank L)
  have smooth : flatness L s ≤ tailFn (5 / 6) ^ latticeRank L / (1 - tailFn (5 / 6) ^ latticeRank L) :=
    gaussianMass_diff_le_of_le_norm h.isLat_dual (one_div_pos.2 hs) large.le h.rk_dual.le
      (by linarith [inv_sqrt_two_pi_lt]) fun y hy y0 => le_of_eq_of_le (by rw [width]; field_simp) (lam_one_le hy y0)
  have outside (y : L) : 3 / 5 * √(latticeRank L) * s ≤ ‖(y : F) + -t‖ := by
    have half : 3 / 5 * √(latticeRank L) * s = √(latticeRank L) ^ 2 / (2 * successiveMinimum (dual L) 1) := by
      rw [width]
      field_simp
      norm_num
    rw [half, sq_sqrt (by positivity), div_le_iff₀' (by positivity), ← sub_eq_add_neg]
    exact far.le.trans (mul_le_mul_of_nonneg_left (distanceTo_le y.2 t) (by positivity))
  have upper : rhoCoset s L (-t) ≤ tailFn (3 / 5) ^ latticeRank L * rhoCoset s L 0 := by
    rw [rhoCoset_zero]
    exact le_of_eq_of_le (tsum_congr fun y => (Set.indicator_of_mem (s := {x | _ ≤ ‖x‖}) (outside y) _).symm)
      (gaussianWeight_tail h hs le_rfl (by linarith [inv_sqrt_two_pi_lt]) _)
  have volume : 0 < s ^ latticeRank L / covolume L := div_pos (pow_pos hs _) h.covol_pos
  have compare := ((rhoCoset_mem_Icc h hs smooth (neg_mem ht)).1.trans upper).trans
    (mul_le_mul_of_nonneg_left (rhoCoset_mem_Icc h hs smooth (zero_mem _)).2 tail₁)
  rw [← mul_assoc, mul_le_mul_iff_left₀ volume, one_sub_div (by linarith), one_add_div (by linarith), ← mul_div_assoc,
    div_le_div_iff_of_pos_right (by linarith)] at compare
  linarith

open Matrix RatLat Submodule in
/-- The same in coordinates: if the nonzero vectors of the dual of `(ℤⁿ, H)` have squared norm at least `g`, then every
point is at squared distance at most `n² / 4g` from `ℤⁿ`. -/
theorem exists_quad_sub_le {n : ℕ} {H : Matrix (Fin n) (Fin n) ℚ} (hH : H.PosDef) {g : ℚ} (hg : 0 ≤ g)
    (long : ∀ z : Fin n → ℤ, z ≠ 0 → g ≤ quad H⁻¹ (ratV z)) (t : Fin n → ℚ) :
    ∃ y : Fin n → ℤ, g * quad H (t - ratV y) ≤ n ^ 2 / 4 := by
  rcases n.eq_zero_or_pos with rfl | pos
  · exact ⟨0, by simp [quad_apply]⟩
  obtain ⟨e, f, h⟩ := exists_emb (Fin n → ℚ) hH
  have unit : LinearIndependent ℚ (1 : Matrix (Fin n) (Fin n) ℚ).row := linearIndependent_rows_iff_isUnit.2 isUnit_one
  have indep := h.linearIndependent_iff.2 unit
  have lattice := isLat_span indep
  have rank := (isBasis_spannedLattice indep).latticeRank_eq
  have comb (V : Matrix (Fin n) (Fin n) ℚ) {x} :
      x ∈ span ℤ (Set.range fun i => e (V i)) ↔ ∃ z : Fin n → ℤ, e (ratV z ᵥ* V) = x := by
    simp only [mem_span_iff_latticePoint, latticePoint_apply, map_vecMul, castVec_apply, eq_intCast,
      Rat.cast_intCast, Int.cast_smul_eq_zsmul]
  have dual_long : √g ≤ successiveMinimum (dual (span ℤ (Set.range fun i => e ((1 : Matrix (Fin n) _ ℚ) i)))) 1 := by
    refine (le_lam_one_iff lattice.isLat_dual (lattice.dual_ne_bot (lattice.one_le_rk_iff.1 (rank.ge.trans' pos)))).2
      fun x hx x0 => ?_
    obtain ⟨z, rfl⟩ := (comb _).1 (h.span_dualRows unit ▸ hx)
    have gram : gramQ H (1 : Matrix (Fin n) _ ℚ) = H := by simp [gramQ_eq]
    rw [h.norm_eq, ← bilin_self, bilin_vecMul, gramQ_dualRows (gram.symm ▸ hH), gram, bilin_self]
    exact sqrt_le_sqrt (Rat.cast_le.2 (long z fun zero => x0 (by simp [zero])))
  have inside : e t ∈ linearSpan (span ℤ (Set.range fun i => e ((1 : Matrix (Fin n) _ ℚ) i))) := by
    rw [linearSpan, span_span_of_tower, ← vecMul_one t, map_vecMul]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
  obtain ⟨x, hx, closest⟩ := exists_closest lattice (e t)
  obtain ⟨y, rfl⟩ := (comb _).1 hx
  have bound := covering_transference lattice inside
  rw [← closest, rank, vecMul_one, norm_sub_rev, ← map_sub] at bound
  refine ⟨y, (Rat.cast_le (K := ℝ)).1 ?_⟩
  rw [Rat.cast_mul, ← h.norm_sq, ← sq_sqrt (Rat.cast_nonneg.2 hg), ← mul_pow]
  push_cast
  rw [show (n : ℝ) ^ 2 / 4 = (n / 2) ^ 2 by ring]
  gcongr
  nlinarith [norm_nonneg (e (t - ratV y))]

end QL.Euclid

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P04.Machine.Rational
import QL.Num.Logs.Basic
import QL.Text.Alg.Course.Walk
import QL.Run.Texts.Repeat
import QL.Run.Texts.Ask
import QL.Algo.Lattice.Rat.Chol
public import QL.Run.Short.Basic
public import QL.P04.Machine.Jacobi
import QL.Analysis.Matrix.Functions
import QL.Comb.List.Split

/-! # Paper 4, Appendix A.1: Jacobi's method with rounding, and what it provides -/

public section

namespace QL.P04

open Matrix Real
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] {ν μ j : ℕ} {A : Matrix ι ι ℚ} {E : Eigen ι}

/-! ## The rounding errors -/

/-- The size and the norm of `A` are small against `2^ν`; in the paper, `ln(1 + ‖A‖)` is at most a power of `n_*`. -/
structure Fits (ν : ℕ) (A : Matrix ι ι ℚ) : Prop where
  le : 64 * (Fintype.card ι + 1) ^ 3 * (frob (re A) + 1) ≤ 2 ^ (ν / 4)

/-- The error that one rotation with rounding to multiples of `2^(-μ)` can cause. -/
private noncomputable def slip (μ : ℕ) (A : Matrix ι ι ℚ) : ℝ := 8 * (Fintype.card ι / 2 ^ μ) * (frob (re A) + 1)

private theorem le_slip : 8 * (Fintype.card ι / 2 ^ μ) ≤ slip μ A :=
  le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (norm_nonneg _))

@[sign] private theorem slip_nonneg : 0 ≤ slip μ A := le_trans (by positivity) le_slip

private theorem cast_trace_sq (A : Matrix ι ι ℚ) : (((Aᵀ * A).trace : ℚ) : ℝ) = frob (re A) ^ 2 := by
  rw [cast_trace, re_mul, re_transpose, frob_sq_eq_trace]

private theorem frob_le_normExp (A : Matrix ι ι ℚ) : frob (re A) ≤ 2 ^ normExp A := by
  have trace_le : (Aᵀ * A).trace ≤ (2 ^ normExp A : ℕ) := (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.lt_size_self _).le)
  refine (le_abs_self _).trans (abs_le_of_sq ?_)
  rw [← cast_trace_sq]
  exact_mod_cast trace_le

private theorem factor_mem : (0 : ℝ) ≤ 1 - 1 / Fintype.card ι ^ 2 ∧ (1 : ℝ) - 1 / Fintype.card ι ^ 2 ≤ 1 := by
  refine ⟨sub_nonneg.2 ?_, sub_le_self _ (by positivity)⟩
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · simp [h]
  · exact div_le_one_of_le₀ (one_le_pow₀ (Nat.one_le_cast.2 h)) (by positivity)

/-- The sum of all rounding errors is at most `2^(-ν)/4`. -/
private theorem Fits.total_le (h : Fits ν A) : (rotations ν A + 1) * slip (2 * ν) A ≤ 1 / 2 ^ ν / 4 := by
  have exp_le : (normExp A : ℝ) ≤ frob (re A) ^ 2 + 1 := by
    have ceil_lt := Nat.ceil_lt_add_one (show 0 ≤ (Aᵀ * A).trace from Rat.cast_nonneg.1 (cast_trace_sq A ▸ sq_nonneg _))
    rw [← cast_trace_sq]
    exact_mod_cast (Nat.cast_le.2 (Nat.size_le.2 Nat.lt_two_pow_self)).trans ceil_lt.le
  have prec_le : ν ≤ 4 * 2 ^ (ν / 4) := by have := (ν / 4).lt_two_pow_self; omega
  have norm_le : 64 * (frob (re A) + 1) ≤ 2 ^ (ν / 4) := by logs [h.le]
  have factor_le : (ν + normExp A + 1 : ℝ) ≤ (2 ^ (ν / 4)) ^ 2 := by
    grw [exp_le, prec_le]
    logs
  have count_le : (rotations ν A + 1 : ℝ) ≤ 2 * (Fintype.card ι + 1) ^ 2 * (2 ^ (ν / 4)) ^ 2 := by
    push_cast [rotations]
    grw [factor_le]
    logs
  grw [count_le]
  unfold slip
  logs [h.le]

private theorem Fits.few (h : Fits ν A) (hj : j ≤ rotations ν A) : (j + 1) * slip (2 * ν) A ≤ 1 := by
  grw [hj, h.total_le]
  logs

variable [DecidableEq ι]

/-- PAPER. P04 Appendix A.1: the number of rotations is `O(r² (ν + ln(1 + ‖A‖)))`, for a size `r < 2^ν`. -/
theorem rotations_le (A : Matrix ι ι ℚ) (hν : 1 ≤ ν) (size : Fintype.card ι + 1 ≤ 2 ^ ν) :
    rotations ν A ≤ 4 * Fintype.card ι ^ 2 * (ν + log (1 + ‖re A‖)) := by
  have pow_le : 2 ^ normExp A ≤ 2 * ⌈(Aᵀ * A).trace⌉₊ + 1 := by
    obtain zero | pos := (normExp A).eq_zero_or_pos
    · simp [zero]
    · have half : 2 ^ (normExp A - 1) ≤ ⌈(Aᵀ * A).trace⌉₊ := Nat.lt_size.1 (Nat.sub_lt pos one_pos)
      rw [← Nat.sub_add_cancel (show 1 ≤ normExp A from pos), pow_succ]
      omega
  have ceil_le : (⌈(Aᵀ * A).trace⌉₊ : ℝ) ≤ Fintype.card ι * ‖re A‖ ^ 2 + 1 := by
    grw [← frob_sq_le, ← cast_trace_sq]
    exact_mod_cast (Nat.ceil_lt_add_one (Rat.cast_nonneg.1 (cast_trace_sq A ▸ sq_nonneg _))).le
  have norm_pos := norm_nonneg (re A)
  have exp_le : (2 : ℝ) ^ normExp A ≤ 2 * 2 ^ ν * (1 + ‖re A‖) ^ 2 := by
    have card_le : (Fintype.card ι + 1 : ℝ) ≤ 2 ^ ν := mod_cast size
    have two_le : (2 : ℝ) ≤ 2 ^ ν := le_self_pow₀ one_le_two (by omega)
    calc (2 : ℝ) ^ normExp A ≤ 2 * ⌈(Aᵀ * A).trace⌉₊ + 1 := mod_cast pow_le
      _ ≤ 2 * (2 ^ ν * ‖re A‖ ^ 2) + 2 * 2 ^ ν := by nlinarith [sq_nonneg ‖re A‖]
      _ ≤ _ := by nlinarith
  have log_le : (normExp A : ℝ) ≤ 1 + ν + 3 * log (1 + ‖re A‖) := by logs
  have log_pos : 0 ≤ log (1 + ‖re A‖) := log_nonneg (by linarith)
  have one_le : (1 : ℝ) ≤ ν := mod_cast hν
  push_cast [rotations]
  nlinarith [sq_nonneg (Fintype.card ι : ℝ)]

/-! ## The rotations -/

/-- After `j` rotations: `O` is the product of the exact rotations, and the errors are sums of rounding errors. -/
private structure Turned (μ : ℕ) (A : Matrix ι ι ℚ) (j : ℕ) (E : Eigen ι) : Prop where
  symm : E.2.IsSymm
  grid : MDen (2 ^ μ) E.1 ∧ MDen (2 ^ μ) E.2
  near : ∃ O : Matrix ι ι ℝ, Oᵀ * O = 1 ∧ frob (re E.1 - O) ≤ (j + 1) * slip μ A ∧
    frob (re E.2 - Oᵀ * re A * O) ≤ (j + 1) * slip μ A
  off : frob (off (re E.2)) ≤ (1 - 1 / Fintype.card ι ^ 2) ^ j * frob (re A) + (j + 1) * slip μ A

private theorem turned_start (hA : A.IsSymm) : Turned μ A 0 (1, roundMat μ A) := by
  have rounded : frob (re (roundMat μ A) - re A) ≤ slip μ A := by
    have := frob_roundMat_sub μ A
    have unit : (0 : ℝ) ≤ Fintype.card ι / 2 ^ μ := by positivity
    rw [← mul_div_assoc, mul_one_div] at this
    linarith [le_slip (μ := μ) (A := A)]
  refine ⟨isSymm_roundMat μ hA, ⟨.one, onGrid_roundMat _ _⟩, ⟨1, by simp, ?_, by simpa using rounded⟩, ?_⟩
  · simpa [re_one] using (norm_nonneg _).trans rounded
  · simpa using (frob_off_le_add _ (re A)).trans (add_le_add (frob_off_le _) rounded)

private theorem Turned.norm_le (h : Turned μ A j E) (few : (j + 1) * slip μ A ≤ 1) :
    ‖re E.1‖ ≤ 2 ∧ ‖re E.2‖ ≤ frob (re A) + 1 := by
  obtain ⟨O, hO, near₁, near₂⟩ := h.near
  have conj : frob (Oᵀ * re A * O) = frob (re A) := frob_conj (mul_eq_one_comm.1 hO) (re A)
  constructor
  · linarith [norm_le_insert' (re E.1) O, l2_opNorm_le_frob (re E.1 - O), l2_opNorm_orth_le hO]
  · have := frob_sub_le_add (re E.2) (Oᵀ * re A * O) 0
    rw [sub_zero, sub_zero] at this
    linarith [l2_opNorm_le_frob (re E.2)]

/-- A rounded rotation `R'` in place of the rotation `R`; orthogonal maps preserve norms. -/
private theorem Turned.turn (h : Turned μ A j E) (few : (j + 1) * slip μ A ≤ 1) {R' : Matrix ι ι ℚ} {R : Matrix ι ι ℝ}
    (hR : Rᵀ * R = 1) (close : frob (re R' - R) ≤ 5 / 2 * (Fintype.card ι / 2 ^ μ))
    (gain : frob (P04.off (Rᵀ * re E.2 * R)) ≤ (1 - 1 / Fintype.card ι ^ 2) * frob (P04.off (re E.2))) :
    Turned μ A (j + 1) (E.turn μ R') := by
  obtain ⟨O, hO, near₁, near₂⟩ := h.near
  obtain ⟨norm₁, norm₂⟩ := h.norm_le few
  have hR' : Rᵀᵀ * Rᵀ = 1 := mul_eq_one_comm.1 hR
  have unit : (0 : ℝ) ≤ Fintype.card ι / 2 ^ μ := by positivity
  have unit_le := le_slip (μ := μ) (A := A)
  have slip_le : slip μ A ≤ 1 := by nlinarith [j.cast_nonneg (α := ℝ)]
  have rounded (X : Matrix ι ι ℚ) : frob (re (roundMat μ X) - re X) ≤ Fintype.card ι / 2 ^ μ / 2 :=
    (frob_roundMat_sub μ X).trans_eq (by ring)
  have norm_R := l2_opNorm_orth_le hR
  have norm_R' : ‖re R'‖ ≤ 2 := by linarith [norm_le_insert' (re R') R, l2_opNorm_le_frob (re R' - R)]
  have norm_pos : 0 ≤ frob (re A) := norm_nonneg _
  have first : frob (re (E.turn μ R').1 - re E.1 * R) ≤ slip μ A :=
    calc _ ≤ frob (re (roundMat μ (E.1 * R')) - re (E.1 * R')) + frob (re E.1 * (re R' - R)) := by
          rw [Matrix.mul_sub, ← re_mul]
          exact frob_sub_le_add ..
      _ ≤ Fintype.card ι / 2 ^ μ / 2 + 2 * (5 / 2 * (Fintype.card ι / 2 ^ μ)) := by
          grw [rounded, frob_mul_le, norm₁, close]
      _ ≤ _ := by linarith
  have second : frob (re (E.turn μ R').2 - Rᵀ * re E.2 * R) ≤ slip μ A := by
    have moved := frob_conj_sub (re R')ᵀ Rᵀ (re E.2)
    rw [← transpose_sub, frob_transpose, l2_opNorm_transpose, l2_opNorm_transpose, transpose_transpose,
      transpose_transpose, ← re_transpose, ← re_mul, ← re_mul] at moved
    calc _ ≤ frob (re (roundMat μ (R'ᵀ * E.2 * R')) - re (R'ᵀ * E.2 * R')) +
          frob (re (R'ᵀ * E.2 * R') - Rᵀ * re E.2 * R) := frob_sub_le_add ..
      _ ≤ Fintype.card ι / 2 ^ μ / 2 + 5 / 2 * (Fintype.card ι / 2 ^ μ) * (frob (re A) + 1) * (2 + 1) := by
          grw [rounded, moved, close, norm₂, norm_R', norm_R]
      _ ≤ _ := by
          unfold slip
          linarith [mul_nonneg unit norm_pos]
  refine ⟨isSymm_roundMat μ (by simp [IsSymm, h.symm.eq, Matrix.mul_assoc]),
    ⟨onGrid_roundMat _ _, onGrid_roundMat _ _⟩, ⟨O * R, ?_, ?_, ?_⟩, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hO, Matrix.one_mul, hR]
  · have kept := (frob_mul_le' (re E.1 - O) R).trans (mul_le_of_le_one_right (norm_nonneg _) norm_R)
    rw [Matrix.sub_mul] at kept
    push_cast
    linarith [frob_sub_le_add (re (E.turn μ R').1) (re E.1 * R) (O * R)]
  · have kept := frob_conj hR' (re E.2 - Oᵀ * re A * O)
    have conj : (O * R)ᵀ * re A * (O * R) = Rᵀ * (Oᵀ * re A * O) * R := by simp only [transpose_mul, Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, transpose_transpose, ← conj] at kept
    push_cast
    linarith [frob_sub_le_add (re (E.turn μ R').2) (Rᵀ * re E.2 * R) ((O * R)ᵀ * re A * (O * R))]
  · have shrunk := mul_le_mul_of_nonneg_left h.off (factor_mem (ι := ι)).1
    have old := mul_le_of_le_one_left (show 0 ≤ (j + 1) * slip μ A from (norm_nonneg _).trans near₁)
      (factor_mem (ι := ι)).2
    rw [pow_succ _ j]
    push_cast
    linarith [frob_off_le_add (re (E.turn μ R').2) (Rᵀ * re E.2 * R)]

/-- Without an off-diagonal entry nothing is to be done. -/
private theorem Turned.stay [Enumeration ι] (h : Turned μ A j E) (e : pivot E.2 = none) : Turned μ A (j + 1) E := by
  obtain ⟨O, hO, near₁, near₂⟩ := h.near
  have pos : 0 ≤ slip μ A := slip_nonneg
  have diagonal : P04.off (re E.2) = 0 := by
    ext i j
    obtain rfl :
        i = j := by simpa using List.filter_eq_nil_iff.1 (List.argmax_eq_none.1 e) (i, j) (Enumeration.complete _)
    simp [P04.off]
  refine ⟨h.symm, h.grid, ⟨O, hO, by push_cast; linarith, by push_cast; linarith⟩, ?_⟩
  rw [diagonal, frob_zero]
  exact add_nonneg (mul_nonneg (pow_nonneg factor_mem.1 _) (norm_nonneg _)) (by positivity)

/-- The rotation that annihilates an off-diagonal entry of largest absolute value. -/
private theorem Turned.rotate [Enumeration ι] (h : Turned μ A j E) (few : (j + 1) * slip μ A ≤ 1) {x : ι × ι}
    (e : pivot E.2 = some x) : Turned μ A (j + 1) (E.turn μ (roundMat μ (rotApx μ E.2 x.1 x.2))) := by
  have hx : x.1 ≠ x.2 := by simpa using (List.mem_filter.1 (List.argmax_mem e)).2
  have largest (i j) (ne : i ≠ j) : |re E.2 i j| ≤ |re E.2 x.1 x.2| := by
    have := List.le_of_mem_argmax (a := (i, j)) (List.mem_filter.2 ⟨Enumeration.complete _, by simpa⟩) e
    rw [re_apply, re_apply]
    exact_mod_cast this
  obtain ⟨R, hR, gain, close⟩ := rotApx_spec μ h.symm hx largest
  have hr : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card_iff.2 ⟨_, _, hx⟩
  have factor_le : (1 : ℝ) - 2 / (Fintype.card ι * (Fintype.card ι - 1)) ≤ (1 - 1 / Fintype.card ι ^ 2) ^ 2 := by
    have rate : 2 * (1 / (Fintype.card ι : ℝ) ^ 2) ≤ 2 / (Fintype.card ι * (Fintype.card ι - 1)) := by logs
    nlinarith [sq_nonneg (1 / (Fintype.card ι : ℝ) ^ 2)]
  refine h.turn few hR ?_ (le_of_sq_le_sq ?_ (mul_nonneg factor_mem.1 (norm_nonneg _)))
  · grw [frob_sub_le_add _ (re (rotApx μ E.2 x.1 x.2)), frob_roundMat_sub, close]
    exact le_of_eq (by ring)
  · grw [gain, factor_le, mul_pow]

/-! ## The approximate diagonalization -/

/-- `V` is close to an orthogonal matrix `O` that makes `A` diagonal up to an error of at most `2^(-ν/8)`. This is the
form that the approximations use; the printed form follows (`conj`). -/
structure Diagonalizes (ν : ℕ) (A : Matrix ι ι ℚ) (E : Eigen ι) : Prop where
  symm : A.IsSymm
  fits : Fits ν A
  grid : MDen (2 ^ (2 * ν)) E.1
  near : ∃ O : Matrix ι ι ℝ, Oᵀ * O = 1 ∧ frob (re E.1 - O) ≤ 1 / 2 ^ ν ∧
    frob (re A - O * diagonal (fun i => (E.values i : ℝ)) * Oᵀ) ≤ 1 / 2 ^ ν

private theorem frob_sub_conj {O : Matrix ι ι ℝ} (hO : Oᵀ * O = 1) (B D : Matrix ι ι ℝ) :
    frob (B - O * D * Oᵀ) = frob (Oᵀ * B * O - D) := by
  rw [← frob_conj (O := Oᵀ) (mul_eq_one_comm.1 hO), Matrix.mul_sub, Matrix.sub_mul, transpose_transpose, conj_conj hO]

private theorem frob_conj_diagonal_le {O : Matrix ι ι ℝ} (hO : Oᵀ * O = 1) {f : ι → ℝ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i, |f i| ≤ e) : frob (O * diagonal f * Oᵀ) ≤ Fintype.card ι * e :=
  (frob_conj hO _).trans_le (frob_le_card_mul he fun i j => by
    rw [diagonal_apply]
    split_ifs
    exacts [h i, by simpa])

/-- `O(r² (ν + ln(1 + ‖A‖)))` rotations are sufficient. -/
private theorem Turned.diagonalizes (h : Turned (2 * ν) A (rotations ν A) E) (hA : A.IsSymm) (fits : Fits ν A) :
    Diagonalizes ν A E := by
  obtain ⟨O, hO, near₁, near₂⟩ := h.near
  have total := fits.total_le
  have pos : (0 : ℝ) < 1 / 2 ^ ν := by positivity
  have shrunk : (1 - 1 / (Fintype.card ι : ℝ) ^ 2) ^ rotations ν A * frob (re A) ≤ 1 / 2 ^ ν / 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · have := Fintype.card_eq_zero_iff.1 h
      rw [Subsingleton.elim (re A) 0, frob_zero, mul_zero]
      positivity
    have halved : (1 - 1 / (Fintype.card ι : ℝ) ^ 2) ^ Fintype.card ι ^ 2 ≤ 2⁻¹ := by
      have := one_sub_div_pow_le_exp_neg (n := Fintype.card ι ^ 2) (t := 1) (by exact_mod_cast Nat.one_le_pow _ _ h)
      push_cast at this
      exact this.trans (exp_neg 1 ▸ inv_anti₀ two_pos (by linarith [add_one_le_exp 1]))
    calc _ ≤ 2⁻¹ ^ (ν + normExp A + 1) * (2 : ℝ) ^ normExp A := by
          rw [rotations, pow_mul]
          exact mul_le_mul (pow_le_pow_left₀ (pow_nonneg factor_mem.1 _) halved _) (frob_le_normExp A) (norm_nonneg _)
            (by positivity)
      _ = _ := by logs
  refine ⟨hA, fits, h.grid.1, O, hO, by linarith, ?_⟩
  have off_eq : P04.off (re E.2) = re E.2 - diagonal fun i => (E.values i : ℝ) := rfl
  rw [frob_sub_conj hO]
  linarith [frob_sub_le_add (Oᵀ * re A * O) (re E.2) (diagonal fun i => (E.values i : ℝ)), off_eq ▸ h.off,
    frob_sub_comm (Oᵀ * re A * O) (re E.2)]

private theorem Eigen.posSemidef_apply (E : Eigen ι) {φ : ℚ → ℚ} (h : ∀ x, 0 ≤ φ x) :
    (re (E.apply φ)).PosSemidef := by
  rw [Eigen.apply, re_mul, re_mul, re_transpose, re_diagonal]
  exact (posSemidef_diagonal_iff.2 fun i => Rat.cast_nonneg.2 (h _)).conj _

namespace Diagonalizes

variable (h : Diagonalizes ν A E)
include h

/-- The errors `2^(-ν)`, multiplied by the size and the norm of `A`, are at most `η² ≤ η = 2^(-⌊ν/4⌋)`. -/
private theorem small : 64 * (frob (re A) + 1) * (1 / 2 ^ ν) ≤ 1 / 2 ^ (ν / 4) ∧
    64 * Fintype.card ι * ((frob (re A) + 1) * (1 / 2 ^ ν)) ≤ (1 / 2 ^ (ν / 4)) ^ 2 ∧
    64 * Fintype.card ι * ((frob (re A) + 1) * (1 / 2 ^ ν)) ≤ 1 / 2 ^ (ν / 4) := by
  logs [h.fits.le]

omit h in
/-- What the approximations use of an orthogonal matrix `O` near `V`. -/
private structure Basis (ν : ℕ) (A : Matrix ι ι ℚ) (E : Eigen ι) (O : Matrix ι ι ℝ) : Prop where
  orth : Oᵀ * O = 1
  norm_le : ‖re E.1‖ ≤ 1 + 1 / 2 ^ ν
  error : frob (re A - O * diagonal (fun i => (E.values i : ℝ)) * Oᵀ) ≤ 1 / 2 ^ ν
  values : ∀ i, |(E.values i : ℝ)| ≤ frob (re A) + 1
  applied : ∀ (φ : ℚ → ℚ) (c : ℝ), 0 ≤ c → (∀ i, |(φ (E.values i) : ℝ)| ≤ c) →
    frob (re (E.apply φ) - O * diagonal (fun i => (φ (E.values i) : ℝ)) * Oᵀ) ≤ 3 * c * (1 / 2 ^ ν)

private theorem exists_orth : ∃ O, Basis ν A E O := by
  obtain ⟨O, hO, near, err⟩ := h.near
  have le_one : (1 / 2 ^ ν : ℝ) ≤ 1 := by logs
  have norm_O := l2_opNorm_orth_le hO
  have norm_V : ‖re E.1‖ ≤ 1 + 1 / 2 ^ ν := by linarith [norm_le_insert' (re E.1) O, l2_opNorm_le_frob (re E.1 - O)]
  have norm_le_two : ‖re E.1‖ ≤ 2 := by linarith
  refine ⟨O, hO, norm_V, err, fun i => ?_, fun φ c hc hφ => ?_⟩
  · have entry := abs_le_frob (diagonal fun i => (E.values i : ℝ)) i i
    have triangle := frob_sub_le (re A) (re A - O * diagonal (fun i => (E.values i : ℝ)) * Oᵀ)
    rw [sub_sub_cancel, frob_conj hO] at triangle
    rw [diagonal_apply_eq] at entry
    linarith
  · rw [Eigen.apply, re_mul, re_mul, re_transpose, re_diagonal]
    calc _ ≤ _ := frob_conj_sub ..
      _ ≤ 1 / 2 ^ ν * c * (2 + 1) := by grw [near, (l2_opNorm_diagonal_le hc).2 hφ, norm_O, norm_le_two]
      _ = _ := by ring

theorem abs_values_le (i : ι) : |(E.values i : ℝ)| ≤ frob (re A) + 1 :=
  have ⟨_, basis⟩ := h.exists_orth
  basis.values i

/-- `V` is approximately orthogonal, and `Vᵀ A V` is diagonal up to errors of at most `2^(-ν/8)`. -/
theorem conj : frob ((re E.1)ᵀ * re E.1 - 1) ≤ 1 / 2 ^ (ν / 4) ∧
    frob ((re E.1)ᵀ * re A * re E.1 - diagonal fun i => (E.values i : ℝ)) ≤ 1 / 2 ^ (ν / 4) := by
  obtain ⟨O, hO, near, err⟩ := h.near
  have le_one : (1 / 2 ^ ν : ℝ) ≤ 1 := by logs
  have norm_V : ‖re E.1‖ ≤ 2 := h.exists_orth.elim fun _ basis => by linarith [basis.norm_le]
  have moved (G : Matrix ι ι ℝ) : frob ((re E.1)ᵀ * G * re E.1 - Oᵀ * G * O) ≤ 1 / 2 ^ ν * ‖G‖ * 3 := by
    have conj := frob_conj_sub (re E.1)ᵀ Oᵀ G
    rw [← transpose_sub, frob_transpose, l2_opNorm_transpose, l2_opNorm_transpose, transpose_transpose,
      transpose_transpose] at conj
    grw [conj, near, norm_V, l2_opNorm_orth_le hO]
    norm_num
  have first := moved 1
  grw [Matrix.mul_one, Matrix.mul_one, hO, l2_opNorm_one_le] at first
  have second : frob ((re E.1)ᵀ * re A * re E.1 - Oᵀ * re A * O) ≤ 1 / 2 ^ ν * frob (re A) * 3 := by
    grw [moved, l2_opNorm_le_frob]
  rw [frob_sub_conj hO] at err
  obtain ⟨small, -⟩ := h.small
  have pos : (0 : ℝ) ≤ 1 / 2 ^ ν := by positivity
  have scaled_pos : 0 ≤ 1 / 2 ^ ν * frob (re A) := by positivity
  exact ⟨by linarith, by grw [frob_sub_le_add _ (Oᵀ * re A * O), second, err]; linarith⟩

/-- The approximation of the positive part, which is a 1-Lipschitz function of the matrix in the Frobenius norm. -/
theorem pos : (re E.pos).PosSemidef ∧ frob (re E.pos - (re A)⁺) ≤ 1 / 2 ^ (ν / 4) := by
  obtain ⟨O, hO, -, err, bound, applied⟩ := h.exists_orth
  have norm_pos : 0 ≤ frob (re A) := norm_nonneg _
  have rounded := applied (max · 0) (frob (re A) + 1) (by linarith) fun i => by
    rw [Rat.cast_max, Rat.cast_zero]
    exact (abs_max_le_max_abs_abs ..).trans (max_le (bound i) (by simpa using (abs_nonneg _).trans (bound i)))
  have lipschitz := (frob_posPart_sub_le ((isSymm_diagonal _).conj O) (isSymm_re.2 h.symm)).trans
    ((frob_sub_comm ..).trans_le err)
  rw [((IsFrame.of_left hO).spectral rfl).posPart.eq] at lipschitz
  simp only [Rat.cast_max, Rat.cast_zero] at rounded
  refine ⟨E.posSemidef_apply fun _ => le_max_right ..,
    (frob_sub_le_add _ _ _).trans ((add_le_add rounded lipschitz).trans ?_)⟩
  have pos : (0 : ℝ) ≤ 1 / 2 ^ ν := by positivity
  linarith [h.small.1, mul_nonneg pos norm_pos]

/-- The approximation of `‖A‖`, the largest absolute value of an eigenvalue. -/
theorem norm : |E.norm - ‖re A‖| ≤ 1 / 2 ^ (ν / 4) := by
  obtain ⟨O, hO, -, err⟩ := h.near
  set B := O * diagonal (fun i => (E.values i : ℝ)) * Oᵀ with hB
  have exact : (E.norm : ℝ) = ‖B‖ := by
    rw [hB, l2_opNorm_orth_mul_mul hO hO]
    refine le_antisymm ?_
      ((l2_opNorm_diagonal_le (Rat.cast_nonneg.2 ((Finset.le_fold_max _).2 (.inl le_rfl)))).2 fun i => by
      exact_mod_cast (show _ ≤ E.norm from (Finset.le_fold_max _).2 (.inr ⟨i, Finset.mem_univ i, le_rfl⟩)))
    rcases (Finset.le_fold_max _).1 (le_refl E.norm) with h | ⟨i, -, h⟩
    · exact (Rat.cast_nonpos.2 h).trans (norm_nonneg _)
    · simpa using ((Rat.cast_le (K := ℝ)).2 h).trans
        (by simpa using abs_le_l2_opNorm (diagonal fun i => (E.values i : ℝ)) i i)
  rw [exact, abs_sub_comm]
  refine (abs_norm_sub_norm_le ..).trans ((l2_opNorm_le_frob _).trans (err.trans ?_))
  logs

/-- The approximation of the square root, by `‖S - S'‖² ≤ ‖S² - S'²‖`. -/
theorem sqrt (hA : (re A).PosSemidef) : frob (re (E.sqrt ν) - CFC.sqrt (re A)) ≤ 1 / 2 ^ (ν / 4) := by
  obtain ⟨O, hO, -, err, bound, applied⟩ := h.exists_orth
  obtain ⟨small, small_sq, small_card⟩ := h.small
  have norm_pos : 0 ≤ frob (re A) := norm_nonneg _
  have card_pos := Nat.cast_nonneg (α := ℝ) (Fintype.card ι)
  have root_le (i) : √(max (E.values i) 0 : ℚ) ≤ frob (re A) + 1 := sqrt_le_iff.2 ⟨by linarith, by
    rw [Rat.cast_max, Rat.cast_zero]
    exact max_le (by nlinarith [(abs_le.1 (bound i)).2]) (sq_nonneg _)⟩
  have rounded := applied (fun x => sqrtBelow ν (max x 0)) (frob (re A) + 1) (by linarith) fun i => by
    rw [abs_of_nonneg (Rat.cast_nonneg.2 (sqrtBelow_spec _ (le_max_right ..)).1)]
    exact (abs_sqrtBelow_sub _ (le_max_right ..)).2.trans (root_le i)
  have roots : frob (O * diagonal (fun i => (sqrtBelow ν (max (E.values i) 0) : ℝ)) * Oᵀ -
      O * diagonal (fun i => √(max (E.values i) 0 : ℚ)) * Oᵀ) ≤ Fintype.card ι * ((frob (re A) + 1) * (1 / 2 ^ ν)) := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub, mul_one_div]
    exact frob_conj_diagonal_le hO (by positivity) fun i =>
      (abs_sqrtBelow_sub _ (le_max_right ..)).1.trans (div_le_div_of_nonneg_right (root_le i) (by positivity))
  set S := O * diagonal (fun i => √(max (E.values i) 0 : ℚ)) * Oᵀ with hS
  have square : S * S = O * diagonal (fun i => max (E.values i : ℝ) 0) * Oᵀ := by
    rw [hS, conj_mul_conj hO, diagonal_mul_diagonal]
    simp
  have lipschitz := (frob_posPart_sub_le ((isSymm_diagonal _).conj O) (isSymm_re.2 h.symm)).trans
    ((frob_sub_comm ..).trans_le err)
  rw [((IsFrame.of_left hO).spectral rfl).posPart.eq, (CFC.posPart_eq_self _).2 hA.nonneg, ← square] at lipschitz
  have exact_roots : frob (S - CFC.sqrt (re A)) ≤ 1 / 2 ^ (ν / 4) / 8 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ Fintype.card ι * frob (S * S - CFC.sqrt (re A) * CFC.sqrt (re A)) := frob_sub_sq_le
          ((posSemidef_diagonal_iff.2 fun i => sqrt_nonneg _).conj O) (CFC.sqrt_nonneg (re A)).posSemidef
      _ ≤ Fintype.card ι * (1 / 2 ^ ν) := by grw [CFC.sqrt_mul_sqrt_self _ hA.nonneg, lipschitz]
      _ ≤ _ := by linarith [show 0 ≤ Fintype.card ι * (frob (re A) * (1 / 2 ^ ν)) by positivity]
  have pos : (0 : ℝ) ≤ 1 / 2 ^ (ν / 4) := by positivity
  grw [Eigen.sqrt, frob_sub_le_add _ _ (CFC.sqrt (re A)), rounded, frob_sub_le_add _ S, roots, exact_roots]
  linarith

omit h [Fintype ι] [DecidableEq ι] in
private theorem cast_proj (x : ℚ) :
    ((if 0 < x then 1 - 3 / 2 ^ ν else 0 : ℚ) : ℝ) = if 0 < x then 1 - 3 * (1 / 2 ^ ν) else 0 := by
  split_ifs <;> simp [div_eq_mul_inv]

private theorem three_mul_le_one : 3 * (1 / 2 ^ ν : ℝ) ≤ 1 := by logs [h.fits.le]

/-- `0 ⪯ P ⪯ I` holds exactly. -/
theorem proj_mem : (re (E.proj ν)).PosSemidef ∧ re (E.proj ν) ≤ 1 := by
  obtain ⟨O, -, norm_V, -⟩ := h.exists_orth
  have le_one := h.three_mul_le_one
  have pos : (0 : ℝ) ≤ 1 / 2 ^ ν := by positivity
  refine ⟨E.posSemidef_apply fun x => Rat.cast_nonneg.1 (show (0 : ℝ) ≤ _ from ?_), ?_⟩
  · rw [cast_proj x]
    split_ifs <;> linarith
  have entries : diagonal (fun i => ((if 0 < E.values i then 1 - 3 / 2 ^ ν else 0 : ℚ) : ℝ)) ≤
      (1 - 3 * (1 / 2 ^ ν) : ℝ) • 1 := by
    rw [le_iff, smul_one_eq_diagonal, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    rw [cast_proj]
    split_ifs <;> linarith
  have conj := conj_mono entries (re E.1)
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at conj
  rw [Eigen.proj, Eigen.apply, re_mul, re_mul, re_transpose, re_diagonal]
  refine conj.trans ((smul_le_smul_of_nonneg_left (mul_transpose_le _) (by linarith)).trans ?_)
  rw [smul_smul]
  refine (smul_le_smul_of_nonneg_right ?_ PosSemidef.one.nonneg).trans_eq (one_smul ..)
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) norm_V 2) (sub_nonneg.2 le_one),
    mul_nonneg pos (sq_nonneg (1 / 2 ^ ν : ℝ))]

/-- The second condition in (7.3), up to an error of at most `2^(-ν/8)`. -/
theorem trace_proj : (re A)⁺.trace - 1 / 2 ^ (ν / 4) ≤ (re A * re (E.proj ν)).trace := by
  obtain ⟨O, hO, -, err, -, applied⟩ := h.exists_orth
  obtain ⟨small, -, small_card⟩ := h.small
  have le_one := h.three_mul_le_one
  have pos : (0 : ℝ) ≤ 1 / 2 ^ ν := by positivity
  have rounded := applied (fun x => if 0 < x then 1 - 3 / 2 ^ ν else 0) 1 zero_le_one fun i => by
    rw [cast_proj]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  simp only [cast_proj] at rounded
  set B := O * diagonal (fun i => (E.values i : ℝ)) * Oᵀ with hB
  set Q := O * diagonal (fun i => if 0 < E.values i then (1 : ℝ) else 0) * Oᵀ with hQ
  have shrunk : frob (O * diagonal (fun i => if 0 < E.values i then 1 - 3 * (1 / 2 ^ ν) else 0) * Oᵀ - Q) ≤
      Fintype.card ι * (3 * (1 / 2 ^ ν)) := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    exact frob_conj_diagonal_le hO (by positivity) fun i => by split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have norm_Q : frob Q ≤ Fintype.card ι * 1 := frob_conj_diagonal_le hO zero_le_one fun i => by split_ifs <;> simp
  have exact : (B * Q).trace = B⁺.trace := by
    rw [((IsFrame.of_left hO).spectral rfl).posPart.eq, conj_mul_conj hO, diagonal_mul_diagonal]
    congr 4
    ext i
    split_ifs with h
    · rw [mul_one, max_eq_left (Rat.cast_nonneg.2 h.le)]
    · rw [mul_zero, max_eq_right (Rat.cast_nonpos.2 (not_lt.1 h))]
  have parts : |(re A)⁺.trace - B⁺.trace| ≤ Fintype.card ι * (1 / 2 ^ ν) := by
    grw [← trace_sub, abs_trace_le, frob_posPart_sub_le (isSymm_re.2 h.symm) ((isSymm_diagonal _).conj O), err]
  have left : |(re A * Q).trace - B⁺.trace| ≤ 1 / 2 ^ ν * (Fintype.card ι * 1) := by
    grw [← exact, ← trace_sub, ← Matrix.sub_mul, abs_trace_mul_le, err, norm_Q]
  have right : |(re A * re (E.proj ν)).trace - (re A * Q).trace| ≤
      frob (re A) * (3 * 1 * (1 / 2 ^ ν) + Fintype.card ι * (3 * (1 / 2 ^ ν))) := by
    grw [← trace_sub, ← Matrix.mul_sub, abs_trace_mul_le, Eigen.proj, frob_sub_le_add _ _ Q, rounded, shrunk]
  have scaled_pos : 0 ≤ frob (re A) * (1 / 2 ^ ν) := by positivity
  have card_pos : 0 ≤ (Fintype.card ι : ℝ) * (1 / 2 ^ ν) := by positivity
  have product_pos : 0 ≤ Fintype.card ι * (frob (re A) * (1 / 2 ^ ν)) := by positivity
  linarith [(abs_le.1 parts).2, (abs_le.1 left).1, (abs_le.1 right).1]

end Diagonalizes

/-! ## The text -/

private theorem rotate_sure [Enumeration ι] [Enc ι] {S : Interface} {ans : AllowedAnswers S} (h : Turned μ A j E)
    (few : (j + 1) * slip μ A ≤ 1) : (rotate μ E).Sure ans (Turned μ A (j + 1)) := by
  refine .step_bind (.step_bind ?_)
  cases found : pivot E.2
  exacts [.pure (h.stay found), .step_bind (.pure (h.rotate few found))]

theorem diagonalize_sure [Enumeration ι] [Enc ι] {S : Interface} {ans : AllowedAnswers S} (hA : A.IsSymm)
    (fits : Fits ν A) :
    (diagonalize ν A).Sure ans (Diagonalizes ν A) :=
  (Alg.Sure.forRange (Turned (2 * ν) A) (turned_start hA) fun _ lt _ h => rotate_sure h (fits.few lt.le)).mono
    fun _ h => h.diagonalizes hA fits

/-- PAPER. P04 Appendix A.1: these rotations are sufficient. The method gives `V` and a diagonal matrix `D` such that
`Vᵀ V - I` and `Vᵀ A V - D` are small, if the size and the norm of `A` are small against `2^ν`. -/
theorem diagonalize_small {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι] {S : Interface}
    {ans : AllowedAnswers S} {ν : ℕ} {A : Matrix ι ι ℚ} (hA : A.IsSymm)
    (small : 64 * (Fintype.card ι + 1) ^ 3 * (frob (re A) + 1) ≤ 2 ^ (ν / 4)) :
    (diagonalize ν A).Sure ans fun E => frob ((re E.1)ᵀ * re E.1 - 1) ≤ 1 / 2 ^ (ν / 4) ∧
      frob ((re E.1)ᵀ * re A * re E.1 - diagonal fun i => (E.values i : ℝ)) ≤ 1 / 2 ^ (ν / 4) :=
  (diagonalize_sure hA ⟨small⟩).mono fun _ h => h.conj

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {ν : Γ.ι → ℕ}
  {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)]
  [∀ i, Enc.Injective (ι i)] {A : ∀ i, Matrix (ι i) (ι i) ℚ} {E : ∀ i, Eigen (ι i)}

/-- The index set is also given by `A`; it is a hypothesis because it bounds the size of the output without `A`. -/
theorem feas_diagonalize {pace : Pace} (enum : PolyEnum Γ ι) (hν : PolyU Γ ν) (hA : Poly Γ A)
    (symm : ∀ i, (A i).IsSymm) (fits : ∀ i, Fits (ν i) (A i)) : Feas Γ ans fun i => diagonalize (ν i) (A i) := by
  have count : PolyU Γ fun i => rotations (ν i) (A i) := by poly [rotations]
  have entries := Small.matrix enum enum (Small.rat ((PBd.const 2).mul hν.bd) hν.bd)
  refine .forEach (fun i u => Turned (2 * ν i) (A i) u.length) (fun i => turned_start (symm i))
    (fun i u x v E e h => ?_) ((entries.prod entries).mono fun i E ⟨u, v, e, h⟩ => ?_) (by poly) (by poly) ?_
  · obtain ⟨rfl, lt⟩ := List.range_eq_append_cons e
    simpa using rotate_sure h ((fits i).few lt.le)
  · have count_le : u.length ≤ rotations (ν i) (A i) := by simpa using (congrArg List.length e).ge.trans' (by simp)
    obtain ⟨norm₁, norm₂⟩ := h.norm_le ((fits i).few count_le)
    have entry {X : Matrix (ι i) (ι i) ℚ} (hX : ‖re X‖ ≤ 2 * (frob (re (A i)) + 1)) (a b) : |X a b| ≤ 2 ^ ν i := by
      have := (abs_le_l2_opNorm (re X) a b).trans (hX.trans (show _ ≤ 2 ^ ν i by logs [(fits i).le]))
      rw [re_apply] at this
      exact_mod_cast this
    have : 0 ≤ frob (re (A i)) := norm_nonneg _
    exact ⟨fun a b => ⟨h.grid.1.den_le a b, entry (by linarith) a b⟩,
      fun a b => ⟨h.grid.2.den_le a b, entry (by linarith) a b⟩⟩
  · poly [rotate, Eigen.turn]

derive_poly Eigen.values

private theorem poly_apply {φ : Γ.ι → ℚ → ℚ} (hE : Poly Γ E) (hφ : Poly (Γ.all fun _ => ℚ) fun p => φ p.1 p.2.1) :
    Poly Γ fun i => (E i).apply (φ i) := by
  have enum := hE.snd.enum_of_matrix
  have values : Poly Γ fun i j => φ i ((E i).values j) := (Eigen.values.poly hE).fun_map (φ := φ) hφ
  poly [Eigen.apply]

@[poly] theorem poly_pos (hE : Poly Γ E) : Poly Γ fun i => (E i).pos := poly_apply hE (by poly)

@[poly] theorem poly_sqrt (hν : PolyU Γ ν) (hE : Poly Γ E) : Poly Γ fun i => (E i).sqrt (ν i) :=
  poly_apply hE (by poly)

@[poly] theorem poly_proj (hν : PolyU Γ ν) (hE : Poly Γ E) : Poly Γ fun i => (E i).proj (ν i) :=
  poly_apply hE (by poly)

derive_poly Eigen.norm

end QL.P04

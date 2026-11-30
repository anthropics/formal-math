/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Basic
import QL.Num.Logs.Basic
import QL.Gauss.Int.Tail
import QL.Gauss.Int.Mass
public import QL.Gauss.Subgauss.Basic

/-! # The series `S(t)` in the proof of P02 Lemma A.2 (a) -/

public section

namespace QL

open Real

variable {q t : ℝ} {k : ℕ}

/-- The term `x^(j²) cos(2π j t)` with `x = e^(-π q)`, for the index `j + 1`. -/
@[expose] noncomputable def intThetaTerm (q t : ℝ) (j : ℕ) : ℝ :=
  exp (-π * (q * (j + 1) ^ 2)) * cos (2 * π * ((j + 1) * t))

/-- `S(t) = 1 + 2 ∑_(j ≥ 1) x^(j²) cos(2π j t)` for `x = e^(-π q)`, `q = s²`. -/
@[expose] noncomputable def intTheta (q t : ℝ) : ℝ := 1 + 2 * ∑' j, intThetaTerm q t j

theorem abs_intThetaTerm_le_zero (q t : ℝ) (j : ℕ) : |intThetaTerm q t j| ≤ intThetaTerm q 0 j := by
  simp only [intThetaTerm, abs_mul, abs_exp, mul_zero, cos_zero]
  gcongr
  exact abs_cos_le_one _

private theorem exp_lt_one_of_pos (hq : 0 < q) : exp (-π * q) < 1 := exp_lt_one_iff.2 (by nlinarith [pi_pos])

theorem summable_intThetaTerm_zero (hq : 0 < q) : Summable (intThetaTerm q 0) :=
  (hasSum_exp_pow_sq (sqrt_pos.2 hq)).summable.congr fun j => by
    simp [intThetaTerm, sq_sqrt hq.le, ← exp_nat_mul, mul_assoc, mul_comm, mul_left_comm]

theorem summable_intThetaTerm (hq : 0 < q) (t : ℝ) : Summable (intThetaTerm q t) :=
  (summable_intThetaTerm_zero hq).of_norm_bounded (abs_intThetaTerm_le_zero q t)

theorem tsum_intThetaTerm_zero_le (hq : 0 < q) : ∑' j, intThetaTerm q 0 j ≤ exp (-π * q) / (1 - exp (-π * q)) := by
  simp only [intThetaTerm, mul_zero, cos_zero, mul_one]
  exact tsum_exp_le_geometric hq fun j => by nlinarith [mul_nonneg hq.le (by positivity : (0 : ℝ) ≤ j ^ 2 + j)]

theorem abs_tsum_intThetaTerm_le (hq : 0 < q) (t : ℝ) : |∑' j, intThetaTerm q t j| ≤ ∑' j, intThetaTerm q 0 j :=
  (norm_eq_abs _).ge.trans (tsum_of_norm_bounded (summable_intThetaTerm_zero hq).hasSum (abs_intThetaTerm_le_zero q t))

/-- `ρ_s(ℤ - t) = s S(t)`, by P02 Fact 2.3 (a). -/
theorem intMass_eq_intTheta (hq : 0 < q) (t : ℝ) : intMass √q t = √q * intTheta q t := by
  have hs := sqrt_pos.2 hq
  let f (z : ℤ) : ℝ := exp (-π * (q * z ^ 2)) * cos (2 * π * (z * t))
  have sf : Summable f := .of_norm_bounded (gaussSummable_int (inv_pos.2 hs) 0) fun z => by
    rw [norm_mul, norm_eq_abs, abs_exp, inv_pow, sq_sqrt hq.le, mul_comm q]
    simp only [sub_zero, div_inv_eq_mul]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  refine ((poissonSum_int hs).eq_cos t).trans (congrArg _ ((tsum_congr (g := f) fun z => ?_).trans ?_))
  · simp [f, sq_sqrt hq.le, mul_comm]
  · have sub (g : ℕ → ℤ) (hg : g.Injective) := sf.comp_injective hg
    have pos (j : ℕ) : f (j + 1) = intThetaTerm q t j := by simp [f, intThetaTerm]
    have neg (j : ℕ) : f (-(j + 1)) = intThetaTerm q t j := by simp [f, intThetaTerm, -neg_add_rev]
    rw [tsum_of_add_one_of_neg_add_one (sub _ fun _ _ => by simp) (sub _ fun _ _ => by simp), tsum_congr pos,
      tsum_congr neg, show f 0 = 1 by simp [f], intTheta]
    ring

theorem intTheta_le_zero (hq : 0 < q) (t : ℝ) : intTheta q t ≤ intTheta q 0 := by
  unfold intTheta
  linarith [(abs_le.1 (abs_tsum_intThetaTerm_le hq t)).2]

/-- `x ≤ 1 / (2k + 4)` -/
private theorem exp_le_of_log_le (h : log (2 * k + 4) / π ≤ q) : exp (-π * q) ≤ 1 / (2 * k + 4) := by logs

/-- `s ≥ 0.7` -/
theorem le_of_log_le (hk : 1 ≤ k) (h : log (2 * k + 4) / π ≤ q) : 0.49 ≤ q := le_trans (by interval) h

/-- P02 (A.1). -/
theorem intTheta_mem (hk : 1 ≤ k) (h : log (2 * k + 4) / π ≤ q) (t : ℝ) :
    1 - 1 / (k + 1) ≤ intTheta q t ∧ intTheta q t ≤ intTheta q 0 ∧ intTheta q 0 ≤ 1 + 1 / (k + 1) := by
  have hq : 0 < q := by linarith [le_of_log_le hk h]
  have base_le : exp (-π * q) ≤ 1 / (2 * k + 4) := exp_le_of_log_le h
  have series : 2 * ∑' j, intThetaTerm q 0 j ≤ 1 / (k + 1) := by
    grw [tsum_intThetaTerm_zero_le hq]
    logs [base_le, exp_lt_one_of_pos hq]
  refine ⟨?_, intTheta_le_zero hq t, by unfold intTheta; linarith⟩
  unfold intTheta
  linarith [(abs_le.1 (abs_tsum_intThetaTerm_le hq t)).1]

/-- PAPER. P02 (A.1), with the sentence before it: `ρ_s(ℤ - t) = s S(t)`, and the range of `S`. -/
theorem Draw.intMass_div_mem {k : ℕ} {s : ℝ} (hk : 1 ≤ k) (hs : 0 < s) (h : exp (-π * s ^ 2) ≤ 1 / (2 * k + 4)) :
    let S (t : ℝ) := 1 + 2 * ∑' j : ℕ, exp (-π * s ^ 2) ^ (j + 1) ^ 2 * cos (2 * π * (j + 1) * t)
    ∀ t, intMass s t = s * S t ∧ 1 - 1 / (k + 1) ≤ S t ∧ S t ≤ S 0 ∧ S 0 ≤ 1 + 1 / (k + 1) := by
  intro S t
  have series (t) : S t = intTheta (s ^ 2) t := by
    simp only [S, intTheta, intThetaTerm, ← exp_nat_mul]
    congr 3
    funext j
    push_cast
    congr 2 <;> ring
  have wide : log (2 * k + 4) / π ≤ s ^ 2 := by logs
  simp only [series]
  exact ⟨by simpa [sqrt_sq hs.le] using intMass_eq_intTheta (pow_pos hs 2) t, intTheta_mem hk wide t⟩

theorem intTheta_mem_one (hk : 1 ≤ k) (h : log (2 * k + 4) / π ≤ q) (t : ℝ) :
    1 / 2 ≤ intTheta q t ∧ intTheta q t ≤ 3 / 2 := by
  have range := intTheta_mem hk h t
  have : (1 : ℝ) / (k + 1) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast Nat.succ_le_succ hk)
  constructor <;> linarith

/-- `E e^(± 2π h (z - c) / s) ≤ 3 e^(π h²)` (P02, proof of Lemma A.2 (a)). -/
private theorem subgauss_int (hk : 1 ≤ k) (h : log (2 * k + 4) / π ≤ q) (c : ℝ) :
    PSubgaussUpTo 3 (integerGaussianAt √q c) (fun z => (z : ℝ) - c) √q := by
  have hq : 0 < q := by linarith [le_of_log_le hk h]
  refine subgaussUpTo_integerGaussianAt (sqrt_pos.2 hq) fun c' => ?_
  rw [intMass_eq_intTheta hq, intMass_eq_intTheta hq, mul_left_comm]
  gcongr
  linarith [(intTheta_mem_one hk h c).1, (intTheta_mem_one hk h c').2]

/-- By Markov's inequality, an exact sample lies outside `I` with probability at most `6 e^(-π h²)`. -/
theorem pr_integerGaussianAt_far (hk : 1 ≤ k) (h : log (2 * k + 4) / π ≤ q) {c η : ℝ} (hη : 0 ≤ η) {A : Set ℤ}
    (far : ∀ z ∈ A, η * √q ≤ |z - c|) : (integerGaussianAt √q c).prob A ≤ 6 * exp (-π * η ^ 2) := by
  have hs : 0 < √q := sqrt_pos.2 (by linarith [le_of_log_le hk h])
  exact (PMF.pr_mono _ far).trans (((subgauss_int hk h c).abs_tail hs hη).trans_eq (by ring))

end QL

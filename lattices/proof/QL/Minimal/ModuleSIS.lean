/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Minimal.Executes
import QL.Minimal.Rows

/-! # The minimal statement on Module-SIS

The algorithm is that of `QL.ModuleSIS` with `n` words for a number; it is told `n` and the shape of the matrix, and it
is run twice. -/

public section

namespace QL.Minimal

open Crypto Real Machine

variable {n d k q : ℕ}

/-- `Φ_m ≤ m` for `m ≥ 25`. -/
private theorem phi_le {m : ℝ} (hm : 25 ≤ m) : (√m + 7) ^ 2 / (2 * π) ≤ m := by
  have five : 5 ≤ √m := Real.le_sqrt_of_sq_le (by linarith)
  have square : √m ^ 2 = m := Real.sq_sqrt (by linarith)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pi_gt_three]

private theorem of_isShortSolution [NeZero n] (fits : Fits n q) (large : 25 ≤ k * n)
    {A : Fin d → Fin k → Fin n → Fin q} {y : Matrix (Fin k) (Fin n) ℤ} (h : IsShortSolution q (matrixWord n A).mat y) :
    IsShortKernelVector A (normBound n d k q) y := by
  refine ⟨h.ne_zero, fun i t => fits.coef_mulVec A y i t ▸ mem_span_iff.1 (h.kernel i) t, ?_⟩
  have factor : (√(k * n) + 7) ^ 2 / (2 * π) ≤ (k * n : ℝ) := phi_le (by exact_mod_cast large)
  have norm := h.two_le
  rw [ModuleLattices.Phi] at norm
  push_cast at norm
  exact norm.trans (mul_le_mul_of_nonneg_right factor (by positivity))

/-- ONE program, told `n = 2^a`, `d` and `k > d`, finds a short solution with probability at least `3/4`. -/
private theorem exists_solver : ∃ᵈ (P : Source) (c : ℕ), ExecutesKernelText P.long.withCoin ∧
    ∀ d k a, 1 ≤ d → d < k → 1 ≤ a → ∀ x : SISWord (2 ^ a) d k (2 ^ a), 2 ≤ x.1.mat 0 0 →
      3 / 4 ≤ outputWeight P.long [2 ^ a, d, k] (2 ^ (c * k ^ 8 * a ^ 2)) x.words
        fun y : MatrixInMemory (2 ^ a + k * 2 ^ a) k (2 ^ a) => IsShortSolution (x.1.mat 0 0) x.2.mat y.mat := by
  obtain ⟨stop, _, budgeted⟩ := exists_budgeted
  have stops := budgeted.certifies.stops
  obtain ⟨J, circuits⟩ := stops.exists_dgsJobs
  have samples : QL.Samples (dgsDraw J) := circuits.samples stops
  let ι := {p : ℕ × ℕ × ℕ // 1 ≤ p.2.1 ∧ p.2.1 < p.2.2}
  let Γ := shapeCtx (ι := ι) 16 (·.1.1) (·.1.2.1) (·.1.2.2)
  have prompt := SIS.prompt_of (Γ := Γ) stops samples shape_degree shape_degree shape_rows shape_columns shape_bits
    (·.1.2.1) (·.1.2.2)
    (shape_pow.of_le fun p => Nat.pow_le_pow_right two_pos (budgetExp_succ_le (p.1.2.1.trans_lt p.1.2.2)))
  obtain ⟨s, c, runs⟩ := exists_conducts_shape (prompt_twice prompt)
  have wide {d k} (hd : 1 ≤ d) (hk : d < k) (a) : (k + 1) ^ 2 * (2 ^ a + 2) ^ 2 ≤ s.words [2 ^ a, d, k] := by
    calc _ ≤ (2 ^ a + d + k + 2) ^ 2 * (2 ^ a + d + k + 2) ^ 2 := by gcongr <;> grind
      _ ≤ _ := (pow_add ..).ge.trans (runs ⟨(a, d, k), hd, hk⟩).1
  have text : ExecutesKernelText s.long.withCoin :=
    have ⟨δ, performs⟩ := performsTold_sisText budgeted circuits
    ⟨budgeted.choices, δ, inferInstance, _, ModuleLattices.quickWidths, sameText_long s, fun d hd k hk a =>
      have ⟨_, run, _⟩ := (runs ⟨(a, d, k), hd, hk⟩).2
      performs hd hk run (wide hd hk a)⟩
  refine ⟨s, c, text, fun d k a hd hk ha x hq => ?_⟩
  obtain ⟨_, run, time⟩ := (runs ⟨(a, d, k), hd, hk⟩).2
  have space := wide hd hk a
  have input : 2 ^ a * (1 + d * k * 2 ^ a) ≤ s.words [2 ^ a, d, k] := by
    refine le_trans ?_ space
    generalize 2 ^ a = n
    calc n * (1 + d * k * n) ≤ n * (1 + k * k * n) := by gcongr
      _ ≤ _ := by ring_nf; omega
  have output : matrixBits (2 ^ a + k * 2 ^ a) k (2 ^ a) ≤ 64 * s.words [2 ^ a, d, k] := by
    refine (Nat.mul_assoc ..).trans_le (Nat.mul_le_mul_left 64 (le_trans ?_ space))
    generalize 2 ^ a = n
    ring_nf
    omega
  obtain ⟨sure, fail⟩ := SIS.sisText_spec stops samples Nat.one_le_two_pow hd hk x input hq rfl
  exact three_quarters_le run (time ha (hd.trans hk.le) hk.le) output sure fail

/-- Module-SIS in quantum time `2^(c k⁸ lg² n)` for `n ≥ 32`, by ONE program, which executes `SIS.sisText`. Nothing is
assumed. -/
theorem exists_kernelFinder : ∃ᵈ (P : Source) (c : ℕ), ExecutesKernelText P.long.withCoin ∧
    ∀ d ≥ 1, ∀ k > d, ∀ a, 32 ≤ 2 ^ a → ∀ q ≤ 2 ^ 2 ^ a, normBound (2 ^ a) d k q < q →
      QuantumProgram.SolvesEveryInstance P.long.withCoin (moduleSIS (2 ^ a) d k q (normBound (2 ^ a) d k q))
        [2 ^ a, d, k] (2 ^ (c * k ^ 8 * a ^ 2)) := by
  obtain ⟨P, c, text, solves⟩ := exists_solver
  refine ⟨P, c, text, fun d hd k hk a degree q high above A => ?_⟩
  have ha : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have fits : Fits (2 ^ a) q := fits_of_le Nat.one_le_two_pow high
  have large : 25 ≤ k * 2 ^ a := le_trans (by omega) (Nat.le_mul_of_pos_left (2 ^ a) (by omega))
  have low : 2 ≤ q := by
    have size : (25 : ℝ) ≤ k * (2 ^ a : ℕ) := by exact_mod_cast large
    have nonneg : 0 ≤ normBound (2 ^ a) d k q := by unfold normBound; positivity
    have pos : 1 ≤ q := by exact_mod_cast nonneg.trans_lt above
    have power : (1 : ℝ) ≤ (q : ℝ) ^ (d / k : ℝ) := Real.one_le_rpow (by exact_mod_cast pos) (by positivity)
    have : (2 : ℝ) ≤ q := by
      unfold normBound at above
      nlinarith
    exact_mod_cast this
  have found := solves d k a hd hk ha (modulusWord _ q, matrixWord _ A)
    (fits.mat_modulusWord.ge.trans' (by exact_mod_cast low))
  rw [fits.mat_modulusWord] at found
  have short := found.trans (outputWeight_mono fun y => of_isShortSolution fits large)
  classical
  exact (short.trans' (by norm_num)).trans_eq (successProb_winScore P.long _ _ A
    (input := writeModulusAndMatrix (2 ^ a))
    (win := fun A y => IsShortKernelVector A (normBound (2 ^ a) d k q) (read (2 ^ a + k * 2 ^ a) y))).symm

end QL.Minimal

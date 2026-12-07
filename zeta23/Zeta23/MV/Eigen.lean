/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

import Zeta23.MV.Quadratic
import Zeta23.MV.EigenIdentity

/-!
# MV steps 2–3 — the Preissmann–Lévêque eigen-identity and the eigenvalue bound

* `eigen_identity` (arXiv:2203.14950 Lemma 2.1): pure Finset algebra
  over ℂ + partial fractions + the conjugate eigen-relation; the `−iμ` cross piece dies under
  `Re` — the cancellation at the heart of Montgomery–Vaughan.
* `eigen_bound`: with `c = √δ`, summing the identity over `m` for a unit
  eigenvector and inserting `spacing_sq` (≤ 9) and `Uform_le` (≤ 73):
  `μ² ≤ 9 + 2·73 = 155 ≤ 13²`.
-/

noncomputable section
open Real Finset Complex
open scoped BigOperators ComplexConjugate

namespace Zeta23
namespace MV

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {freq δ : ι → ℝ}

/-- **Step 3, eigenvalue bound**: every eigenvalue of the normalized matrix
(`c = √δ`) with a unit eigenvector has `|μ| ≤ 13`. -/
theorem eigen_bound (h : Adm freq δ) (u : ι → ℂ) (hu : ∑ n, ‖u n‖ ^ 2 = 1) (μ : ℝ)
    (heig : ∀ m, ∑ n ∈ Finset.univ.erase m,
        ((Real.sqrt (δ m) * Real.sqrt (δ n) / (freq m - freq n) : ℝ) : ℂ) * u n
          = (μ : ℂ) * Complex.I * u m) :
    |μ| ≤ 13 := by
  classical
  set c : ι → ℝ := fun r => Real.sqrt (δ r) with hc
  have hcpos : ∀ r, 0 < c r := fun r => Real.sqrt_pos.2 (h.pos r)
  have hid := eigen_identity' h.inj c hcpos u μ heig
  have hsumid : μ ^ 2
      = (∑ m, ∑ n ∈ Finset.univ.erase m, (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2)
        + 2 * ∑ m, ∑ n ∈ Finset.univ.erase m,
            c m ^ 3 * c n * (u m * conj (u n)).re / (freq m - freq n) ^ 2 := by
    rw [← mul_one (μ ^ 2), ← hu, Finset.mul_sum]
    simp_rw [hid]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hS : (∑ m, ∑ n ∈ Finset.univ.erase m,
      (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2) ≤ 9 := by
    calc ∑ m, ∑ n ∈ Finset.univ.erase m, (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2
        = ∑ m, ∑ n ∈ Finset.univ.erase m, (δ n * ‖u n‖ ^ 2) * (δ m / (freq n - freq m) ^ 2) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by
            rw [hc]; simp only [mul_pow, Real.sq_sqrt (h.pos m).le, Real.sq_sqrt (h.pos n).le,
              show (freq m - freq n) ^ 2 = (freq n - freq m) ^ 2 by ring]; ring
      _ = ∑ n, (δ n * ‖u n‖ ^ 2) * ∑ m ∈ Finset.univ.erase n, δ m / (freq n - freq m) ^ 2 := by
          rw [sum_erase_comm]; exact Finset.sum_congr rfl fun n _ => (Finset.mul_sum ..).symm
      _ ≤ ∑ n, (δ n * ‖u n‖ ^ 2) * (9 / δ n) :=
          Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (h.spacing_sq n)
            (mul_nonneg (h.pos n).le (sq_nonneg _))
      _ = ∑ n, 9 * ‖u n‖ ^ 2 :=
          Finset.sum_congr rfl fun n _ => by have := (h.pos n).ne'; field_simp
      _ = 9 := by rw [← Finset.mul_sum, hu, mul_one]
  have hT : |∑ m, ∑ n ∈ Finset.univ.erase m,
      c m ^ 3 * c n * (u m * conj (u n)).re / (freq m - freq n) ^ 2| ≤ 73 := by
    have hper : ∀ m n : ι, |c m ^ 3 * c n * (u m * conj (u n)).re / (freq m - freq n) ^ 2|
        ≤ δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * ‖u m‖ * ‖u n‖ / (freq m - freq n) ^ 2 := fun m n => by
      have hre : |(u m * conj (u n)).re| ≤ ‖u m‖ * ‖u n‖ := by
        simpa [norm_mul, RCLike.norm_conj] using Complex.abs_re_le_norm (u m * conj (u n))
      have hcube : c m ^ 3 = δ m * Real.sqrt (δ m) := by
        rw [hc, show Real.sqrt (δ m) ^ 3 = Real.sqrt (δ m) ^ 2 * Real.sqrt (δ m) by ring,
          Real.sq_sqrt (h.pos m).le]
      have hnn : (0 : ℝ) ≤ δ m * Real.sqrt (δ m) * Real.sqrt (δ n) := by
        have := (h.pos m).le; have := (h.pos n).le; positivity
      rw [abs_div, abs_of_nonneg (sq_nonneg (freq m - freq n)), abs_mul, hcube, hc, abs_of_nonneg hnn]
      calc δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * |(u m * conj (u n)).re| / (freq m - freq n) ^ 2
          ≤ δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * (‖u m‖ * ‖u n‖) / (freq m - freq n) ^ 2 := by gcongr
        _ = _ := by ring
    calc |∑ m, ∑ n ∈ Finset.univ.erase m,
          c m ^ 3 * c n * (u m * conj (u n)).re / (freq m - freq n) ^ 2|
        ≤ ∑ m, ∑ n ∈ Finset.univ.erase m,
            |c m ^ 3 * c n * (u m * conj (u n)).re / (freq m - freq n) ^ 2| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ Uform freq δ (fun r => ‖u r‖) :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => hper m n
      _ ≤ 73 * ∑ n, ‖u n‖ ^ 2 := Uform_le h _ fun _ => norm_nonneg _
      _ = 73 := by rw [hu, mul_one]
  nlinarith [hsumid, hS, (abs_le.1 hT).2, abs_nonneg μ, sq_abs μ]

end MV
end Zeta23

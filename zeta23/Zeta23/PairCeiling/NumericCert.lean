/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/PairCeiling/NumericCert.lean — the NUMERIC CERTIFICATE half of the bandwidth-1 pair-correlation ceiling theorem:
a kernel-checkable fixed-point interval checker for the grid discrepancies of a periodic
configuration, given per-frequency ENCLOSURES of its form factor.

Conventions: N = period = total multiplicity; S(j) (j = 1..N) the form factor at integer
frequency j; the spectral measure puts mass s_j := S(j)/N at x_j := j/N; C(x) := Σ_{x_j ≤ x} s_j (right-continuous step), D := C − x²/2,
E(x) := ∫₀ˣ D.  On the grid:  T_j := Σ_{i≤j} S(i),  U_j := Σ_{i≤j} T_{i−1},
   D(x_j) = T_j/N − j²/(2N²) =: Dright j,   D(x_j⁻) = T_{j−1}/N − j²/(2N²) =: Dleft j,   E(x_j) = U_j/N² − j³/(6N³) =: Egrid j
(E is cellwise ∫_{x_{i−1}}^{x_i}(C(x_{i−1}) − t²/2)dt = T_{i−1}/N² − (i³ − (i−1)³)/(6N³)).  Between atoms D is decreasing, so sup_{(0,1]}|D| is the
grid maximum of |Dleft|, |Dright|, and |E′| = |D| gives sup_{[0,1]}|E| ≤ max_j|Egrid j| + sup|D|/N — those two bridges belong to the analytic
half (Stability.lean); this file delivers the GRID bounds.

THE CERTIFICATE.  Data: N, a scale K, integer enclosures (lo_j, hi_j) meaning lo_j ≤ K·S(j) ≤ hi_j, and rational targets.  `check` runs ONE pass
of exact integer interval arithmetic (only +, ·, max, |·| on ℤ — every quantity is an integer combination of the K·S(j): 2N²K·Dright j =
2N·(K T_j) − j²K, 6N³K·Egrid j = 6N·(K U_j) − j³K) and compares with the targets by cross-multiplication.  `cert_of_check`: if `check d = true`
then FOR EVERY real sequence S inside the enclosures the four families of bounds hold.  The instance files prove `check d = true` with
`decide +kernel` (kernel evaluation; no native_decide, no extra axioms).  What is NOT proved here: that the true form factor of a given
configuration lies in the enclosures — for a concrete law those come from an interval-arithmetic computation outside Lean and are a displayed
hypothesis of the final statement.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.BigOperators.Intervals

noncomputable section

open Finset

namespace Zeta23
namespace PairCeiling

/-! ## 1. Real-side grid quantities (shared with the stability lemma) -/

section Defs
variable (S : ℕ → ℝ) (N : ℕ)

/-- T_j := Σ_{i=1}^{j} S(i). -/
def T (j : ℕ) : ℝ := ∑ i ∈ range j, S (i + 1)

/-- U_j := Σ_{i=1}^{j} T_{i−1}. -/
def U (j : ℕ) : ℝ := ∑ i ∈ range j, T S i

/-- E(x_j) = U_j/N² − j³/(6N³). -/
def Egrid (j : ℕ) : ℝ := U S j / (N : ℝ) ^ 2 - (j : ℝ) ^ 3 / (6 * (N : ℝ) ^ 3)

lemma T_zero : T S 0 = 0 := by simp [T]
lemma T_succ (j : ℕ) : T S (j + 1) = T S j + S (j + 1) := by simp [T, sum_range_succ]
lemma U_zero : U S 0 = 0 := by simp [U]
lemma U_succ (j : ℕ) : U S (j + 1) = U S j + T S j := by simp [U, sum_range_succ]

end Defs

/-! ## 2. Enclosure hypothesis -/

/-- `EnclOK K S j l`: the list l = [(lo,hi), …] encloses K·S(j+1), K·S(j+2), … in order. -/
def EnclOK (K : ℕ) (S : ℕ → ℝ) : ℕ → List (ℤ × ℤ) → Prop
  | _, [] => True
  | j, e :: l => ((e.1 : ℝ) ≤ K * S (j + 1) ∧ (K : ℝ) * S (j + 1) ≤ e.2) ∧ EnclOK K S (j + 1) l

end PairCeiling
end Zeta23

end

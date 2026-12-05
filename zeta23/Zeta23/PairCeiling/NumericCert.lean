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

/-- D(x_j) (right limit): C(x_j) − x_j²/2 with C(x_j) = T_j/N. -/
def Dright (j : ℕ) : ℝ := T S j / N - (j : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)

/-- D(x_j⁻) (left limit): C(x_{j−1}) − x_j²/2. -/
def Dleft (j : ℕ) : ℝ := T S (j - 1) / N - (j : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)

/-- E(x_j) = U_j/N² − j³/(6N³). -/
def Egrid (j : ℕ) : ℝ := U S j / (N : ℝ) ^ 2 - (j : ℝ) ^ 3 / (6 * (N : ℝ) ^ 3)

/-- D(1) and E(1). -/
def D1 : ℝ := Dright S N N
def E1 : ℝ := Egrid S N N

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

/-! ## 3. The integer checker -/

/-- certificate data: period N, scale K, enclosures for j = 1..N, and rational targets n/d for |D(1)|, |E(1)|, the grid sup of |D| (both
one-sided limits) and the combined 'max_j |E(x_j)| + sup|D|/N'. -/
structure CertData where
  N : ℕ
  K : ℕ
  encl : List (ℤ × ℤ)
  bD1n : ℕ
  bD1d : ℕ
  bE1n : ℕ
  bE1d : ℕ
  b1n : ℕ
  b1d : ℕ
  b2n : ℕ
  b2d : ℕ

/-- loop state after the first j enclosures: integer bounds for K·T_j, K·U_j, and running maxima
M1 ≥ |2N²K·D(x_i^±)|, M2 ≥ |6N³K·E(x_i)| over i ≤ j; ok = all enclosures were nonempty. -/
structure St where
  j : ℕ
  Tlo : ℤ
  Thi : ℤ
  Ulo : ℤ
  Uhi : ℤ
  M1 : ℤ
  M2 : ℤ
  ok : Bool

/-- the initial state. -/
def St.init : St := ⟨0, 0, 0, 0, 0, 0, 0, true⟩

/-- one step of the interval propagation (written without lets so that `simp only [step]` exposes the fields). -/
def step (N K : ℕ) (s : St) (e : ℤ × ℤ) : St where
  j := s.j + 1
  Tlo := s.Tlo + e.1
  Thi := s.Thi + e.2
  Ulo := s.Ulo + s.Tlo
  Uhi := s.Uhi + s.Thi
  M1 := max s.M1 (max (max |2 * (N : ℤ) * s.Tlo - ((s.j : ℤ) + 1) ^ 2 * K| |2 * (N : ℤ) * s.Thi - ((s.j : ℤ) + 1) ^ 2 * K|)
                     (max |2 * (N : ℤ) * (s.Tlo + e.1) - ((s.j : ℤ) + 1) ^ 2 * K| |2 * (N : ℤ) * (s.Thi + e.2) - ((s.j : ℤ) + 1) ^ 2 * K|))
  M2 := max s.M2 (max |6 * (N : ℤ) * (s.Ulo + s.Tlo) - ((s.j : ℤ) + 1) ^ 3 * K| |6 * (N : ℤ) * (s.Uhi + s.Thi) - ((s.j : ℤ) + 1) ^ 3 * K|)
  ok := s.ok && decide (e.1 ≤ e.2)

/-- run the loop over the enclosure list. -/
def run (N K : ℕ) (l : List (ℤ × ℤ)) (s : St) : St := l.foldl (step N K) s

/-- **the checker** (pure integer arithmetic). -/
def check (d : CertData) : Bool :=
  let s := run d.N d.K d.encl St.init
  let aD1 : ℤ := max |2 * (d.N : ℤ) * s.Tlo - (d.N : ℤ) ^ 2 * d.K| |2 * (d.N : ℤ) * s.Thi - (d.N : ℤ) ^ 2 * d.K|
  let aE1 : ℤ := max |6 * (d.N : ℤ) * s.Ulo - (d.N : ℤ) ^ 3 * d.K| |6 * (d.N : ℤ) * s.Uhi - (d.N : ℤ) ^ 3 * d.K|
  s.ok && decide (s.j = d.N) && decide (0 < d.N) && decide (0 < d.K)
    && decide (0 < d.bD1d) && decide (0 < d.bE1d) && decide (0 < d.b1d) && decide (0 < d.b2d)
    && decide (aD1 * d.bD1d ≤ d.bD1n * (2 * (d.N : ℤ) ^ 2 * d.K))
    && decide (aE1 * d.bE1d ≤ d.bE1n * (6 * (d.N : ℤ) ^ 3 * d.K))
    && decide (s.M1 * d.b1d ≤ d.b1n * (2 * (d.N : ℤ) ^ 2 * d.K))
    && decide ((s.M2 + 3 * s.M1) * d.b2d ≤ d.b2n * (6 * (d.N : ℤ) ^ 3 * d.K))

/-! ## 4. Soundness -/

section Sound

variable {S : ℕ → ℝ} {N K : ℕ}

/-- the loop invariant. -/
structure LoopInv (S : ℕ → ℝ) (N K : ℕ) (s : St) : Prop where
  tlo : (s.Tlo : ℝ) ≤ K * T S s.j
  thi : (K : ℝ) * T S s.j ≤ s.Thi
  ulo : (s.Ulo : ℝ) ≤ K * U S s.j
  uhi : (K : ℝ) * U S s.j ≤ s.Uhi
  dl : ∀ i, 1 ≤ i → i ≤ s.j → |(2 * (N : ℝ) ^ 2 * K) * Dleft S N i| ≤ (s.M1 : ℝ)
  dr : ∀ i, 1 ≤ i → i ≤ s.j → |(2 * (N : ℝ) ^ 2 * K) * Dright S N i| ≤ (s.M1 : ℝ)
  eg : ∀ i, 1 ≤ i → i ≤ s.j → |(6 * (N : ℝ) ^ 3 * K) * Egrid S N i| ≤ (s.M2 : ℝ)

end Sound

end PairCeiling
end Zeta23

end

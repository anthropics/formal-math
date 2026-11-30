/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Notions
public import PaperDefs.P04
public import PaperDetails.P04.Programs

/-! Paper 4 in detail: the two reductions as algorithms, the programs that implement them, and the remarks.

Theorems 6.3 and 7.15 and Remark 7.17 speak of Algorithms 5.5, 6.2, 7.11 and 7.14, which compute with real numbers and
exact samples and are written out in `P04/`: `Numbers`, `States`, `Algorithms`, `Estimates`, `Choices`, `Reductions`.
Where a step chooses an object without saying how (a reduced basis, an approximate square root, `Z` or `Σ`, …, and in
Proposition A.1 the matrix of step 3 of Algorithm 7.11), every object with the printed properties is allowed; such
choices exist (`ChoicesExist` in `P04/Choices`, which contains Proposition 7.3 for the operators that occur).
Proposition A.1 has programs whose output has the law of the output of these algorithms (`P04/Programs`); under
(Large rank) the programs of Theorems 1.2 and 1.3 are such programs. Remark 7.17 is conditional on a question of Bost,
as in the paper.
Differences from the print: `docs/departures.md`. -/

@[expose] public section

namespace QL.P04

open Common Real
open Euclid (minNormalizedDet smoothingParameter successiveMinimum)

/-! ## Theorems 1.2 and 1.3 by the two reductions -/

/-- Theorem 1.2, with the sentences of Section 1.1 on every oracle and on the second reduction: `λ₁(L) ≤ d` or
`λ₁(L) > C √k n T₀ (T₀/α)^(1/k) d` is decided in time `(n (ln n)^k)^C` times a polynomial in the length of the input. -/
def Theorem_1_2_detailed : Prop := ∀ c ≥ 1, ∃ (program : OracleProgram) (C : ℕ), ∀ x : Parameters, x.Bounded c →
  let T₀ := log x.n + √(x.k * log (log x.n))
  x.DecidesOneSided program C (x.n * log x.n ^ x.k) (fun L d => successiveMinimum L 1 ≤ d)
    (fun L d => C * √x.n * x.factor T₀ * d < successiveMinimum L 1) (2 / 3) (2 / 3) ∧
  x.BySecond program C (x.n * log x.n ^ x.k) T₀

/-- Theorem 1.3, likewise (the first case for every oracle), by the first reduction: `nd_min(L) ≤ d` or
`nd_min(L) > C √(kn) T₀ (T₀/α)^(1/k) d` is decided in time `n^(Ck)` times a polynomial in the length of the input. -/
def Theorem_1_3_detailed : Prop := ∀ c ≥ 1, ∃ (program : OracleProgram) (C : ℕ), ∀ x : Parameters, x.Bounded c →
  let T₀ := log x.n + √(x.k * log x.n)
  x.DecidesOneSided program C (x.n ^ x.k) (fun L d => minNormalizedDet L ≤ d)
    (fun L d => C * x.factor T₀ * d < minNormalizedDet L) (2 / 3) (2 / 3) ∧
  x.ByFirst program C (x.n ^ x.k) T₀

/-- Theorem 7.15 for the numbers, `T₀` and time of Theorem 1.2 (see Section 1.1): if `n > C (ln n + k ln ln n)`, then
`λ₁(L) ≤ d` or `nd_min(L) > C √(kn) T₀ (T₀/α)^(1/k) d` is decided, with probability at least `0.9` in the first case
(for every test) and `0.8` in the second. -/
def Statement_secondReduction_detailed : Prop := ∀ c ≥ 1, ∃ (program : OracleProgram) (C : ℕ), ∀ x : Parameters,
  x.Bounded c → C * (log x.n + x.k * log (log x.n)) < x.n →
  let T₀ := log x.n + √(x.k * log (log x.n))
  x.DecidesOneSided program C (x.n * log x.n ^ x.k) (fun L d => successiveMinimum L 1 ≤ d)
    (fun L d => C * x.factor T₀ * d < minNormalizedDet L) 0.9 0.8

/-- The number that the algorithm of Theorem 1.2 is told lies between the printed `n (ln n)^k` and its eighth power. -/
def Statement_toldNumber : Prop := ∀ n ≥ (3 : ℕ), ∀ k : ℕ,
  (n * log n ^ k : ℝ) ≤ (n * Nat.clog 2 n ^ k : ℕ) ∧ (n * Nat.clog 2 n ^ k : ℕ) ≤ (n * log n ^ k : ℝ) ^ 8

/-- Remark 1.5 for Theorem 1.2, by a bound of that order for reverse Minkowski: `√(ln n)` for `ln n` in `T₀`. -/
def Theorem_1_2_sharper : Prop := ∀ c ≥ 1, ∃ (program : OracleProgram) (C : ℕ), ∀ x : Parameters, x.Bounded c →
  let T₀ := √(log x.n) + √(x.k * log (log x.n))
  x.DecidesOneSided program C (x.n * log x.n ^ x.k) (fun L d => successiveMinimum L 1 ≤ d)
    (fun L d => C * √x.n * x.factor T₀ * d < successiveMinimum L 1) (2 / 3) (2 / 3) ∧
  x.BySecond program C (x.n * log x.n ^ x.k) T₀ (sharp := true)

/-- Remark 1.5 for Theorem 1.3, likewise. -/
def Theorem_1_3_sharper : Prop := ∀ c ≥ 1, ∃ (program : OracleProgram) (C : ℕ), ∀ x : Parameters, x.Bounded c →
  let T₀ := √(log x.n) + √(x.k * log x.n)
  x.DecidesOneSided program C (x.n ^ x.k) (fun L d => minNormalizedDet L ≤ d)
    (fun L d => C * x.factor T₀ * d < minNormalizedDet L) (2 / 3) (2 / 3) ∧
  x.ByFirst program C (x.n ^ x.k) T₀ (sharp := true)

/-- Remark 7.16 for Theorem 1.2: without `k, m, p, 1/α ≤ n^c`, with an absolute `C`, `T₀ = ln n + √λ` and time
`e^(Cλ)` times a polynomial in the length of the input. -/
def Theorem_1_2_general : Prop := ∃ (program : OracleProgram) (C : ℕ), ∀ x : Parameters,
  let lambda := log (x.n * x.k * log (4 / x.α)) + x.k * log (logb 2 (4 * x.n * x.k / x.α)) + log (x.m * x.p)
  x.DecidesOneSided program C (exp lambda) (fun L d => successiveMinimum L 1 ≤ d)
    (fun L d => C * √x.n * x.factor (log x.n + √lambda) * d < successiveMinimum L 1) (2 / 3) (2 / 3) ∧
  x.BySecond program C (exp lambda) (log x.n + √lambda)

/-- Remark 7.16 for Theorem 1.3, likewise. -/
def Theorem_1_3_general : Prop := ∃ (program : OracleProgram) (C : ℕ), ∀ x : Parameters,
  let lambda := x.k * log (x.n * x.k * log (4 / x.α)) + log (x.m * x.p)
  x.DecidesOneSided program C (exp lambda) (fun L d => minNormalizedDet L ≤ d)
    (fun L d => C * x.factor (log x.n + √lambda) * d < minNormalizedDet L) (2 / 3) (2 / 3) ∧
  x.ByFirst program C (exp lambda) (log x.n + √lambda)

/-! ## The two reductions for general parameters

The assertions stand in `P04/Reductions`. They are stated for all numbers `P`: for those of Definition 3.7 and also for
the smaller number `T₁` of `sharp = true`, which gives Remark 1.5. -/

/-- Theorem 6.3: the count, (a) and (b) for Algorithm 6.2, with the estimates of Definition 5.3. -/
def Theorem_6_3 : Prop := ∀ [Enc ℝ] (P : Par) (test : RandomFunction P.Asked fun _ => Bool),
  P.FirstReduction (P.estimateLaw (P.oracle test)) (1 / P.p ≤ LWETest.advantage test.test P.α)

/-- Theorem 7.15: the counts, (a) and (b) for Algorithm 7.14, likewise. -/
def Theorem_7_15 : Prop := ∀ [Enc ℝ] (P : Par) (test : RandomFunction P.Asked fun _ => Bool),
  P.SecondReduction (P.estimateLaw (P.oracle test)) (1 / P.p ≤ LWETest.advantage test.test P.α)

/-- Remark 7.17: if Bost's question has a positive answer, the promise `nd_min(L) ≤ d` suffices in Theorem 7.15 (a). -/
def Theorem_7_15_densest : Prop := BostMultiplicativity → ∀ [Enc ℝ] (P : Par)
    (test : RandomFunction P.Asked fun _ => Bool),
  P.SecondReductionDensest (P.estimateLaw (P.oracle test))

/-- Proposition A.1 for Theorem 6.3: a program in place of Algorithm 6.2 for which (a) and (b) hold, in time polynomial
in `m_*`, `1/ε` and the length of the input. The count is stated of the algorithm (`InPlaceOf`). -/
def Proposition_A_1_first : Prop := ∃ (program : OracleProgram) (C : ℕ), ∀ (x : Parameters) (lg : ℕ),
  let P := x.par lg
  P.Fine → P.LargeRank → x.ImplementsFirst program C (P.ms + 2 ^ lg) lg

/-- Proposition A.1 for Theorem 7.15, likewise; Remark 7.17 holds for the same program. -/
def Proposition_A_1_second : Prop := ∃ (program : OracleProgram) (C : ℕ), ∀ (x : Parameters) (lg : ℕ),
  let P := x.par lg
  P.Coarse → P.LargeRank → x.ImplementsSecond program C (P.ms + 2 ^ lg) lg

/-! ## The smoothing parameter -/

/-- Corollary 8.4: with the number `C`, the factor `γ` and the time of Theorem 1.3, and for `0 < ε ≤ 1/2`,
`η_ε(L') ≤ s` or `η_ε(L') > 2 γ (10 (ln n + 2) + √(ln(1/ε))) s` is decided. The program `first` is that of
Theorem 1.3, by the first reduction, with the same `C`; one program serves all `ε`. -/
def Corollary_8_4_detailed : Prop := ∀ c ≥ 1, ∃ (first program : OracleProgram) (C : ℕ), ∀ x : Parameters, x.Bounded c →
  let γ := C * x.factor (log x.n + √(x.k * log x.n))
  x.DecidesOneSided first C (x.n ^ x.k) (fun L d => minNormalizedDet L ≤ d) (fun L d => γ * d < minNormalizedDet L)
    (2 / 3) (2 / 3) ∧ x.ByFirst first C (x.n ^ x.k) (log x.n + √(x.k * log x.n)) ∧
  ∀ (basis : RatMatrix x.n x.n) (s : ℚ), HasIndependentColumns basis → 0 < s →
    x.HaltsInTime program C (x.n ^ x.k) basis s ∧ ∀ ε, 0 < ε → ε ≤ 1 / 2 → ∀ test, x.Distinguishes test →
      (smoothingParameter ε (latticeOf basis) ≤ s → x.Answers program C (x.n ^ x.k) basis s test true (2 / 3)) ∧
      (2 * γ * (10 * (log x.n + 2) + √(log (1 / ε))) * s < smoothingParameter ε (latticeOf basis) →
        x.Answers program C (x.n ^ x.k) basis s test false (2 / 3))

/-! ## Encryption -/

/-- Remark 1.5 for Corollary 1.4 (b): factor `C n (ln n)^(1 + 1/c₀)`. -/
def Corollary_1_4b_sharper : Prop := ∀ c ≥ 1, ∀ c₀ ≥ 1,
  EncryptionFromGapSVP c (largestExponent c₀) fun n => n * log n ^ (1 + 1 / c₀ : ℝ)

end QL.P04

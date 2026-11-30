/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P03

/-! Paper 3, Theorem 5.1: programs that run a distinguisher and are not told the bound for the number of runs. -/

@[expose] public section

namespace QL.P03

open QL.Common Crypto Matrix MeasureTheory Real Filter

variable {𝒢 : GateSet} {n k p : ℕ}

/-- On the input `x` the program halts within `(|x| + u + p + 2)^C` steps, whatever the oracle and the coin answer. If
the oracle runs `D` on points of the grid `(2^(-p) ℤ/ℤ)ⁿ`, there are at most `u^C` runs, and the law of the output
(`none`: no output) satisfies `Φ`. Queries, answers and output have `(|x| + 2)^e` words; the program is not told `u`. -/
def RunsDistinguisher {X Y : Type} [Enc X] [Enc Y] (P : OracleProgram) (e C u : ℕ) (x : X) (n p : ℕ)
    (D : QuantumCircuit 𝒢.Gate) (Φ : PMF (Option Y) → Prop) : Prop :=
  let width := 64 * (bitSize x + 2) ^ e
  let time := (bitSize x + u + p + 2) ^ C
  let told := [(wordsOf x).length]
  HaltsWith (oracleAndCoin width) P told time (wordsOf x) ∧
    ∀ K : AnswerLaw width, Obeys K (asOracle (circuitAnswer D (digits (n := n) (N := 2 ^ p) p))) →
      let probability := K.law.prob (m := width) P told time (wordsOf x)
      probability (·.side.base.log.length ≤ u ^ C) = 1 ∧ ∃ μ, Φ μ ∧ ∀ y, probability (Says ·.out y) = μ (some y)

/-- Theorem 5.1 (c). Given the bit string `w`, `τ'² ≤ r²` and approximations within `2^(-h)` of the coordinates of
`λ + e`, which are any measurable function of this point, the program returns the integers `⟪λ, d_j⟫` for the columns
`d_j` of `S`, except with probability `10⁻⁴`; `failure x` bounds the probability of failure on the input `x`. -/
def DecodesUntold (P : OracleProgram) (e C u : ℕ) (B : RatMatrix n n) (p : ℕ) (D : QuantumCircuit 𝒢.Gate) (r : ℝ)
    (S : RatMatrix n k) (w : List Bool) (h : ℕ) : Prop :=
  ∀ τ'2 : ℚ, 0 < τ'2 → √τ'2 ≤ r → ∀ l ∈ latticeOf B, ∀ approximation : (Fin n → ℝ) → RatVector n,
    (∀ x, MeasurableSet (approximation ⁻¹' {x})) → (∀ z i, |approximation z i - z i| ≤ 2⁻¹ ^ h) →
    ∃ failure : RatVector n → ENNReal,
      (∀ x, RunsDistinguisher P e C u (w, τ'2, x) n p D fun μ : PMF (Option (Fin k → ℤ)) =>
        μ.toOuterMeasure {o | ¬∃ y ∈ o, ∀ j, (y j : ℝ) = inner ℝ l (toSpace (S.col j))} ≤ failure x) ∧
      ∫⁻ e, failure (approximation (l.ofLp + e)) ∂Measure.pi (fun _ => realGaussian √τ'2) ≤ .ofReal 1e-4

end QL.P03

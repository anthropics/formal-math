/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P04
public import PaperDetails.P04.Reductions

/-! Paper 4: programs that are told the length of the input only, with the time as a formula; what it means that such a
program implements Algorithm 6.2 or 7.14 (Proposition A.1). -/

@[expose] public section

namespace QL.P04.Parameters

open Crypto Common Real
open Euclid (minNormalizedDet successiveMinimum)

variable (x : Parameters) (program : OracleProgram) (C : ℕ) (base : ℝ) (basis : RatMatrix x.n x.n) (d : ℚ)

/-- The number of bits of queries, answers and output: whole 64-bit words, more than enough for the `m (kn + 1)`
residues of a query. -/
def queryBits : ℕ := 64 * (x.m + x.k * x.n + x.q.size + 2) ^ 3

/-- The time `base^C (s + 2)^C` for this input of `s` bits. -/
noncomputable def timeBound : ℝ := base ^ C * (bitSize (x.input basis d) + 2) ^ C

/-- The program halts within that time, whatever the oracle answers. It is told the number of words of the input
only. -/
def HaltsInTime : Prop := ∀ steps : ℕ, x.timeBound C base basis d ≤ steps →
  HaltsWith (oracleAndCoin x.queryBits) program [(wordsOf (x.input basis d)).length] steps (wordsOf (x.input basis d))

/-- With the test as its oracle, it gives this answer within that time with at least this probability. -/
def Answers (test : LWETest (x.k * x.n) x.m x.q) (answer : Bool) (probability : ℝ) : Prop :=
  ∀ steps : ℕ, x.timeBound C base basis d ≤ steps → ∀ oracle : AnswerLaw x.queryBits,
    Obeys oracle (asOracle test) → .ofReal probability ≤ oracle.law.prob (m := x.queryBits) program
      [(wordsOf (x.input basis d)).length] steps (wordsOf (x.input basis d)) (Says ·.out answer)

/-- On every basis and every `d > 0` the program halts in time. It answers `true` if `yes` holds, with every test, and
`false` if `no` holds and the test has advantage at least `1/p`, with at least these probabilities. -/
def DecidesOneSided (yes no : Submodule ℤ (EuclideanSpace ℝ (Fin x.n)) → ℝ → Prop) (whenYes whenNo : ℝ) : Prop :=
  ∀ (basis : RatMatrix x.n x.n) (d : ℚ), HasIndependentColumns basis → 0 < d →
    x.HaltsInTime program C base basis d ∧ ∀ test,
      (yes (latticeOf basis) d → x.Answers program C base basis d test true whenYes) ∧
      (no (latticeOf basis) d → x.Distinguishes test → x.Answers program C base basis d test false whenNo)

/-- The numbers of Section 3 for `ε = 2^(-lg)`; `sharp` is for Remark 1.5. Section 3 allows `n = 2`, which (Large rank)
excludes. -/
noncomputable def par (lg : ℕ) (sharp : Bool := false) : Par :=
  ⟨x.k, x.m, x.p, x.n, x.q, x.α, lg, x.positive.1, x.positive.2.1, x.positive.2.2, Nat.le_of_succ_le x.rank, x.modulus,
    x.rate.1, x.rate.2, sharp⟩

/-- With the test as its oracle, the program stands in place of `algorithm`: for some `allowed` laws of the answers to
its calls, the algorithm ends after at most `N` calls and rounds of loops, and the program gives each answer with at
least, hence with exactly, the probability with which the algorithm gives it. The count is one of the algorithm; of the
program, only the law of the output and the time are stated. -/
def InPlaceOf (test : LWETest (x.k * x.n) x.m x.q) {S : Interface} (algorithm : Alg S Bool)
    (allowed : ∀ q, PMF (S.Answer q) → Prop) (N : ℕ) : Prop :=
  ∃ K, AnsweredAs algorithm K allowed ∧ AtMost algorithm (.fresh K) N ∧
    ∀ answer, x.Answers program C base basis d test answer (algorithm.chance (.fresh K) {answer})

/-- The program implements the first reduction: (a) and (b) of Theorem 6.3 hold for it, and on every basis and every
`d > 0` it stands in place of Algorithm 6.2 on rational data. The laws `pick` of the choices may depend on the input, as
the precision in Appendix A does, but not on the test. -/
def ImplementsFirst (lg : ℕ) (sharp : Bool := false) : Prop :=
  let P := x.par lg sharp
  x.DecidesOneSided program C base (fun L d => minNormalizedDet L ≤ d)
    (fun L d => P.γ * d < minNormalizedDet L) 0.9 0.9 ∧
  ∀ (basis : RatMatrix x.n x.n) (d : ℚ), HasIndependentColumns basis → 0 < d → ∃ (ch : Choices ℚ x.n) (pick : _),
    ch.Fine ∧ ∀ test, x.InPlaceOf program C base basis d test (fine (P := P) basis.transpose d)
      (P.Approximates (P.oracle fun y => (test y).map some) ch pick) (2 ^ lg)

/-- Likewise for the second reduction: (a) and (b) of Theorem 7.15, Remark 7.17, and Algorithm 7.14 with the tolerances
of Appendix A.3 in the case (Dual); the laws `third` of step 3 of Algorithm 7.11 do not depend on the test either. -/
def ImplementsSecond (lg : ℕ) (sharp : Bool := false) : Prop :=
  let P := x.par lg sharp
  x.DecidesOneSided program C base (fun L d => successiveMinimum L 1 ≤ d)
    (fun L d => P.γ * d < minNormalizedDet L) 0.9 0.8 ∧
  (BostMultiplicativity →
    x.DecidesOneSided program C base (fun L d => minNormalizedDet L ≤ d)
      (fun L d => P.γ * d < minNormalizedDet L) 0.9 0.8) ∧
  ∀ (basis : RatMatrix x.n x.n) (d : ℚ), HasIndependentColumns basis → 0 < d →
    ∃ (ch : Choices ℚ x.n) (pick : _) (third : _), ch.Coarse P 0.8 P.eps ∧ ∀ test,
      x.InPlaceOf program C base basis d test (coarseText (P := P) basis.transpose d)
        (P.ApproximatesRung (P.oracle fun y => (test y).map some) ch pick third) (2 ^ lg)

/-- By the first reduction (Section 1.1, proof of Theorem 1.3): if (Large rank) holds for `ε = M^(-22k)`, then `γ` is at
most the approximation factor, and the program implements this reduction. -/
def ByFirst (T₀ : ℝ) (sharp : Bool := false) : Prop := ∀ lg,
  let P := x.par lg sharp
  P.Fine → P.LargeRank → P.γ ≤ C * x.factor T₀ ∧ x.ImplementsFirst program C base lg sharp

/-- By the second reduction (Section 1.1, proof of Theorem 1.2): if (Large rank) holds for `ε = M^(-20) W^(-2k)`, then
`√n γ` is at most the approximation factor, and the program implements this reduction. -/
def BySecond (T₀ : ℝ) (sharp : Bool := false) : Prop := ∀ lg,
  let P := x.par lg sharp
  P.Coarse → P.LargeRank → √x.n * P.γ ≤ C * √x.n * x.factor T₀ ∧ x.ImplementsSecond program C base lg sharp

end QL.P04.Parameters

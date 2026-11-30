/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Lemmas.GoodString
public import QLStatement.P03.PartOne

/-! TRUSTED. Paper 3: sentences of the abstract, of the overview and of Section 5.1 on Part 1. Nothing is assumed. -/

public section

namespace QL.P03

open QL.Common Real Matrix P02.End Filter

/-- The samplers that Proposition 11.7 describes: the output lies in `L'`, and for a string that is good for `D` its law
is within statistical distance `1/40` of `D_((L', Γ), κ)`. -/
@[expose] def samplerLaws [Reals] {n p : ℕ} (D : Grid p n → PMF Bool) : Laws ⟨Str n p, fun _ => RatVector n⟩ := fun s =>
  {μ | (∀ d ∈ μ.support, ∃ x, d = s.pointOf x) ∧ (s.Good D → μ.totalVariation s.gauss ≤ 1 / 40)}

variable (G : Type) [Gates G] [Gates.Matrices G] [Enc G]

/-- No assumption. P03 abstract: a dual vector of norm at most `c √(log n) / τ` yields a distinguisher. The advantage of
the circuit that `M` computes is inverse polynomial, if `p` exceeds `lg ‖Bᵀ d‖₁` by `O(log n)`. -/
@[expose] def ConverseShort (M : Crypto.Prog Empty Empty) (C : ℕ) : Prop :=
  ∃ D : ∀ n, RatMatrix n n → RatVector n → ℕ → QuantumCircuit G,
    FPBy M C (fun z : Σ n, RatMatrix n n × RatVector n × ℕ => (z.2.1, z.2.2.1, unary z.2.2.2))
      (fun z => D z.1 z.2.1 z.2.2.1 z.2.2.2) ∧
    ∀ n (B : RatMatrix n n) (d : RatVector n) (p : ℕ) (c τ : ℝ), HasIndependentColumns B → 0 < τ →
      ShortDual B (c * √(log n) / τ) d →
      4 * (π * (∑ i, |(Bᵀ *ᵥ d) i| : ℚ) + 4) * n ^ (π * c ^ 2) ≤ 2 ^ p → IsTest (D n B d p) (n * p) ∧
        ∃ acc, Tests (D n B d p) (fun y => List.ofFn (vecBits p y)) acc ∧
          1 / (4 * n ^ (π * c ^ 2)) ≤ advantage B p τ acc

/-- No assumption; range `CvpParams C`. P03 Section 5.1: search SVP, within the factor of Corollary 12.1, reduces to
decision LWE and to distinguishing encryptions in Regev's cryptosystem; on the quantum machine (over `G`:
`SvpOverGates`). `P` is the program for LWE and `P'` that for encryptions; `Q`, `c`, `e`, `Q₁`, `Q₂` as in
`CvpFromLWE`. -/
@[expose] def SvpFromTests (P P' : QRunner) (C : ℕ) (Q : PolyOracleProgram) (e : ℕ) (Q₁ Q₂ : PolyOracleProgram) :
    Prop :=
  ∃ (_ : Reals) (_ : Means) (_ : P02.Prep.Angles) (_ : Draw.Reals) (_ : P02.Reals) (c : ℕ),
  QuickCvp Crypto.Gate ∧ c ≤ C ∧ FixedBy Crypto.Gate Q c e ∧ P02.TowerBy Q₁ Q₂ ∧
  ∀ (n m q : ℕ) [NeZero m] [NeZero q] (α2 δ : ℚ) (D : QuantumCircuit G), CvpParams C n m q α2 δ →
    let u := cvpTime m α2 δ
    let b := betaSq c m α2 δ
    (∀ (g : ℕ) [NeZero g], BreaksLWE n m q g √α2 δ D →
      P.Solves u ((n, m, q, g, α2, δ), D) (SVP n (cvpFactor C n m √α2 δ)) (1 - 2⁻¹ ^ n) ∧
      ∀ B, HasIndependentColumns B → P.FollowsOver (2⁻¹ ^ m) D u (((n, m, q, g, α2, δ), D), B)
        (viaKeys Crypto.Gate Q e α2 δ b (thenShortest (P02.small₁ Q₁ n m q b b.sqrt (δ / 4) B)) g)) ∧
    (BreaksRegev n m q √α2 (2 * δ + 2 * hashErr n m q) D →
      P'.Solves u ((n, m, q, α2, δ), D) (SVP n (cvpFactor C n m √α2 δ)) (1 - 2⁻¹ ^ n) ∧
      ∀ B, HasIndependentColumns B → P'.FollowsOver (2⁻¹ ^ m) D u (((n, m, q, α2, δ), D), B)
        (viaViews Crypto.Gate Q e α2 δ b (thenShortest (P02.small₁ Q₁ n m q b b.sqrt (δ / 4) B))))

/-- No assumption; range `CvpParams C`. P03 Section 5.1, search SVP, over `G`; the roles of the programs as in
`SvpFromTests`, and `Z` as in `LweOverGates`. -/
@[expose] def SvpOverGates (P P' : Runners) (C : ℕ) (Q : PolyOracleProgram) (e : ℕ) (Q₁ Q₂ : PolyOracleProgram) :
    Prop :=
  ∃ (_ : Reals) (_ : Means) (_ : P02.Prep.Angles) (_ : Draw.Reals) (_ : P02.Reals) (c : ℕ) (Z : Glue G),
  QuickCvp G ∧ c ≤ C ∧ FixedBy G Q c e ∧ P02.TowerBy Q₁ Q₂ ∧
  ∀ (n m q : ℕ) [NeZero m] [NeZero q] (α2 δ : ℚ) (D : QuantumCircuit G), CvpParams C n m q α2 δ →
    let u := cvpTime m α2 δ
    let b := betaSq c m α2 δ
    (∀ (g : ℕ) [NeZero g], BreaksLWE n m q g √α2 δ D →
      P.SolvesOver u (n, m, q, g, α2, δ) D (SVP n (cvpFactor C n m √α2 δ)) (1 - 2⁻¹ ^ n) ∧
      ∀ B, HasIndependentColumns B → P.FollowsOver u (n, m, q, g, α2, δ) D Z B
        (viaKeys G Q e α2 δ b (thenShortest (P02.small₁ Q₁ n m q b b.sqrt (δ / 4) B)) g)) ∧
    (BreaksRegev n m q √α2 (2 * δ + 2 * hashErr n m q) D →
      P'.SolvesOver u (n, m, q, α2, δ) D (SVP n (cvpFactor C n m √α2 δ)) (1 - 2⁻¹ ^ n) ∧
      ∀ B, HasIndependentColumns B → P'.FollowsOver u (n, m, q, α2, δ) D Z B
        (viaViews G Q e α2 δ b (thenShortest (P02.small₁ Q₁ n m q b b.sqrt (δ / 4) B))))

/-- No assumption; large `n`, range `CvpParams C`. P03 Overview, «Further results»: for `m`, `1/α` and `1/δ` polynomial
in `n`, search SVP in dimension `n` and CVP in dimension `n - 1` within polynomial factors reduce to decision LWE and,
if `m ≥ (1 + t)(n + 1) lg q`, to distinguishing encryptions; on the quantum machine. The programs are those of
`SvpFromTests` (`S`, `S'`), `CvpFromLWE` (`P`) and `CvpFromRegev` (`P'`). The polynomials are `n^c` and `n^e`; the
advantage is `δ` for LWE and `4 δ` for encryptions. -/
@[expose] def PolynomialFactors (S P S' P' : QRunner) (C : ℕ) : Prop :=
  ∀ c : ℕ, ∃ e : ℕ, (∀ᶠ n : ℕ in atTop, ∀ (m q g : ℕ) [NeZero q] [NeZero g] (α2 δ : ℚ) (D : QuantumCircuit G),
    let u := cvpTime m α2 δ
    CvpParams C n m q α2 δ → u ≤ n ^ c → BreaksLWE n m q g √α2 δ D →
      S.Solves u ((n, m, q, g, α2, δ), D) (SVP n (n ^ e)) (1 - 2⁻¹ ^ n) ∧
        P.Solves u ((n, m, q, g, α2, δ), D) (CVP (n - 1) (n ^ e)) (1 - 2⁻¹ ^ n)) ∧
  ∀ t : ℝ, 0 < t → ∀ᶠ n : ℕ in atTop, ∀ (m q : ℕ) [NeZero q] (α2 δ : ℚ) (D : QuantumCircuit G),
    let u := cvpTime m α2 δ
    CvpParams C n m q α2 δ → u ≤ n ^ c → (1 + t) * (n + 1) * logb 2 q ≤ m → BreaksRegev n m q √α2 (4 * δ) D →
      S'.Solves u ((n, m, q, α2, δ), D) (SVP n (n ^ e)) (1 - 2⁻¹ ^ n) ∧
        P'.Solves u ((n, m, q, α2, δ), D) (CVP (n - 1) (n ^ e)) (1 - 2⁻¹ ^ n)

/-- No assumption; large `n`, range `CvpParams C`. P03 Overview, «Further results», over `G`. The programs are those of
`SvpOverGates`, `LweOverGates` and `RegevOverGates`; polynomials and advantages as in `PolynomialFactors`. -/
@[expose] def PolynomialFactorsOver (S P S' P' : Runners) (C : ℕ) : Prop :=
  ∀ c : ℕ, ∃ e : ℕ, (∀ᶠ n : ℕ in atTop, ∀ (m q g : ℕ) [NeZero q] [NeZero g] (α2 δ : ℚ) (D : QuantumCircuit G),
    let u := cvpTime m α2 δ
    CvpParams C n m q α2 δ → u ≤ n ^ c → BreaksLWE n m q g √α2 δ D →
      S.SolvesOver u (n, m, q, g, α2, δ) D (SVP n (n ^ e)) (1 - 2⁻¹ ^ n) ∧
        P.SolvesOver u (n, m, q, g, α2, δ) D (CVP (n - 1) (n ^ e)) (1 - 2⁻¹ ^ n)) ∧
  ∀ t : ℝ, 0 < t → ∀ᶠ n : ℕ in atTop, ∀ (m q : ℕ) [NeZero q] (α2 δ : ℚ) (D : QuantumCircuit G),
    let u := cvpTime m α2 δ
    CvpParams C n m q α2 δ → u ≤ n ^ c → (1 + t) * (n + 1) * logb 2 q ≤ m → BreaksRegev n m q √α2 (4 * δ) D →
      S'.SolvesOver u (n, m, q, α2, δ) D (SVP n (n ^ e)) (1 - 2⁻¹ ^ n) ∧
        P'.SolvesOver u (n, m, q, α2, δ) D (CVP (n - 1) (n ^ e)) (1 - 2⁻¹ ^ n)

end QL.P03

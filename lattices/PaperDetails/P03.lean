/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.CircuitAdvice
public import PaperDetails.Common.Mixtures
public import PaperDefs.P03
public import PaperDetails.P03.Analysis
public import PaperDetails.P03.Calls
public import PaperDetails.P03.Copies
public import PaperDetails.P03.DualAttack
public import PaperDetails.P03.Inversion
public import PaperDetails.P03.Repetition
public import PaperDetails.P03.Transference
public import PaperDetails.P03.Untold
public import PaperDetails.Common.CircuitOracles
public import PaperDetails.Common.Tree
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperDetails.Common.Oracle

/-! Paper 3: the steps toward the theorems of `PaperDefs/P03`, their detailed forms (`_detailed`; those of Theorem C and
Corollaries 18.10 and 19.4 name the constructions of the proofs), remarks, complements and restatements. The conventions
are those of `PaperDefs/P03`; the two forms of an algorithm are tied as in `P03/Tied`. In Theorem 18.6 the given
algorithm is any oracle. For an unknown advantage the programs need not halt on the runs without output.

Differences from the print: `docs/departures.md`. -/

@[expose] public section

namespace QL.P03

open QL.Common Crypto Matrix MeasureTheory Real Filter
open Euclid (dual)

/-! ## Part 1: the text after Theorem A -/

/-- Theorem A in terms of the laws of the outputs, to which the next two statements refer. -/
def Theorem_A_detailed : Prop := ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ μ : DualLaws 𝒢, MeetsTheoremA C μ

/-- Theorem A, amplified (Section 5.1). An algorithm that meets Theorem A is run at most `k` times, until its output
passes the check. The calls grow by the factor `k`, the bound on the norm by the factor `2`, and the probability of
failure is at most `2^(-k)`; on the machine it is at most `2 · 2^(-k)`, as `|x| ≥ k`. Size and time are polynomial in
`k`. -/
def Theorem_A_amplified : Prop :=
  ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ (μ : DualLaws 𝒢) (up : ℕ → ℚ → ℚ → ℚ), MeetsTheoremA C μ ∧ IsNormBound C up ∧
  ∃ (P : Prog Empty Empty) (R : PolyOracleProgram) (e : ℕ), ∀ (I : DualInput 𝒢) (δ : ℚ) (k : ℕ), 0 < δ → δ ≤ 1 →
    let ν := μ.repeated up k I δ
    ReturnsInLinearTime P R (k * callsA C I.n δ) e ⌈1 / δ⌉₊ ((I.B, I.τ2, δ, I.p), unary I.p, unary k) I.D ν ∧
      (δ ≤ I.advantage → 1 - 2⁻¹ ^ k ≤ ν.prob {o | ∃ d ∈ o, ShortDual I.B (2 * normA C I.n I.τ2 δ) d})

/-- Theorem A for an unknown advantage (Section 5.1). The amplified algorithm is run for `δ' = 2^(-j)`, `j = 0, 1, …`,
until there is an output. The programs are given neither `δ` nor a bound for `j`. For every `J`, within the bounds for
`δ' = 2^(-J)` they give every set of outputs at least the probability `ν J` that the rounds up to `J` give it (`P` on
the machine up to a loss of `2^(-|x|)`). At any time they have halted with at most the probability that one of all the
rounds has an output (`P` with `2^(-|x|)` more). Calls and size are also bounded in terms of the value `δ'` that `R`
returns. The programs `P₀` and `R₀` are given `J` and stop after this round, so that these bounds hold on every run.
If the advantage is at least `δ ≥ 2^(-J)`, the rounds up to `J` return a value `δ' ≥ δ/2` and a vector within four
times the bound for `δ`, except with probability `2^(-k)`. -/
def Theorem_A_unknown_advantage : Prop :=
  ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ (μ : DualLaws 𝒢) (up : ℕ → ℚ → ℚ → ℚ), MeetsTheoremA C μ ∧ IsNormBound C up ∧
  ∃ (P P₀ : Prog Empty Empty) (R : OracleProgram) (R₀ : PolyOracleProgram) (e e' e₀ : ℕ), ∀ (I : DualInput 𝒢) (k : ℕ),
    let x := ((I.B, I.τ2), unary I.p, unary k); let ν := (μ.repeated up k).inTurn I
    let calls (δ' : ℚ) := k * callsA (2 * C) I.n δ'
    (∀ J good, let probability := (ν J).prob {o | ∃ y ∈ o, good y}
      StopsInLinearTime P e J x I.D good (probability - 2⁻¹ ^ bitSize x) ∧
        StopsWithCalls R (calls (2⁻¹ ^ J)) e' J x I.D good probability) ∧
    (∀ p, (∀ J, (ν J).prob {o | o.isSome} ≤ p) →
      HaltsAtMost P x I.D (p + 2⁻¹ ^ bitSize x) ∧ HaltsWithCallsAtMost R x I.D p) ∧
    SpendsByOutput R x I.D Template.calls (fun y : ℚ × RatVector I.n => calls y.1) ∧
    SpendsByOutput R x I.D Template.size
      (fun y : ℚ × RatVector I.n => ⌈1 / y.1⌉₊ * (bitSize x + ⌈1 / y.1⌉₊.log2 + 2) ^ e') ∧
    (∀ J, ReturnsInLinearTime P₀ R₀ (calls (2⁻¹ ^ J)) e₀ (2 ^ J) (x, unary J) I.D (ν J)) ∧
    ∀ (δ : ℚ) (J : ℕ), δ ≤ 1 → δ ≤ I.advantage → 2⁻¹ ^ J ≤ δ →
      1 - 2⁻¹ ^ k ≤ (ν J).prob {o | ∃ y ∈ o, δ ≤ 2 * y.1 ∧ ShortDual I.B (4 * normA C I.n I.τ2 δ) y.2}

/-- Elliptical noise (Section 5.1). The map `S⁻¹` sends Gaussian noise with covariance `S Sᵀ / 2π` to noise of width `1`
and `L` onto `S⁻¹ L`. On the grid, this noise modulo `L` is noise of width `1` modulo `S⁻¹ L`, so that Theorem A
applies with the same distinguisher. -/
def Elliptical_noise : Prop := ∀ n (S B : RatMatrix n n), HasIndependentColumns S →
  let act (M : RatMatrix n n) (z : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ := (M.map (↑) : Matrix _ _ ℝ) *ᵥ z
  let μ := ProbabilityTheory.multivariateGaussian 0 ((2 * π)⁻¹ • (S * Sᵀ).map (↑) : Matrix (Fin n) (Fin n) ℝ)
  μ.map (act S⁻¹) = Measure.pi (fun _ => realGaussian 1) ∧
    act S⁻¹ '' latticeOf B = WithLp.ofLp '' (latticeOf (S⁻¹ * B) : Set (EuclideanSpace ℝ (Fin n))) ∧
    ∀ p, μ.map (fun z i => ((round (2 ^ p * act B⁻¹ z i) : ℤ) : ZMod (2 ^ p))) =
      (noiseModLattice (S⁻¹ * B) p 1).toMeasure

/-- (With the probability of acceptance.) The converse of Theorem A (abstract, Section 5.1). From `B`, a nonzero
`d ∈ L*` and `p` in unary, a distinguisher is computed in polynomial time that accepts the grid point `2^(-p) y` with
probability `(1 + cos 2π⟪d, 2^(-p) B y⟫) / 2`, up to `2 · 2^(-p)`. Its advantage at every width `τ` is
`exp(-π τ² ‖d‖²) / 2` up to the rounding error `(π ‖Bᵀ d‖₁ + 4) 2^(-p)`; it is inverse polynomial if
`‖d‖ ≤ c √(ln n) / τ` and `p` is large enough. -/
def Abstract_converse_detailed : Prop :=
  ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ D : ∀ n, RatMatrix n n → RatVector n → ℕ → QuantumCircuit 𝒢.Gate,
  FP (fun z : Σ n, RatMatrix n n × RatVector n × ℕ => (z.2.1, z.2.2.1, unary z.2.2.2))
    (fun z => D z.1 z.2.1 z.2.2.1 z.2.2.2) ∧
  ∀ n (B : RatMatrix n n) (d : RatVector n) (p : ℕ),
    HasIndependentColumns B → toSpace d ∈ dual (latticeOf B) → d ≠ 0 →
    IsDistinguisher (D n B d p) (n * p) ∧
    (∀ y : Fin n → ZMod (2 ^ p), |(circuitAnswer (D n B d p) (digits p) y).real true -
      (1 + cos (2 * π * (d ⬝ᵥ B *ᵥ fun i => (y i).val / 2 ^ p : ℚ))) / 2| ≤ 2 * 2⁻¹ ^ p) ∧ ∀ τ > (0 : ℝ),
      let advantage := circuitAdvantage (D n B d p) (digits p) (noiseModLattice B p τ) (uniformLaw _)
      let rounding := π * (∑ i, |(Bᵀ *ᵥ d) i| : ℚ) + 4
      |advantage - exp (-π * τ ^ 2 * ‖toSpace d‖ ^ 2) / 2| ≤ rounding * 2⁻¹ ^ p ∧
        ∀ c : ℝ, ‖toSpace d‖ ≤ c * √(log n) / τ → 4 * rounding * n ^ (π * c ^ 2) ≤ 2 ^ p →
          1 / (4 * n ^ (π * c ^ 2)) ≤ advantage

/-- (The programs are not told `u`.) Theorem 5.1, parts (a), (b), (c). The integer `κ(n, δ) = O(ln(2n/δ))` is computed
in polynomial time from `n` in unary and `δ`. Except with probability `ε`, the first program `P₁` (given `p` in unary;
it may return `none`) returns a short dual vector, or a sublattice with a matrix as in (b) and a bit string with which
the second program `P₂` decodes as in (c); `H` computes `h` from this string. Runs and time are bounded by polynomials
in `u`, the sum of `n`, `⌈1/δ⌉` and the number of binary digits of `⌈1/ε⌉`, for every distinguisher; for `P₂`, on every
string that `P₁` can return. `C` is the constant in the bound for `κ` and the degree of the polynomials; `e₁`, `e₂` fix
the lengths of the queries. A run costs the words of the query and of the answer. -/
def Theorem_5_1_detailed : Prop := ∃ (κ : ℕ → ℚ → ℕ) (H : Prog Empty Empty) (P₁ P₂ : OracleProgram) (e₁ e₂ C : ℕ),
  (∀ n δ, 1 ≤ n → 0 < δ → δ ≤ 1 → κ n δ ≤ C * log (2 * n / δ)) ∧
  FP (fun z : {z : ℕ × ℚ // 1 ≤ z.1 ∧ 0 < z.2 ∧ z.2 ≤ 1} => (unary z.1.1, z.1.2)) (fun z => κ z.1.1 z.1.2) ∧
  ∀ 𝒢 : GateSet, 𝒢.Standard → ∀ (n p : ℕ) (B : RatMatrix n n) (τ2 δ ε : ℚ) (D : QuantumCircuit 𝒢.Gate),
    1 ≤ n → 1 ≤ p → HasIndependentColumns B → 0 < τ2 → 0 < δ → δ ≤ 1 → 0 < ε → ε < 1 → IsDistinguisher D (n * p) →
    let u := n + ⌈1 / δ⌉₊ + ⌈1 / ε⌉₊.size
    RunsDistinguisher P₁ e₁ C u (B, τ2, δ, ε, unary p) n p D
      fun μ : PMF (Option (Option (RatVector n ⊕ Σ k, RatMatrix n k × RatMatrix k k × List Bool))) =>
      (∀ k S Γ w, some (some (.inr ⟨k, S, Γ, w⟩)) ∈ μ.support →
        ∀ (D' : QuantumCircuit 𝒢.Gate) (τ'2 : ℚ) (x : RatVector n),
        IsDistinguisher D' (n * p) → RunsDistinguisher (Y := Fin k → ℤ) P₂ e₂ C u (w, τ'2, x) n p D' ⊤) ∧
      (δ ≤ circuitAdvantage D (digits p) (noiseModLattice B p √τ2) (uniformLaw _) →
        (1 : ℝ) - ε ≤ μ.prob {o | match o.join with
        | none => False
        | some (.inl d) => ShortDual B (√(κ n δ) / √τ2) d
        | some (.inr ⟨_, S, Γ, w⟩) =>
          IsDenseSublattice (p := p) B (circuitAnswer D (digits p)) √τ2 δ (κ n δ) S Γ ∧ ∃ h : ℕ,
            (∃ T, DeterministicTime H w T (· = h)) ∧ h ≤ (bitSize (B, τ2, δ) + p + 2) ^ C ∧
            DecodesUntold P₂ e₂ C u B p D (√τ2 / κ n δ) S w h})

/-! ## Part 1: LWE -/

/-- (Tied forms.) Corollary 5.2. From a distinguisher for LWE with the fixed matrix `A`, a quantum algorithm finds
`x ≠ 0` with `Aᵀ x ≡ 0 mod q` and `‖x‖ ≤ C √m ln(2m/δ) / α` with probability `1/2`, with at most `C m⁷ δ⁻¹ ln³(2m/δ)`
coherent calls. The time is as in Theorem A. -/
def Corollary_5_2_detailed : Prop :=
  ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ (P : Prog Empty Empty) (R : PolyOracleProgram) (e : ℕ),
  ∀ (m n q g : ℕ) [NeZero q] [NeZero g] (A : Matrix (Fin m) (Fin n) ℤ) (α2 δ : ℚ) (D : QuantumCircuit 𝒢.Gate),
    1 ≤ m → 1 ≤ n → 2 ≤ q → 0 < α2 → 0 < δ → δ ≤ 1 → IsDistinguisher D (m * Nat.clog 2 (g * q)) →
    let calls := ⌊C * m ^ 7 / (δ : ℝ) * log (2 * m / δ) ^ 3⌋₊
    let short (o : Option (Fin m → ℤ)) :=
      ∃ x ∈ o, x ≠ 0 ∧ (∀ j, (q : ℤ) ∣ (Aᵀ *ᵥ x) j) ∧ √(∑ i, x i ^ 2 : ℤ) ≤ C * √m * log (2 * m / δ) / √α2
    ∃ μ : PMF (Option (Fin m → ℤ)), ReturnsInLinearTime P R calls e ⌈1 / δ⌉₊ (A, q, g, α2, δ) D μ ∧
      (δ ≤ circuitAdvantage D (digits (Nat.clog 2 (g * q))) (roundedLWE q g √α2 A) (uniformLaw _) →
        1 / 2 ≤ μ.prob {o | short o} ∧ FindsInLinearTime P e ⌈1 / δ⌉₊ (A, q, g, α2, δ) D short (1 / 2))

/-- (With the input of Corollary 12.1 (b).) The second result of the abstract. With Regev's parameters (`q`
prime in `[n², 2n²]`, `m = ⌈(1 + t)(n + 1) log q⌉`, `α = 1/(√n ⌈log n⌉²)`) and for large `n`, from a circuit that breaks
the cryptosystem with advantage `n^(-c)` a quantum program solves CVP in rank `n - 1` within `O(n^(3/2) ln⁴ n)`, with
probability `1 - 2^(-n)` and in polynomial time. It is also given `n`, `m`, `q`, `α²` and `n^(-c)/4`. -/
def Abstract_Regev_detailed : Prop := ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ (P : Prog Empty Empty) (e : ℕ),
  ∀ (c : ℕ) (t : ℝ), 0 < t → ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (D : QuantumCircuit 𝒢.Gate),
    let m := ⌈(1 + t) * (n + 1) * logb 2 q⌉₊
    let α2 : ℚ := 1 / (n * Nat.clog 2 n ^ 4)
    q.Prime → n ^ 2 ≤ q → q ≤ 2 * n ^ 2 → BreaksEncryption D n m q √α2 (1 / n ^ c) →
      SolvesInTime P e (n ^ C) (((n, m, q, α2, (1 / (4 * n ^ c) : ℚ)), D), ·)
        (CVP (n - 1) (C * n ^ (3 / 2 : ℝ) * log n ^ 4)) n

/-- Corollary 12.1 for search SVP, as the introduction presents it: in both parts, quantum programs solve SVP in rank
`n` within the same factor `γ`. -/
def Corollary_12_1_for_SVP : Prop := ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ (P₁ P₂ : Prog Empty Empty) (e : ℕ),
  ∀ (n m q : ℕ) [NeZero q] (α2 δ : ℚ) (D : QuantumCircuit 𝒢.Gate), 2 ≤ n → 2 ≤ m → 2 ≤ q → 0 < α2 → α2 < 1 →
    0 < δ → δ ≤ 1 → C * √m * logb 2 (m / δ) ≤ √α2 * q →
    let γ := C * √(n * m * logb 2 (n * m / (√α2 * δ))) * logb 2 (m / δ) / √α2
    let u := m + ⌈1 / δ⌉₊ + ⌈1 / α2⌉₊
    (∀ (g : ℕ) [NeZero g], BreaksDecisionLWE D n m q g √α2 δ →
      SolvesInTime P₁ e u (((n, m, q, g, α2, δ), D), ·) (SVP n γ) n) ∧
    (BreaksEncryption D n m q √α2 (2 * δ + 2 * √(q ^ (n + 1) / 2 ^ m)) →
      SolvesInTime P₂ e u (((n, m, q, α2, δ), D), ·) (SVP n γ) n)

/-- Corollary 12.1 as the Overview presents it. If `m + ⌈1/δ⌉ + ⌈1/α²⌉ ≤ n^c`, SVP in rank `n` and CVP in rank `n - 1`
are solved within `n^d`, from a distinguisher for decision LWE and, if `m ≥ (1 + t)(n + 1) log q`, from one for
encryptions. -/
def Corollary_12_1_polynomial_factors : Prop :=
  ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ (P₁ P₂ P₃ P₄ : Prog Empty Empty) (e : ℕ), ∀ c : ℕ, ∃ d : ℕ, ∀ t > (0 : ℝ),
  ∀ᶠ n : ℕ in atTop, ∀ (m q : ℕ) [NeZero q] (α2 δ : ℚ) (D : QuantumCircuit 𝒢.Gate), 2 ≤ m → 2 ≤ q → 0 < α2 → α2 < 1 →
    0 < δ → δ ≤ 1 → C * √m * logb 2 (m / δ) ≤ √α2 * q → m + ⌈1 / δ⌉₊ + ⌈1 / α2⌉₊ ≤ n ^ c →
    (∀ (g : ℕ) [NeZero g], BreaksDecisionLWE D n m q g √α2 δ →
      SolvesInTime P₁ e (n ^ c) (((n, m, q, g, α2, δ), D), ·) (SVP n (n ^ d)) n ∧
        SolvesInTime P₂ e (n ^ c) (((n, m, q, g, α2, δ), D), ·) (CVP (n - 1) (n ^ d)) n) ∧
    ((1 + t) * (n + 1) * logb 2 q ≤ m → BreaksEncryption D n m q √α2 (4 * δ) →
      SolvesInTime P₃ e (n ^ c) (((n, m, q, α2, δ), D), ·) (SVP n (n ^ d)) n ∧
        SolvesInTime P₄ e (n ^ c) (((n, m, q, α2, δ), D), ·) (CVP (n - 1) (n ^ d)) n)

/-- Remark 12.2. If `α q ≥ C √(n m log n) log (m/δ)`, the filtration by minima is approximated, in both parts of
Corollary 12.1, with `log (n m/δ)` in place of `log (n m/(α δ))` and without `1/α` in the time. -/
def Remark_12_2 : Prop := ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ (P₁ P₂ : Prog Empty Empty) (e : ℕ),
  ∀ (n m q : ℕ) [NeZero q] (α2 δ : ℚ) (D : QuantumCircuit 𝒢.Gate), 2 ≤ n → 2 ≤ m → 2 ≤ q → 0 < α2 → α2 < 1 →
    0 < δ → δ ≤ 1 → C * √(n * m * logb 2 n) * logb 2 (m / δ) ≤ √α2 * q →
    let γ := C * √(n * m * logb 2 (n * m / δ)) * logb 2 (m / δ) / √α2
    (∀ (g : ℕ) [NeZero g], BreaksDecisionLWE D n m q g √α2 δ →
      SolvesInTime P₁ e (m + ⌈1 / δ⌉₊) (((n, m, q, g, α2, δ), D), ·) (MinimaFiltration n γ) n) ∧
    (BreaksEncryption D n m q √α2 (2 * δ + 2 * √(q ^ (n + 1) / 2 ^ m)) →
      SolvesInTime P₂ e (m + ⌈1 / δ⌉₊) (((n, m, q, α2, δ), D), ·) (MinimaFiltration n γ) n)

/-! ## Part 1: decoding, lower bounds for the number of calls, entropy -/

section
open ProbabilityTheory Module
open scoped InnerProductSpace

/-- Theorem 7.3. `⟨g_f(ζ), ζ⟩` is the change of the mean of `f` when `ν₁` is replaced by the centered Gaussian measure
`μ` with covariance `Σ = (Id + ζ ⊗ ζ) / 2π`: the linear form `⟨x, ·⟩` has the variance `⟨x, Σ x⟩`. -/
def Theorem_7_3 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f : V → ℝ) (ζ : V) (μ : Measure V), IsAcceptanceFunction f → IsGaussian μ → ∫ x, x ∂μ = 0 →
    (∀ x, Var[(⟪x, ·⟫_ℝ); μ] = (‖x‖ ^ 2 + ⟪ζ, x⟫_ℝ ^ 2) / (2 * π)) →
    ⟪lineGradient f ζ, ζ⟫_ℝ = ∫ x, f x ∂μ - ∫ x, f x ∂gaussianMeasure V 1

/-- Theorem 10.3. Let `t = λ + u` with `λ ∈ M*` and `u` as in (10.2). In every run of Algorithm 10.2 with accurate
estimates the numbers `⟨c_j, t - z_N⟩` are within `1/4` of the integers `⟨c_j, λ⟩`, and these are the nearest integers,
which step 3 returns. A vector `u ∼ ν_(1/2J)` satisfies (10.2) except with probability `8.4 · 10⁻⁵`. -/
def Theorem_10_3 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (k m J N : ℕ) (c : Basis (Fin k) ℝ V) (f : V → ℝ) (θ : ℝ) (ζ : Fin m → V) (Ĝ : V →ₗ[ℝ] EuclideanSpace ℝ (Fin m)),
    IsDecodingSetting f θ ζ Ĝ J c → (∀ j, (2 ^ N)⁻¹ * (1 / (2 * J)) * ‖c j‖ ≤ 1 / 4) →
    (∀ l ∈ Euclid.dual (spannedLattice c), ∀ u, IsGoodError f θ ζ Ĝ J u →
      ∀ z, IsAccurateDecodingRun f θ ζ Ĝ J N (l + u) z →
      ∀ j, |⟪c j, l + u - z N⟫_ℝ - ⟪c j, l⟫_ℝ| ≤ 1 / 4 ∧ (round ⟪c j, l + u - z N⟫_ℝ : ℝ) = ⟪c j, l⟫_ℝ) ∧
    (gaussianMeasure V (1 / (2 * J))).real {u | ¬IsGoodError f θ ζ Ĝ J u} ≤ 8.4e-5

/-- Remark 10.5. If `ν_τ` modulo `L` is at statistical distance `δ > 0` from the uniform distribution, `L*` has a
sublattice of rank `k ≥ 1` with `det^(1/k) ≤ C ln(2n/δ) / τ`, and one with the stronger bound of the last sentence. -/
def Remark_10_5 : Prop := ∃ C : ℝ, ∀ (n : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
  (dz : Measure (QuotientTorus L)) (τ δ : ℝ),
  let dense (r : ℝ) := ∃ L' ≤ Euclid.dual L, 1 ≤ latticeRank L' ∧ Euclid.normalizedDet L' ≤ r
  IsLatticeWithHaar L dz → 0 < τ → 0 < δ → (torusGaussian L τ).totalVariation dz = δ →
    dense (C * log (2 * n / δ) / τ) ∧ dense (C * (log (2 * n) + √(log (1 / δ))) / τ)

/-- Proposition 13.1 on the torus. For `n ≥ 6` there are a lattice `L ⊂ ℝⁿ`, a width `τ` and an acceptance function on
`ℝⁿ/L` with advantage at least `0.72` at width `τ`, such that all nonzero vectors of `L*` have norm at least
`0.07 √n / τ`. -/
def Proposition_13_1_detailed : Prop := ∀ n ≥ 6,
  ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (dz : Measure (QuotientTorus L)) (τ : ℝ)
    (a : QuotientTorus L → ℝ), IsLatticeWithHaar L dz ∧ 0 < τ ∧ IsAcceptanceFunction a ∧
    0.72 ≤ |∫ z, a z ∂torusGaussian L τ - ∫ z, a z ∂dz| ∧ ∀ d ∈ Euclid.dual L, d ≠ 0 → 0.07 * √n / τ ≤ ‖d‖

/-- Proposition 13.3. On the set `𝒦` of the convolutions of `μ₀` with probability measures, `∫ a dμ + θ Ent(μ)` attains
its maximum. Every maximizer `μ` (a) has `∫ a dμ - ā ≥ δ - θ ln ρ_(1/τ)(L*)`, and (b) has
`∫ a dμ - ∫ a dμ' ≥ θ KL(μ' ‖ μ)` for all `μ' ∈ 𝒦` with `Ent(μ') ≥ Ent(μ)`; its translates and its convolutions with
probability measures are among these `μ'`. -/
def Proposition_13_3 : Prop := ∀ (n : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (dz : Measure (QuotientTorus L))
  (τ δ θ : ℝ) (a : QuotientTorus L → ℝ),
  let μ₀ := torusGaussian L τ
  let 𝒦 : Set (Measure (QuotientTorus L)) := {μ | ∃ P, IsProbabilityMeasure P ∧ μ = μ₀ ∗ P}
  let Ent := differentialEntropy dz
  let IsMaximizer (μ : Measure (QuotientTorus L)) := μ ∈ 𝒦 ∧ IsMaxOn (fun μ => ∫ z, a z ∂μ + θ * Ent μ) 𝒦 μ
  IsLatticeWithHaar L dz → 0 < τ → IsAcceptanceFunction a → 0 < δ → δ ≤ ∫ z, a z ∂μ₀ - ∫ z, a z ∂dz → 0 < θ →
    (∃ μ, IsMaximizer μ) ∧ ∀ μ, IsMaximizer μ →
      δ - θ * log (gaussianMass (1 / τ) (Euclid.dual L : Set (EuclideanSpace ℝ (Fin n)))) ≤ ∫ z, a z ∂μ - ∫ z, a z ∂dz ∧
      (∀ μ' ∈ 𝒦, Ent μ ≤ Ent μ' → θ * relativeEntropy dz μ' μ ≤ ∫ z, a z ∂μ - ∫ z, a z ∂μ') ∧
      (∀ y, μ.map (· + y) ∈ 𝒦 ∧ Ent μ ≤ Ent (μ.map (· + y))) ∧
      ∀ P, IsProbabilityMeasure P → μ ∗ P ∈ 𝒦 ∧ Ent μ ≤ Ent (μ ∗ P)

end

/-- Proposition 13.2 (a). A quantum algorithm is a classical one whose oracle runs circuits and returns the contents of
their output registers; the other qubits start in any pure state `advice C`, the same for `𝒰_ε` and `𝒰_0` (`|0⟩` is one
choice). If the circuits contain at most `Q` copies of `𝒰` and `𝒰⁻¹` in all, the laws of the output for `𝒰_ε` and for
`𝒰_0` are within statistical distance `1.58 Q ε`. -/
def Proposition_13_2a : Prop := ∀ 𝒢 : GateSet, 𝒢.Standard →
  ∀ (n p Q : ℕ) (x : Fin n → ℤ) (ε : ℝ) (advice : ∀ C : QuantumCircuit (GateOrCopy 𝒢 (n * p)), C.Advice)
    (Y : Type) (A : OracleAlgorithm Y) (μ ν : PMF Y),
    let outcomes (ε : ℝ) : RandomFunction (QuantumCircuit (GateOrCopy 𝒢 (n * p))) fun _ => List Bool := fun C =>
      let _ := GateOrCopy.matrices (𝒢 := 𝒢) (controlledRotation p x ε)
      (C.lawFrom (advice C) fun _ => false).map fun y => some (.ofFn y)
    let fewCopies (l : List (QuantumCircuit (GateOrCopy 𝒢 (n * p)))) :=
      (∀ C ∈ l, C.WellFormed) ∧ (l.map fun C => C.gates.countP (·.gate.isRight)).sum ≤ Q
    1 ≤ n → 1 ≤ p → x ≠ 0 → 0 ≤ ε → ε ≤ 1 / 4 →
      A.Ends (outcomes ε).spec fewCopies μ → A.Ends (outcomes 0).spec fewCopies ν → μ.totalVariation ν ≤ 1.58 * Q * ε

/-- Proposition 13.2 (b). If a probabilistic algorithm makes at most `Q` queries, each answered by a fresh bit that is
one with probability `a(y)`, the laws of its output for `a_ε` and for `a_0` are within distance `1.16 ε √Q`. -/
def Proposition_13_2b : Prop :=
  ∀ (n p Q : ℕ) (x : Fin n → ℤ) (ε : ℝ) (Y : Type) (A : OracleAlgorithm Y) (μ ν : PMF Y),
    let answers (ε : ℝ) := asOracle fun y : Fin n → ZMod (2 ^ p) => .bernoulliReal (cosineAcceptance x ε y)
    1 ≤ n → 1 ≤ p → x ≠ 0 → 0 ≤ ε → ε ≤ 1 / 4 →
      A.Ends (answers ε) (·.length ≤ Q) μ → A.Ends (answers 0) (·.length ≤ Q) ν → μ.totalVariation ν ≤ 1.16 * ε * √Q

/-! ## Part 2: SIVP and LWE -/

/-- Theorem B and `Overview_moduli`, with the same constants. From a solver or a distinguisher for LWE, a quantum
algorithm solves SIVP within `C n^(5/4) √ℓ α^(-1/2)`, where `ℓ = ln (n m/δ)` and `Q = C n^(5/2) √(ℓ ln n)`, with at
most `(n m/δ)^c` coherent calls (the first claim of Lemma 18.8). -/
def Theorem_B_detailed : Prop :=
  ∀ ξ ∈ Set.Ico (1 : ℝ) 2, ∃ C ≥ (1 : ℕ), ∃ c : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard →
  ∃ A A' : TiedForms, ∀ (k m q p n : ℕ) (α δ : ℚ) (solver : Bool) (V : QuantumCircuit 𝒢.Gate),
    let ℓ := log (n * m / δ)
    let Q := C * n ^ (5 / 2 : ℝ) * √(ℓ * log n)
    let given := (k, m, q, p, α, δ, solver); let task := SIVP n (C * n ^ (5 / 4 : ℝ) * √ℓ * α ^ (-1 / 2 : ℝ))
    let solves (A : TiedForms) := A.Solves (n + m + ⌈1 / δ⌉₊) given V ((n * m / δ) ^ c) task n
    2 ≤ n → AttacksLWE V solver k m q p α δ →
      (∀ l : ℕ, q = 2 ^ l → Q ≤ α * q → n ≤ ξ * (k * l / logb 2 (Q / α) - C * √n) → solves A) ∧
      (n * Q ≤ α * q → n ≤ ξ * (k * logb 2 (q / n) / logb 2 (Q / α) - C * √n) → solves A')

/-- Theorem B as the abstract, the Overview and Table 14.1 present it, for `q = 2^l`, large `n` and `m, 1/δ ≤ n^c`. SIVP
is solved within `C √(ln n) n^(5/4) α^(-1/2)` in the ranks up to `(2 - ε) k l / (log (1/α) + (5/2) log n)` if
`α q ≥ C n^(5/2) ln n`, and in the ranks up to `(2 - ε) k l / log (1/α)` if `1/α ≥ n^C` and `α q ≥ n^C`. The constant
`C` depends on `c`, the algorithm does not. -/
def Theorem_B_asymptotic : Prop := ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∃ constant : ℕ → ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard →
  ∃ A : TiedForms, ∀ (c k m l p n : ℕ) (α δ : ℚ) (solver : Bool) (V : QuantumCircuit 𝒢.Gate), let C := constant c
    let q := 2 ^ l; let ℓα := logb 2 (1 / α); let given := (k, m, q, p, α, δ, solver)
    let task := SIVP n (C * √(log n) * n ^ (5 / 4 : ℝ) * α ^ (-1 / 2 : ℝ))
    C ≤ n → m ≤ n ^ c → 1 / δ ≤ n ^ c → AttacksLWE V solver k m q p α δ →
    C * n ^ (5 / 2 : ℝ) * log n ≤ α * q ∧ n ≤ (2 - ε) * (k * l / (ℓα + 5 / 2 * logb 2 n)) ∨
      n ^ C ≤ 1 / α ∧ n ^ C ≤ α * q ∧ n ≤ (2 - ε) * (k * l / ℓα) →
    A.Solves (n + m + ⌈1 / δ⌉₊) given V (n ^ C) task n

/-- Theorem 16.3, and the claim of Remark 18.7 on it. A distinguisher for LWE yields an algorithm as in Definition 15.2
in the ranks up to `N ≥ C` with `g = C N √ℓ / α` and `g' = C √(N ℓ)`, where `ℓ = ln (N m/δ)`: with `A = k l - N`,
`H = l` if `q = 2^l` and `N < k l`, and with `A = k log (q/N)`, `H = log (q/N)` if `q > N`. It keeps its bounds on all
bases; the parameters are as in Theorem B. -/
def Theorem_16_3 : Prop := ∃ C c : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ Alg Alg' : TiedForms,
  ∀ (k m q p N : ℕ) (α δ : ℚ) (V : QuantumCircuit 𝒢.Gate), C ≤ N → AttacksLWE V false k m q p α δ →
    let ℓ := log (N * m / δ)
    let transfers (Alg : TiedForms) (A H : ℝ) :=
      let task := Transference (C * N * √ℓ / α) (C * √(N * ℓ)) A H N
      ∀ x, 1 ≤ x.1 → x.1 ≤ N → HasIndependentColumns x.2.1 → 0 < x.2.2 →
        let input := (((k, m, q, p, α, δ, false), N), x); let u := N + m + ⌈1 / δ⌉₊
        ∃ μ, Alg.Returns u input V ((N * m / δ) ^ c) μ ∧ (task.IsInstance x → 1 / 2 ≤ task.wins x μ ∧
          FindsInTime (Y := Option _) Alg.P Alg.e u (input, V) (∃ y ∈ ·, task.IsSolution x y) (1 / 2))
    (∀ l : ℕ, q = 2 ^ l → N < k * l → transfers Alg (k * l - N) l) ∧
      (N < q → transfers Alg' (k * logb 2 (q / N)) (logb 2 (q / N)))

/-- (Tied forms, and search SVP.) Proposition 16.5. From a solver or a distinguisher for LWE with `q = 2^l`, a quantum
algorithm approximates the filtration by minima within `C n^(3/2) ℓ / α`, if `α q ≥ C n √ℓ` and
`n log (C n √ℓ/α) ≤ k l`, where `ℓ = ln (n m/δ)`; one solves search SVP within the same factor, as Section 14.1 presents
the result. Both make at most `(n m/δ)^c` coherent calls. -/
def Proposition_16_5_detailed : Prop := ∃ C c : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ A A' : TiedForms,
  ∀ (k m l p n : ℕ) (α δ : ℚ) (solver : Bool) (V : QuantumCircuit 𝒢.Gate),
    let ℓ := log (n * m / δ)
    let γ := C * n ^ (3 / 2 : ℝ) * ℓ / α
    let given := (k, m, 2 ^ l, p, α, δ, solver); let u := n + m + ⌈1 / δ⌉₊
    C ≤ n → C * n * √ℓ ≤ α * (2 ^ l : ℕ) → n * logb 2 (C * n * √ℓ / α) ≤ k * l → AttacksLWE V solver k m (2 ^ l) p α δ →
      A.Solves u given V ((n * m / δ) ^ c) (MinimaFiltration n γ) n ∧ A'.Solves u given V ((n * m / δ) ^ c) (SVP n γ) n

/-- Theorem 18.6. With any algorithm as in Definition 15.2 as an oracle, which it calls at most `N^C` times, a classical
program solves SIVP within `C √(N g g')` in the ranks `n ≤ N` with `n ≤ ξ (A/H₀ - C √N)`, where
`H₀ = log (C g N^(3/2) √(ln N)) ≤ H`. It is given `⌊A⌋` (`none` for `∞`); its time is polynomial in `N` and the bit
length of the input. Its queries are bases of ranks up to `N` with `T > 0`, on which Theorem 16.3 keeps its bounds. The
factors `g`, `g'` are rational. -/
def Theorem_18_6 : Prop := ∀ ξ ∈ Set.Ico (1 : ℝ) 2, ∃ (C : ℕ) (P : PolyOracleProgram), P.Untold ∧
  ∀ N ≥ (2 : ℕ), ∀ g ≥ (1 : ℚ), ∀ g' ≥ (1 : ℚ), ∀ (A H : EReal) (floorA : Option ℕ),
    let H₀ := logb 2 (C * g * √N ^ 3 * √(log N))
    floorA.elim (A = ⊤) (fun a => (a : ℝ) ≤ A ∧ A < (a + 1 : ℝ)) → H₀ ≤ H →
    ∀ 𝒪 : RandomFunction _ _, 𝒪.Solves (Transference g g' A H N) (1 / 2) → ∀ n : ℕ, 1 ≤ n → n ≤ N →
      ((n / ξ + C * √N) * H₀ : ℝ) ≤ A → ∀ B : RatMatrix n n, HasIndependentColumns B →
      P.Runs N (N, g, g', floorA, B) 𝒪.spec
        (fun x => 1 ≤ x.1 ∧ x.1 ≤ N ∧ HasIndependentColumns x.2.1 ∧ 0 < x.2.2) (N ^ C : ℕ)
        fun μ => 1 - 2⁻¹ ^ n ≤ (SIVP n (C * √(N * g * g'))).wins B μ

/-- (Tied forms.) Corollary 18.9. From a solver for `SVP_γ` in rank `n + 1` on instances of bit length at most `b`, a
quantum algorithm solves SIVP within `C n √γ` in rank `n`. The form `R` makes at most `C n²` calls and a number of
further steps that is polynomial in the bit lengths of the basis and of `γ` (the registers of `V` are cut to the `b`
input and `C b³` output qubits that are read). -/
def Corollary_18_9_detailed : Prop := ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ A : TiedForms,
  ∀ (n : ℕ) (γ : ℚ) (V : QuantumCircuit 𝒢.Gate), let b := (n + bitSize γ) ^ C; let task := SIVP n (C * n * √γ)
    C ≤ n → 1 ≤ γ → IsSolverUpToLength V (SVP (n + 1) γ) b → ∀ B, HasIndependentColumns B →
      ∃ μ, A.R.Calls 1 (γ, B) (V.resize b (C * b ^ 3)) (C * n ^ 2) (· = μ) ∧ A.Imitates 1 (γ, B) V μ ∧
        1 - 2⁻¹ ^ n ≤ task.wins B μ ∧
        FindsInTime (Y := Option _) A.P A.e 1 ((γ, B), V) (∃ v ∈ ·, task.IsSolution B v) (1 - 2⁻¹ ^ n)

/-- Corollary 18.10. Let `V` solve SIS with the norm bound `β` with probability `δ`, and let `α ∈ [1/(5β), 1/(4β)]`.
(a) The distinguisher of the basic dual attack is computed from `V` in polynomial time and has advantage `δ/C₀` for LWE.
It has one output bit and contains at most one copy of `V`: it is a template `S` written out, which depends on `V` only
through the lengths of its registers. (b) Under the hypotheses of Theorem B with `δ/C₀` in place of `δ`, a quantum
algorithm solves SIVP within `C n^(5/4) √(β ln (n m/δ))`; `C'` is the constant in these hypotheses. -/
def Corollary_18_10_detailed : Prop := ∃ C₀ ≥ (1 : ℕ),
  let solves {𝒢 : GateSet} (V : QuantumCircuit 𝒢.Gate) (k m q : ℕ) (β : ℝ) (α δ : ℚ) :=
    1 ≤ k ∧ 1 ≤ m ∧ 2 ≤ q ∧ 1 ≤ β ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 / (5 * β) ≤ α ∧ α ≤ 1 / (4 * β) ∧ V.WellFormed ∧
      ∃ _ : NeZero q, δ ≤ V.solver.success (SIS k m q β) (uniformLaw _)
  (∀ 𝒢 : GateSet, 𝒢.Standard → ∃ (D : ℕ → ℕ → ℕ → ℚ → QuantumCircuit 𝒢.Gate → QuantumCircuit 𝒢.Gate)
    (S : ℕ → ℕ → ℕ → ℚ → ℕ → ℕ → Template 𝒢.Gate),
    FP (fun z : ℕ × ℕ × ℕ × ℚ × QuantumCircuit 𝒢.Gate => (z.1, unary z.2.1, z.2.2))
      (fun z => D z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) ∧
    ∀ k m q β α δ V, solves V k m q β α δ →
      let p := sisDigits m α; let D := D k m q α V; let S := S k m q α V.inputQubits V.outputQubits
      (∀ y : Samples (ZMod q) (ZMod (2 ^ p)) m k, D.decider y = (sisLaw V.solver α y).map some) ∧
      AttacksLWE D false k m q p α (δ / C₀) ∧ D.outputQubits = 1 ∧
      S.WellFormed V.inputQubits V.outputQubits ∧ S.calls ≤ 1 ∧ ∃ Z, Copied S V D Z) ∧
  ∀ ξ ∈ Set.Ico (1 : ℝ) 2, ∃ C' ≥ (1 : ℕ), ∃ C c : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ A : TiedForms,
    ∀ (k m l n : ℕ) (β : ℝ) (α δ : ℚ) (V : QuantumCircuit 𝒢.Gate),
      let Q := C' * n ^ (5 / 2 : ℝ) * √(log (n * m / (δ / C₀ : ℚ)) * log n)
      solves V k m (2 ^ l) β α δ → 2 ≤ n → Q ≤ α * (2 ^ l : ℕ) → n ≤ ξ * (k * l / logb 2 (Q / α) - C' * √n) →
        A.Solves (n + m + ⌈1 / δ⌉₊) (k, m, 2 ^ l, α, δ) V ((n * m / δ) ^ c)
          (SIVP n (C * n ^ (5 / 4 : ℝ) * √(log (n * m / δ) * β))) n

/-- Theorem C. The inversion algorithm is given the samples, truncated to `p ≥ log (C N/α)` digits, and a solution `z`
of `SIVP_γ` for `Λ^⊥(A)` whose law `Z A`, given the samples, depends on `A` only. It runs in deterministic polynomial
time with some methods of linear algebra, and with any such methods it finds every secret `s` except with probability
`ε + 2^(-N/8)`. As Section 14 says, it does so with probability `1/2` in the rank, for the factor and under the
hypotheses of Corollary 19.4 (constant `C'`). -/
def Theorem_C_detailed : Prop := ∃ C C' : ℝ,
  let Input := Σ N k q p : ℕ, Samples (ZMod q) (ZMod (2 ^ p)) N k × Invert.Family N
  let finds (N k q p : ℕ) [NeZero q] (α γ success : ℝ) :=
    ∀ (M : Invert.LinearAlgebra) (s : Fin k → ZMod q) (Z : Matrix (Fin k) (Fin N) (ZMod q) → PMF (Invert.Family N)),
      (∀ A, ∀ z ∈ (Z A).support, IsSIVP γ (kernelLattice A) z) →
      success ≤ ((lweTorusAt N q p α s).bind fun x => (Z x.1ᵀ).map (M.inversion x)).prob {s}
  (∃ M : Invert.LinearAlgebra, FP (ι := {x : Input // 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ 1 ≤ x.2.2.1}) (·.1.2.2.2.2)
    fun x => M.inversion x.1.2.2.2.2.1 x.1.2.2.2.2.2) ∧
  (∀ (N k q p : ℕ) [NeZero q] (α γ ε : ℝ), C ≤ N → 1 ≤ k → k ≤ (3 / 4 : ℝ) * N → 2 ≤ q → C * √N ≤ q ^ (k / N : ℝ) →
    logb 2 q ≤ 2 ^ N → 0 < α → 1 ≤ γ → 0 < ε → ε < 1 → C * γ * √(N * log (N / ε)) * q ^ (k / N : ℝ) ≤ 1 / α →
    logb 2 (C * N / α) ≤ p → finds N k q p α γ (1 - (ε + 2 ^ (-N / 8 : ℝ)))) ∧
  0 < C' ∧ ∀ (k q p : ℕ) [NeZero q] (α : ℝ), let ℓα := logb 2 (1 / α); let N := ⌈2 * k * logb 2 q / ℓα⌉₊
    1 ≤ k → 2 ≤ q → 0 < α → α < 1 → C' ≤ N → logb 2 (N * log N) + C' ≤ ℓα → ℓα ≤ logb 2 q → logb 2 q ≤ 2 ^ N →
    ℓα ^ 2 ≤ 2 * k * logb 2 q → logb 2 (C' * N / α) ≤ p →
    finds N k q p α (α ^ (-1 / 2 : ℝ) / (C' * √(N * log N))) (1 / 2)

/-- Corollary 19.4. In rank `N = ⌈2 k log q / log (1/α)⌉`, three runs of a solver `𝒪` for `SIVP_γ`,
`γ = α^(-1/2) / (C √(N ln N))`, on `Λ^⊥(A)` and the algorithm of Theorem C are a `1/2`-solver for `LWE_(k,N,q,α)`, with
any methods of linear algebra. With some methods a classical polynomial-time program carries this out. As in Section
1.2, it reads an answer only up to a size that no solution exceeds, so that what it reads of `𝒪` is a solver again:
`leafCount` is the number of leaves of the tree that codes an object, about half its number of bits, and `p` enters
since `γ ≤ 2^p`. -/
def Corollary_19_4_detailed : Prop := ∃ C > (0 : ℝ), ∃ (M₀ : Invert.LinearAlgebra) (P : PolyOracleProgram),
  ∀ (k q p : ℕ) [NeZero q] (α : ℝ), let ℓα := logb 2 (1 / α); let N := ⌈2 * k * logb 2 q / ℓα⌉₊
  1 ≤ k → 2 ≤ q → 0 < α → α < 1 → C ≤ N → logb 2 (N * log N) + C ≤ ℓα → ℓα ≤ logb 2 q → logb 2 q ≤ 2 ^ N →
  ℓα ^ 2 ≤ 2 * k * logb 2 q → logb 2 (C * N / α) ≤ p →
  let task := SIVP N (α ^ (-1 / 2 : ℝ) / (C * √(N * log N)))
  ∀ 𝒪 : RandomFunction _ _, 𝒪.Solves task (2 / 3) →
    (∀ M : Invert.LinearAlgebra, 1 / 2 ≤ (M.threeRuns 𝒪).finds (uniformLaw (Fin k → ZMod q)) (lweTorusAt N q p α)) ∧
    let read : RandomFunction _ _ := fun B => (𝒪 B).map (·.filter (leafCount · ≤ 32 * (leafCount B + p) ^ 3))
    read.Solves task (2 / 3) ∧ ∀ x : Samples (ZMod q) (ZMod (2 ^ p)) N k,
      P.Runs 0 x 𝒪.spec (· = (M₀.perp k N q).out x.1ᵀ) 3 (· = M₀.threeRuns read x)

/-- (Tied forms, and the number `m'`.) Theorem 20.1, the equivalence of the title. Let `q = 2^l`, `log (1/α) ≥ C log k`
and `log (1/α) + C log k ≤ l ≤ k^K`. In all ranks `n` between `N_*/K` and `K N_*`: (a) SIVP within `2^((1+ε) ϑ n)` from
a `δ`-solver or a `δ`-distinguisher for LWE with `m ≤ k^K` samples, `δ ≥ k^(-K)`; (b) a solver for LWE with `⌈N_*⌉`
samples from a solver for SIVP within `2^((1-ε) ϑ n)`; (c) a solver for LWE with parameters `(k', q', α')`,
`ϑ' ≥ (1+ε) ϑ`, and `m' ≤ 5 K N_*` samples from a circuit as in (a). With `K + 1` for `K` and `m = ⌈N_*⌉`, (a) and (b)
concern the same problem (for `N_* ≤ m ≤ k^(K+1)`: `Equivalence_of_LWE_and_SIVP` in `PaperDetails/P03`). The paper says
«some `m'`»; here it is `⌈N_*⌉` for these parameters, after `k'` is increased by an integer that is computed in
polynomial time. `C₀` is the constant in the number of digits. Each algorithm calls the circuit at most `k^C` times and
runs in time polynomial in `k`, the bit lengths and the size of the circuit; in (b) the circuit need only be correct on
instances of bit length at most `k^C`. -/
def Theorem_20_1_detailed : Prop :=
  ∃ C₀ : ℕ, ∀ K ≥ (1 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard →
  ∃ (A₁ A₂ A₃ : TiedForms) (further : (ℕ × ℕ × ℚ) × ℕ × ℕ × ℚ → ℕ), FP id further ∧ ∀ (k m l n : ℕ) (α δ : ℚ),
    let q := 2 ^ l; let N := criticalRank k q α; let ϑ := hermiteExponent k q α; let ℓα := logb 2 (1 / α)
    2 ≤ k → 1 ≤ m → m ≤ (k : ℝ) ^ K → 0 < α → α < 1 → (k : ℝ) ^ (-K) ≤ δ → δ ≤ 1 → C * logb 2 k ≤ ℓα →
    ℓα + C * logb 2 k ≤ logb 2 q → logb 2 q ≤ (k : ℝ) ^ K → N / K ≤ n → n ≤ K * N →
    (∀ p solver (V : QuantumCircuit 𝒢.Gate), AttacksLWE V solver k m q p α δ →
      A₁.Solves k ((k, m, q, p, α, δ, solver), n) V (k ^ C) (SIVP n (2 ^ ((1 + ε) * ϑ * n))) n) ∧
    (∀ V : QuantumCircuit 𝒢.Gate, IsSolverUpToLength V (SIVP n (2 ^ ((1 - ε) * ϑ * n))) (k ^ C) →
      A₂.SolvesLWE k (k, m, q, α, δ, n) V (k ^ C) C₀ k ⌈N⌉₊ q α) ∧
    ∀ (k' q' : ℕ) (α' : ℚ), let ℓα' := logb 2 (1 / α')
      1 ≤ k' → 2 ≤ q' → 0 < α' → α' < 1 → ℓα' ≤ logb 2 q' → logb 2 q' ≤ (k : ℝ) ^ K → ℓα / K ≤ ℓα' → ℓα' ≤ K * ℓα →
      (1 + ε) * ϑ ≤ hermiteExponent k' q' α' →
      let m' := ⌈criticalRank (k' + further ((k, q, α), k', q', α')) q' α'⌉₊
      m' ≤ 5 * K * N ∧ ∀ p solver (V : QuantumCircuit 𝒢.Gate), AttacksLWE V solver k m q p α δ →
        A₃.SolvesLWE k ((k, m, q, p, α, δ, solver), n, k', q', α') V (k ^ C) C₀ k' m' q' α'

/-- (Tied forms.) Proposition 20.4. From a solver for SIVP within `2^f` in rank `N`, a quantum algorithm, given an
integer `f₀ ∈ [f, f + 2]`, solves SIVP within `2^((1+ε) f n/N)` in all ranks up to `n`; calls and time are as in Theorem
20.1, with `N` for `k`. -/
def Proposition_20_4_detailed : Prop := ∀ K ≥ (1 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard →
  ∃ A : TiedForms, ∀ (N n f₀ : ℕ) (f : ℝ) (V : QuantumCircuit 𝒢.Gate),
    C ≤ N → C * logb 2 N ≤ f → N / K ≤ n → n ≤ K * N → f ≤ f₀ → f₀ ≤ f + 2 →
    IsSolverUpToLength V (SIVP N (2 ^ f)) (N ^ C) → ∀ r, 1 ≤ r → r ≤ n →
      A.Solves N (N, n, f₀) V (N ^ C) (SIVP r (2 ^ ((1 + ε) * (n / N) * f))) r

/-- The equivalence of Section 14.1 and of the abstract: LWE with `N_* ≤ m ≤ k^(K+1)` samples and SIVP within
`2^((1 ± ε) ϑ n)` in all ranks between `N_*/K` and `K N_*`. There is a rational `δ ≥ k^(-K-1)` below every success
probability or advantage that is at least `k^(-K)`; the algorithms are not given it. Calls and time are as in
Theorem 20.1. -/
def Equivalence_of_LWE_and_SIVP : Prop :=
  ∃ C₀ : ℕ, ∀ K ≥ (1 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard →
  ∃ A₁ A₂ : TiedForms, ∀ (k m l n : ℕ) (α : ℚ) (V : QuantumCircuit 𝒢.Gate),
    let q := 2 ^ l; let N := criticalRank k q α; let ϑ := hermiteExponent k q α; let ℓα := logb 2 (1 / α)
    1 ≤ k → 0 < α → α < 1 → C * logb 2 k ≤ ℓα → ℓα + C * logb 2 k ≤ logb 2 q → logb 2 q ≤ (k : ℝ) ^ K → N ≤ m →
    m ≤ (k : ℝ) ^ (K + 1) → N / K ≤ n → n ≤ K * N →
    (∀ p (δ : ℚ) solver, (k : ℝ) ^ (-(K + 1)) ≤ δ → AttacksLWE V solver k m q p α δ →
      A₁.Solves k ((k, m, q, p, α, solver), n) V (k ^ C) (SIVP n (2 ^ ((1 + ε) * ϑ * n))) n) ∧
    (IsSolverUpToLength V (SIVP n (2 ^ ((1 - ε) * ϑ * n))) (k ^ C) →
      A₂.SolvesLWE k (k, q, α, n) V (k ^ C) C₀ k m q α)

/-! ## Part 2: reductions linear in the number of gates -/

/-- (Instances of one rank do not carry their rank.) Corollary 21.3, for `n ≥ n₀` and `γ = 2^f` with
`c log n ≤ f ≤ K n`. A reduction linear in the number of gates (a) from SVP within `n^c γ^θ` to `SIVP_γ` or `GapSVP_γ`,
`θ K < 2`, or (b) from SIVP within `n^c γ^θ` to `SVP_γ`, `2 θ K < 1`, in a rank of at most `K n + c`, gives one as in
Theorem 21.2, and so the conclusion of that theorem. The given solver takes instances of one rank `r`, or of all ranks
up to `K n + c`; for GapSVP every `(B, d)` with `d > 0` is an instance. A reduction from `SVP_γ` to `SIVP_γ` or
`GapSVP_γ` in the same rank, the second question of the Overview, has `θ = K = 1` (`Reduction_in_the_same_rank` in
`PaperDetails/P03`). -/
def Corollary_21_3_detailed : Prop := ∀ 𝒢 : GateSet, 𝒢.Standard → ∀ (K c θ : ℝ) (n₀ : ℕ) (r : ℕ × ℕ → ℕ),
  let dom (i : ℕ × ℕ) := n₀ ≤ i.1 ∧ c * logb 2 i.1 ≤ i.2 ∧ i.2 ≤ K * i.1
  let ranks (i : ℕ × ℕ) (r : ℕ) := 1 ≤ r ∧ r ≤ K * i.1 + c
  let svp (i : ℕ × ℕ) := SVP i.1 (i.1 ^ c * (2 ^ i.2) ^ θ)
  let sivp (i : ℕ × ℕ) := SIVP i.1 (i.1 ^ c * (2 ^ i.2) ^ θ)
  let gap (r : ℕ) (γ : ℝ) : Search (RatMatrix r r × ℚ) fun _ => Bool :=
    ⟨fun x => HasIndependentColumns x.1 ∧ 0 < x.2, (GapSVP r γ).IsSolution⟩
  1 ≤ K → 1 ≤ c → 0 ≤ θ → (∀ i, dom i → ranks i (r i)) →
  (θ * K < 2 ∧ (IsLinearInGates 𝒢 dom svp (fun i => SIVP (r i) (2 ^ i.2)) ∨
      IsLinearInGates 𝒢 dom svp (fun i => gap (r i) (2 ^ i.2)) ∨
      IsLinearInGates 𝒢 dom svp (fun i => .all (ranks i) (SIVP · (2 ^ i.2))) ∨
      IsLinearInGates 𝒢 dom svp fun i => .all (ranks i) (gap · (2 ^ i.2))) ∨
    2 * θ * K < 1 ∧ (IsLinearInGates 𝒢 dom sivp (fun i => SVP (r i) (2 ^ i.2)) ∨
      IsLinearInGates 𝒢 dom sivp fun i => .all (ranks i) (SVP · (2 ^ i.2)))) →
  (∃ ε c', 0 < ε ∧ ε < 1 ∧ 1 ≤ c' ∧ ImprovesSIVP 𝒢 ε c') ∧ QuasiPolynomialTime

/-- (Instances of one rank do not carry their rank.) The last result of the abstract. A polynomial-time black-box
reduction to a rank of at most `n + d`, for `n ≥ n₀` and all rational `γ ∈ [n^c, 2^n]`, from SVP within `n^a γ^θ` to
`SIVP_γ` with `θ < 2`, or from SIVP within `n^a γ^θ` to `SVP_γ` with `θ < 1/2`, gives quasi-polynomial quantum time for
SVP within polynomial factors, and also for SIVP, as in Theorem 21.2. The solver takes instances of one rank
`r = r(n, γ)`, or of all ranks up to `n + d`. -/
def Abstract_exponents_detailed : Prop := ∀ 𝒢 : GateSet, 𝒢.Standard →
  ∀ (a c θ : ℝ) (d n₀ : ℕ) (r : ℕ × ℚ → ℕ),
  let dom (i : ℕ × ℚ) := n₀ ≤ i.1 ∧ (i.1 : ℝ) ^ c ≤ i.2 ∧ i.2 ≤ 2 ^ i.1
  let ranks (i : ℕ × ℚ) (r : ℕ) := 1 ≤ r ∧ r ≤ i.1 + d
  let svp (i : ℕ × ℚ) := SVP i.1 (i.1 ^ a * i.2 ^ θ)
  let sivp (i : ℕ × ℚ) := SIVP i.1 (i.1 ^ a * i.2 ^ θ)
  (∀ i, dom i → ranks i (r i)) →
  (θ < 2 ∧ (IsBlackBox 𝒢 dom svp (fun i => SIVP (r i) i.2) ∨
      IsBlackBox 𝒢 dom svp fun i => .all (ranks i) (SIVP · i.2)) ∨
    θ < 1 / 2 ∧ (IsBlackBox 𝒢 dom sivp (fun i => SVP (r i) i.2) ∨
      IsBlackBox 𝒢 dom sivp fun i => .all (ranks i) (SVP · i.2))) → QuasiPolynomialTime

/-- The second question of the Overview. A reduction linear in the number of gates from `SVP_γ` to `SIVP_γ` or to
`GapSVP_γ` in the same rank, for all powers of two `γ = 2^f ∈ [n^c, 2^n]`, gives quasi-polynomial time. -/
def Reduction_in_the_same_rank : Prop := ∀ 𝒢 : GateSet, 𝒢.Standard → ∀ (c : ℝ) (n₀ : ℕ),
  let dom (i : ℕ × ℕ) := n₀ ≤ i.1 ∧ c * logb 2 i.1 ≤ i.2 ∧ i.2 ≤ i.1
  let gap (n : ℕ) (γ : ℝ) : Search (RatMatrix n n × ℚ) fun _ => Bool :=
    ⟨fun x => HasIndependentColumns x.1 ∧ 0 < x.2, (GapSVP n γ).IsSolution⟩
  IsLinearInGates 𝒢 dom (fun i => SVP i.1 (2 ^ i.2)) (fun i => SIVP i.1 (2 ^ i.2)) ∨
    IsLinearInGates 𝒢 dom (fun i => SVP i.1 (2 ^ i.2)) (fun i => gap i.1 (2 ^ i.2)) → QuasiPolynomialTime

/-- The last result of the abstract for reductions linear in the number of gates in place of black-box reductions. -/
def Abstract_exponents_linearInGates : Prop := ∀ 𝒢 : GateSet, 𝒢.Standard →
  ∀ (a c θ : ℝ) (d n₀ : ℕ) (r : ℕ × ℚ → ℕ),
  let dom (i : ℕ × ℚ) := n₀ ≤ i.1 ∧ (i.1 : ℝ) ^ c ≤ i.2 ∧ i.2 ≤ 2 ^ i.1
  let ranks (i : ℕ × ℚ) (r : ℕ) := 1 ≤ r ∧ r ≤ i.1 + d
  let svp (i : ℕ × ℚ) := SVP i.1 (i.1 ^ a * i.2 ^ θ)
  let sivp (i : ℕ × ℚ) := SIVP i.1 (i.1 ^ a * i.2 ^ θ)
  (∀ i, dom i → ranks i (r i)) →
  (θ < 2 ∧ (IsLinearInGates 𝒢 dom svp (fun i => SIVP (r i) i.2) ∨
      IsLinearInGates 𝒢 dom svp fun i => .all (ranks i) (SIVP · i.2)) ∨
    θ < 1 / 2 ∧ (IsLinearInGates 𝒢 dom sivp (fun i => SVP (r i) i.2) ∨
      IsLinearInGates 𝒢 dom sivp fun i => .all (ranks i) (SVP · i.2))) → QuasiPolynomialTime

/-- The last clause of the Overview on Part 2. A reduction linear in the number of gates as in Proposition 20.4, from
SIVP within `2^(θ f n/N)` in rank `n` to SIVP within `2^f` in rank `N`, with `θ < 1` in place of `1 + ε`, gives
quasi-polynomial time; it is enough that it covers the integers `f ≤ ⌈N/2⌉`. The parameter is `(N, f, n)`. -/
def Factor_cannot_be_lowered : Prop := ∀ 𝒢 : GateSet, 𝒢.Standard → ∀ K ≥ (1 : ℝ), ∀ θ < (1 : ℝ), ∀ C : ℕ,
  let dom (i : ℕ × ℕ × ℕ) :=
    C ≤ i.1 ∧ C * logb 2 i.1 ≤ i.2.1 ∧ i.2.1 ≤ (i.1 + 1) / 2 ∧ i.1 / K ≤ i.2.2 ∧ i.2.2 ≤ K * i.1
  IsLinearInGates 𝒢 dom (fun i => SIVP i.2.2 (2 ^ (θ * (i.2.2 / i.1) * i.2.1))) (fun i => SIVP i.1 (2 ^ i.2.1)) →
    QuasiPolynomialTime

end QL.P03

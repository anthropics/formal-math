/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Polynomial.OfFn
public import PaperDefs.P02
public import PaperDetails.Common.Bases
public import PaperDetails.P02.Decoding
public import PaperDetails.P02.GapRank
public import PaperDetails.P02.Greedy
public import PaperDetails.P02.QuantumAlgorithm
public import PaperDetails.P02.QuantumStep
public import PaperDetails.P02.QueryProcedure
public import PaperDetails.P02.Runs
public import PaperDetails.P02.Trials

/-! # Paper 2: steps of the proofs, remarks, and detailed forms of the statements of `PaperDefs/P02`

A statement `X_detailed` refines the statement `X` of `PaperDefs/P02`. Its programs do not read the number `u`. It adds
sentences that follow the theorem in print or the time bound for the case that no oracle of the assumed kind exists,
shares the algorithms of another statement, or has the forms on the quantum machine and with coherent calls; on GapSVP
it also has the number `m` of the proof.

An oracle is a randomized function without state. State is allowed in `Remark_8_6`, the `stateful` forms, Theorem 4.5,
Corollary 4.6 and the bounds for arbitrary procedures in Theorems 6.6 and 8.3 (the trials themselves have none). The
statements on `𝒲_n` itself are for `n ≥ C`. The printed algorithms of which a statement speaks (4.4, 14.1, 19.5, the
runs after Theorem A) are written out, or shared with the statement to which it refers.
Differences from the print: `docs/departures.md`. -/

@[expose] public section

namespace QL.P02

open Common Crypto Real Matrix
open Euclid (successiveMinimum)

/-! ## Filtrations -/

open Euclid in
/-- Remark 3.11, which the text after Theorem A reports: the largest sublattices `L^[μ]` with `η_det ≤ μ` form the
canonical filtration, and it agrees with the smoothing filtration up to a factor `O(log n + η_ε(ℤ))` in the scale. -/
def Remark_3_11 : Prop := ∀ (d : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))), IsDiscreteLattice L →
  ∃ largest : ℝ → Submodule ℤ (EuclideanSpace ℝ (Fin d)),
    (∀ μ > 0, IsGreatest {Λ | Λ ≤ L ∧ determinantSmoothing Λ ≤ μ} (largest μ)) ∧
    (∃ Y k, IsCanonical L Y k ∧ largest '' Set.Ioi 0 = Y '' Set.Iic k) ∧
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ s > 0, smoothTerm ε L s ≤ largest ((1 + ε) * s) ∧
      largest s ≤ smoothTerm ε L ((10 * (log (latticeRank L) + 2) + integerSmoothing ε) * s)

/-! ## Part 1: SIS -/

/-- The statement of Theorem A for the constant `C` and the algorithms `P₁`, `P₂`. -/
def ReducesToSIS (C : ℕ) (P₁ P₂ : PolyOracleProgram) : Prop := ∀ (n m q βsq : ℕ) [NeZero q] (δ : ℚ),
  2 ≤ n → 1 ≤ m → 2 ≤ q → 1 ≤ βsq → 0 < δ → δ ≤ 1 → C * √βsq * √(n * logb 2 n) ≤ q →
  let numbers := (n, m, q, βsq, δ)
  (∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (SIS n m q √βsq) (uniformLaw _) →
    UntoldSolves P₁ (m + ⌈1 / δ⌉₊) numbers 𝒪
      (AllSublattices n (C * √βsq * √(n * logb 2 (n * m / δ))) (C * √βsq * √n) ((δ / (n * m)) ^ C)) (1 - 2⁻¹ ^ n) ∧
    UntoldSolves P₁ (m + ⌈1 / δ⌉₊) numbers 𝒪 (SmoothingFiltration n ((δ / (n * m)) ^ C) (C * √βsq * √n)) (1 - 2⁻¹ ^ n) ∧
    UntoldSolves P₂ (m + ⌈1 / δ⌉₊ + ⌈√βsq⌉₊) numbers 𝒪
      (CVP (n - 1) (C * √βsq * √(n * logb 2 (n * m * √βsq / δ)))) (1 - 2⁻¹ ^ n)) ∧
  HaltsOnBases P₁ (m + ⌈1 / δ⌉₊) numbers n ∧
  ∀ x : RatMatrix (n - 1) (n - 1) × RatVector (n - 1), HasIndependentColumns x.1 →
    P₂.Halts (m + ⌈1 / δ⌉₊ + ⌈√βsq⌉₊) (numbers, x)

/-- Theorem A as in `Theorem_A`. By the sentence after the theorem, the vectors of (a) also approximate the smoothing
filtration within `C β √n`; each of the two properties has its own probability. -/
def Theorem_A_detailed : Prop := ∃ C P₁ P₂, ReducesToSIS C P₁ P₂

/-- `Abstract_SIS` for programs that do not read the number `u`. -/
def Abstract_SIS_detailed : Prop := ∃ (C : ℕ) (P₁ P₂ P₃ : PolyOracleProgram), ∀ (n m q βsq : ℕ) [NeZero q] (δ : ℚ) (𝒪),
  2 ≤ n → 1 ≤ m → 2 ≤ q → 1 ≤ βsq → 0 < δ → δ ≤ 1 → C * √βsq * √(n * logb 2 n) ≤ q →
  δ ≤ RandomFunction.success 𝒪 (SIS n m q √βsq) (uniformLaw _) →
    let γ := C * √βsq * √(n * logb 2 (n * m / δ))
    UntoldSolves P₁ (m + ⌈1 / δ⌉₊) (n, m, q, βsq, δ) 𝒪 (SVP n γ) (1 - 2⁻¹ ^ n) ∧
    UntoldSolves P₂ (m + ⌈1 / δ⌉₊) (n, m, q, βsq, δ) 𝒪 (SMP n γ) (1 - 2⁻¹ ^ n) ∧
    UntoldSolves P₂ (m + ⌈1 / δ⌉₊) (n, m, q, βsq, δ) 𝒪 (SIVP n γ) (1 - 2⁻¹ ^ n) ∧
    UntoldSolves P₃ (m + ⌈1 / δ⌉₊) (n, m, q, βsq, δ) 𝒪 (SAP n γ) (1 - 2⁻¹ ^ n)

/-- After Theorem A, with its hypotheses and its constant: some program `P` solves CVP in rank `n - 1` within `√n`
times the square of the factor of part (a). The time is as in part (a). Let `Q₁`, `Q₂` run the algorithms `P₁`, `P₂` of
the theorem with `δ = 2^(-j)` for `0 ≤ j ≤ j₀`; `Q₁` applies the greedy algorithm to all vectors that are found (if it
selects fewer than `n`, zero vectors follow), and `Q₂` returns the first one that is closest to the target. If `2^(-j₀)`
is a lower bound for the success probability `p`, the norm bounds hold for `p`, with `2 C` in place of `C`. -/
def Remark_A : Prop := ∃ C P₁ P₂, ReducesToSIS C P₁ P₂ ∧ ∃ P Q₁ Q₂ : PolyOracleProgram,
  ∀ (n m q βsq : ℕ) [NeZero q] (𝒪), 2 ≤ n → 1 ≤ m → 2 ≤ q → 1 ≤ βsq → C * √βsq * √(n * logb 2 n) ≤ q →
  let p := RandomFunction.success 𝒪 (SIS n m q √βsq) (uniformLaw _)
  (∀ δ : ℚ, 0 < δ → δ ≤ 1 → δ ≤ p → UntoldSolves P (m + ⌈1 / δ⌉₊) (n, m, q, βsq, δ) 𝒪
    (CVP (n - 1) ((C * √βsq * √(n * logb 2 (n * m / δ))) ^ 2 * √n)) (1 - n * 2⁻¹ ^ (n + 1))) ∧
  ∀ j₀ : ℕ,
    (∀ B : RatMatrix n n, HasIndependentColumns B → PicksFromRuns Q₁ P₁ (m + ·) βsq j₀ B 𝒪
      fun found : List (Fin n → RatVector n) => some fun i => (greedyOn toSpace (found.flatMap .ofFn)).getD i 0) ∧
    (∀ x : RatMatrix (n - 1) (n - 1) × RatVector (n - 1), HasIndependentColumns x.1 →
      PicksFromRuns Q₂ P₂ (m + · + ⌈√βsq⌉₊) βsq j₀ x 𝒪 (closest x.2)) ∧
    (2⁻¹ ^ j₀ ≤ p →
      UntoldSolves Q₁ (m + 2 ^ j₀) (n, m, q, βsq, j₀) 𝒪 (AllSublattices n (2 * C * √βsq * √(n * logb 2 (n * m / p)))
        (2 * C * √βsq * √n) ((p / (n * m)) ^ (2 * C))) (1 - 2⁻¹ ^ n) ∧
      UntoldSolves Q₂ (m + 2 ^ j₀ + ⌈√βsq⌉₊) (n, m, q, βsq, j₀) 𝒪
        (CVP (n - 1) (2 * C * √βsq * √(n * logb 2 (n * m * √βsq / p)))) (1 - 2⁻¹ ^ n))

/-- Remark 8.6: Theorem A, with the same algorithms, holds for oracles with state whose success probability is at least
`δ` in each state. -/
def Remark_8_6 : Prop := ∃ C P₁ P₂, ReducesToSIS C P₁ P₂ ∧ ∀ (n m q βsq : ℕ) [NeZero q] (δ : ℚ),
  2 ≤ n → 1 ≤ m → 2 ≤ q → 1 ≤ βsq → 0 < δ → δ ≤ 1 → C * √βsq * √(n * logb 2 n) ≤ q →
  let states := {𝒪 | δ ≤ RandomFunction.success 𝒪 (SIS n m q √βsq) (uniformLaw _)}
  SolvesWithState P₁ (m + ⌈1 / δ⌉₊) (n, m, q, βsq, δ) states
    (AllSublattices n (C * √βsq * √(n * logb 2 (n * m / δ))) (C * √βsq * √n) ((δ / (n * m)) ^ C)) (1 - 2⁻¹ ^ n) ∧
  SolvesWithState P₂ (m + ⌈1 / δ⌉₊ + ⌈√βsq⌉₊) (n, m, q, βsq, δ) states
    (CVP (n - 1) (C * √βsq * √(n * logb 2 (n * m * √βsq / δ)))) (1 - 2⁻¹ ^ n)

/-- Corollary 9.1 (a), (b) and the last claim: the minima of `Λ^⊥(A)`; an oracle that solves `SVP_γ` on `Λ^⊥(A)` for a
uniform `A`, or Hermite-SVP within `γ √m`, is an oracle for SIS with `β² = ⌊9 γ² m⌋`; if `q ≥ C γ √(m n log n)`, with it
the algorithms `P₁`, `P₂` of Theorem A achieve the factor `C γ √(m n log (n m γ / δ))`. So do programs `Q₁`, `Q₂` that
are given `γ`, not `β²`. -/
def Corollary_9_1ab_detailed : Prop := ∃ C₀ P₁ P₂, ReducesToSIS C₀ P₁ P₂ ∧ ∃ (C : ℕ) (Q₁ Q₂ : PolyOracleProgram),
  ∀ (n m q : ℕ) [NeZero q] (γ δ : ℚ), 2 ≤ n → 1 ≤ m → 2 ≤ q → q.Coprime 3 → 4 * m * q ^ n ≤ 2 ^ (m - 1) → 1 ≤ γ →
    0 < δ → δ ≤ 1 → let βsq := ⌊9 * γ ^ 2 * m⌋₊
    (∀ A : Matrix (Fin n) (Fin m) (ZMod q), successiveMinimum (kernelLattice A) 1 < 2 * √m) ∧
    3 / 4 ≤ (uniformLaw (Matrix (Fin n) (Fin m) (ZMod q))).prob {A | successiveMinimum (kernelLattice A) m < 3 * √m} ∧
    ∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (ShortInKernel n m q γ) (uniformLaw _) →
      δ ≤ RandomFunction.success 𝒪 (SIS n m q √βsq) (uniformLaw _) ∧
      (C * γ * √(m * n * logb 2 n) ≤ q → let factor := C * γ * √(m * n * logb 2 (n * m * γ / δ))
        UntoldFind P₁ P₂ (m + ⌈1 / δ⌉₊) (m + ⌈1 / δ⌉₊ + ⌈√βsq⌉₊) (n, m, q, βsq, δ) 𝒪 n factor ∧
        UntoldFind Q₁ Q₂ (m + ⌈1 / δ⌉₊) (m + ⌈1 / δ⌉₊ + ⌈γ⌉₊) (n, m, q, γ, δ) 𝒪 n factor)

/-- Corollary 9.1 (c) with the last claim, for the problem `A m γ` in rank `m`: with a solver for it, `P` is an
oracle `𝒪'` for SIS with `β² = ⌊9 γ² m⌋`; if `q ≥ C γ √(m n log n)`, with `𝒪'` and `δ = 1/2`, `P₁` and `P₂` find the
filtration by minima in rank `n` and solve CVP in rank `n - 1`. So do programs `Q₁`, `Q₂` that query the
solver itself. -/
def FromSolverFor (C : ℕ) (P₁ P₂ : PolyOracleProgram) {I V : ℕ → Type} [∀ m, Enc (I m)] [∀ m, Enc (V m)]
    (A : ∀ m, ℝ → Search (I m) fun _ => V m) : Prop :=
  ∃ P Q₁ Q₂ : PolyOracleProgram, ∀ (n m q : ℕ) [NeZero q] (γ : ℚ) (𝒪),
    2 ≤ n → 1 ≤ m → 2 ≤ q → q.Coprime 3 → 4 * m * q ^ n ≤ 2 ^ (m - 1) → 1 ≤ γ →
    RandomFunction.Solves 𝒪 (A m γ) (2 / 3) → let βsq := ⌊9 * γ ^ 2 * m⌋₊
    ∃ 𝒪', (∀ x, P.Runs 0 (γ, x) 𝒪.spec ⊤ m (· = 𝒪' x)) ∧
      1 / 2 ≤ RandomFunction.success 𝒪' (SIS n m q √βsq) (uniformLaw _) ∧
      (C * γ * √(m * n * logb 2 n) ≤ q → let factor := C * γ * √(m * n * logb 2 (n * m * γ * 2))
        UntoldFind P₁ P₂ (m + 2) (m + 2 + ⌈√βsq⌉₊) (n, m, q, βsq, (1 / 2 : ℚ)) 𝒪' n factor ∧
        UntoldFind Q₁ Q₂ m (m + ⌈γ⌉₊) (n, m, q, γ) 𝒪 n factor)

/-- Corollary 9.1 (c) and the last claim: a solver for SVP, SIVP, SMP, SAP or CVP yields an oracle for SIS, with which
the algorithms `P₁`, `P₂` of Theorem A find the filtration by minima and solve CVP (`FromSolverFor`). -/
def Corollary_9_1c_detailed : Prop := ∃ C₀ P₁ P₂, ReducesToSIS C₀ P₁ P₂ ∧ ∃ C, FromSolverFor C P₁ P₂ SVP ∧
  FromSolverFor C P₁ P₂ SIVP ∧ FromSolverFor C P₁ P₂ SMP ∧ FromSolverFor C P₁ P₂ SAP ∧ FromSolverFor C P₁ P₂ CVP

/-- `Theorem_10_2` for programs that do not read the number `u`. -/
def Theorem_10_2_detailed : Prop := ∃ (C : ℕ) (P : PolyOracleProgram), ∀ (a d m q βsq : ℕ) [NeZero q] (δ : ℚ) (𝒪),
  let n := 2 ^ a * d
  2 ≤ n → 1 ≤ m → IsPrimePow q → 1 ≤ βsq → 0 < δ → δ ≤ 1 → C * √βsq * √(n * logb 2 n) ≤ q →
  δ ≤ RandomFunction.success 𝒪 (ModuleSIS (2 ^ a) d m q √βsq) (uniformLaw _) →
    let A := AllSublattices n (C * √βsq * √(n * logb 2 (n * m / δ))) (C * √βsq * √n) ((δ / (n * m)) ^ C)
    UntoldSolves P (m + ⌈1 / δ⌉₊) (2 ^ a, d, m, q, βsq, δ) 𝒪
      ⟨fun B => HasIndependentColumns B ∧ IsModuleLattice (2 ^ a) B, A.IsSolution⟩
      (1 - 2⁻¹ ^ n)

/-- `Theorem_11_1` for programs that do not read the number `u`. -/
def Theorem_11_1_detailed : Prop := ∃ (C : ℕ) (P₁ P₂ : PolyOracleProgram), ∀ (n m q βsq βinf : ℕ) [NeZero q] (δ : ℚ)
    (𝒪),
  2 ≤ n → 2 ≤ m → 2 ≤ q → 1 ≤ βinf → βinf ^ 2 ≤ βsq → βsq < q ^ 2 → 0 < δ → δ ≤ 1 →
  δ ≤ RandomFunction.success 𝒪 (SISIn n m q {z | √(∑ j, z j ^ 2 : ℤ) ≤ √βsq ∧ ∀ j, |z j| ≤ βinf}) (uniformLaw _) →
    let γ := C * √βsq * √(n * logb 2 (n * m * βinf / δ) / (1 - βsq / q ^ 2))
    UntoldFind P₁ P₂ (m + βinf + ⌈1 / δ⌉₊) (m + βinf + ⌈1 / δ⌉₊) (n, m, q, βsq, βinf, δ) 𝒪 n γ

/-- `Corollary_11_2` for programs that do not read the number `u`. -/
def Corollary_11_2_detailed : Prop := ∃ (C : ℕ) (P₁ P₂ : PolyOracleProgram), ∀ (n m q : ℕ) [NeZero q] (δ : ℚ) (𝒪),
  2 ≤ n → 2 ≤ m → 2 ≤ q → m < q ^ 2 → 0 < δ → δ ≤ 1 → δ ≤ RandomFunction.success 𝒪 (Collision n m q) (uniformLaw _) →
    let γ := C * √(n * m * logb 2 (n * m / δ) / (1 - m / q ^ 2))
    UntoldFind P₁ P₂ (m + ⌈1 / δ⌉₊) (m + ⌈1 / δ⌉₊) (n, m, q, δ) 𝒪 n γ

/-! ## Algorithms over a subroutine (Sections 4, 6 and 8) -/

open DilateReduce in
/-- Theorem 4.5, for all runs of Algorithm 4.4, with `s = η_ε(ℤ) d` and `L' = A⁻¹ M`. (a) For arbitrary answers: at most
`3 n² + 1` calls, on admissible pairs of polynomial bit length; at every point `L'` is a primitive sublattice of `L`,
`‖A⁻¹‖ ≤ 1`, and `A`, `A⁻¹` have polynomial bit length. (b) If each answer so far is correct with some factor, then
`L_(s) ⊆ L'` and `‖A y‖ ≤ 1.2 ‖y‖` on its span. (c) A run whose answers are correct with factor `γ₀` returns a basis of
a primitive sublattice that contains `L_(s)`, and vectors of it of norm at most `2 γ₀ s` that span it. The time in (a):
a deterministic program halts in polynomial time, and its calls and output are those of a run. The input holds `n` in
unary, as the matrix `A` is returned also for an empty basis. -/
def Theorem_4_5 : Prop := ∃ (P : BitwiseOracleProgram) (c : ℕ), ∀ (n : ℕ) (B : List (RatVector n)) (d : ℚ),
  2 ≤ n → LinearIndependent ℝ (points B) → 0 < d →
  let x := (UnaryNumber.mk n, B, d)
  let L := spannedLattice (points B)
  let N (ε : ℝ) := smoothTerm ε L (integerSmoothing ε * d)
  let correct (ε γ₀ : ℝ) (call : Call n) := ∃ a ∈ call.2, (CorrectAnswer n ε γ₀).IsSolution call.1 a
  let any : OracleClass (List (RatVector n) × ℚ) fun _ => List (RatVector n) ⊕ RatVector n := fun _ => .univ
  (∀ calls A M, CallsOn B d calls A M → IsAdmissiblePair M (2 * d) ∧ bitSize (M, 2 * d) ≤ 2 * (bitSize x + 1) ^ c) ∧
  (∀ calls reduced A M, Reaches B d calls reduced A M →
    let L' := spannedLattice (points (M.map (A⁻¹ *ᵥ ·)))
    calls.length ≤ 3 * n ^ 2 ∧ IsSaturated L' L ∧ IsUnit A ∧
    (∀ y, ‖toEuclideanLin (A⁻¹.map ((↑) : ℚ → ℝ)) y‖ ≤ ‖y‖) ∧ bitSize (A, A⁻¹) ≤ 2 * (bitSize x + 1) ^ c ∧
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, (∀ call ∈ calls, ∃ γ₀, correct ε γ₀ call) →
      N ε ≤ L' ∧ ∀ y ∈ linearSpan (N ε), ‖toEuclideanLin (A.map ((↑) : ℚ → ℝ)) y‖ ≤ 1.2 * ‖y‖) ∧
  (∀ calls o, Returns B d calls o → calls.length ≤ 3 * n ^ 2 + 1 ∧
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ γ₀, (∀ call ∈ calls, correct ε γ₀ call) →
      ∃ y ∈ o, let L' := spannedLattice (points y.2.1)
        LinearIndependent ℝ (points y.2.1) ∧ IsSaturated L' L ∧ N ε ≤ L' ∧
        (∀ u ∈ y.2.2, toSpace u ∈ L' ∧ ‖toSpace u‖ ≤ 2 * γ₀ * (integerSmoothing ε * d)) ∧
        Submodule.span ℝ (.range (points y.2.2)) = .span ℝ (.range (points y.2.1))) ∧
  P.RunsOver 1 x any (fun q => IsAdmissiblePair q.1 q.2 ∧ q.2 = 2 * d ∧ bitSize q ≤ 2 * (bitSize x + 1) ^ c)
    (3 * n ^ 2 + 1) ∧ P.Finds x any 1 (fun _ : CutOut n => True) ∧
  P.Returns x any ⊤ fun o log => ∃ calls, Letter.AreCalls calls log ∧ Returns B d calls o

/-- Corollary 4.6: a deterministic program with at most `9 n⁴` calls, on admissible pairs of polynomial bit length.
(a) In a run with correct answers the output approximates the smoothing filtration within `4 γ₀`. (b) If the answer to
each call is correct with probability at least `1 - e`, given all that precedes, this holds with probability at least
`1 - 9 n⁴ e`. The input holds `n` in unary, as in Theorem 4.5; here the basis determines it. -/
def Corollary_4_6 : Prop := ∃ (P : BitwiseOracleProgram) (c : ℕ), ∀ (n : ℕ) (B : List (RatVector n)),
  2 ≤ n → LinearIndependent ℝ (points B) → B ≠ [] →
  let x := (UnaryNumber.mk n, B)
  let any : OracleClass (List (RatVector n) × ℚ) fun _ => List (RatVector n) ⊕ RatVector n := fun _ => .univ
  P.RunsOver 1 x any (fun q => IsAdmissiblePair q.1 q.2 ∧ bitSize q ≤ 2 * (bitSize x + 1) ^ c) (9 * n ^ 4) ∧
  P.Finds x any 1 (IsFullList (spannedLattice (points B))) ∧
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ γ₀,
    let good := ApproximatesSmoothing ε (4 * γ₀) (spannedLattice (points B))
    P.Returns x ((CorrectAnswer n ε γ₀).spec 1) good ∧
      ∀ e ≥ 0, P.FindsIfSolved x (CorrectAnswer n ε γ₀) (1 - e) (1 - 9 * n ^ 4 * e) good

/-- Theorem 6.6: the smoothing filtration within `8 b P` from trials. -/
def Theorem_6_6 : Prop :=
  ∃ (Q : BitwiseOracleProgram) (c : ℕ), ∀ (n : ℕ) (ε : ℝ) (b P κ K η : ℚ) (B : List (RatVector n)),
  TrialNumbers n ε b P κ K η → LinearIndependent ℝ (points B) → B.length = n →
  FindsFromTrials Q c n ε b P κ K False (n + ⌈K⌉₊ + ⌈1 / κ⌉₊) (B, b, P, κ, K, η)
    (ApproximatesSmoothing ε (8 * b * P) (spannedLattice (points B)))

/-- Theorem 8.3, for `n = k + 1`: CVP within `20 b P η_ε(ℤ)` in rank `n - 1` from trials with (Differences). -/
def Theorem_8_3 : Prop :=
  ∃ (Q : BitwiseOracleProgram) (c : ℕ), ∀ (k : ℕ) (ε : ℝ) (b P κ K η : ℚ) (B : List (RatVector k)) (t : RatVector k),
  TrialNumbers (k + 1) ε b P κ K η → LinearIndependent ℝ (points B) → B.length = k →
  FindsFromTrials Q c (k + 1) ε b P κ K True (k + 1 + ⌈K⌉₊ + ⌈1 / κ⌉₊ + ⌈b * P * η⌉₊) (B, t, b, P, κ, K, η) fun v =>
    toSpace v ∈ spannedLattice (points B) ∧ ∀ y ∈ spannedLattice (points B),
      ‖toSpace v - toSpace t‖ ≤ 20 * b * P * integerSmoothing ε * ‖y - toSpace t‖

/-! ## Part 2: dimension-preserving reductions -/

/-- With an oracle for Hermite-SVP in a random lattice or its dual, `P` solves SIVP within `C √n g`. With every oracle
it makes at most `C n²/δ` queries, which are non-adaptive. -/
def SivpFromRandomLattices (C : ℕ) (P : PolyOracleProgram) (n : ℕ) (g δ : ℚ) : Prop :=
  (∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (HermiteSVPOrDual n g) (randomLattice n) →
    UntoldSolves P ⌈δ⁻¹⌉₊ (g, δ) 𝒪 (SIVP n (C * √n * g)) (1 - 2⁻¹ ^ n)) ∧
  HaltsOnBases P ⌈δ⁻¹⌉₊ (g, δ) n ∧ ∀ B : RatMatrix n n, HasIndependentColumns B → P.IgnoresAnswers ⌈δ⁻¹⌉₊ ((g, δ), B) ∧
    P.Asks (O := fun _ : RatMatrix n n => RatVector n × Bool) ⌈δ⁻¹⌉₊ ((g, δ), B) (fun _ => .univ)
      (·.length ≤ C * n ^ 2 / δ)

/-- The statement of Theorem B for the constant `C` and the algorithms `P₁`, `P₂`, `P₃`. Each program is given only the
numbers of its part. In (b) `P₂'` returns the first shortest one among the vectors that `P₂` finds: its output has this
law, for every oracle. -/
def PreservesDimension (C : ℕ) (P₁ P₂ P₂' P₃ : PolyOracleProgram) : Prop := ∀ n ≥ 2, ∀ g γ δ : ℚ,
  0 < g → 1 ≤ γ → 4 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  SivpFromRandomLattices C P₁ n g δ ∧
  (∀ 𝒪, RandomFunction.Solves 𝒪 (SIVP n γ) (2 / 3) → let factor := C * √n ^ 3 * √(logb 2 n) * γ ^ 2
    UntoldSolves P₂ 0 γ 𝒪 (MinimaFiltration n factor) (1 - 2⁻¹ ^ n) ∧
      UntoldSolves P₂' 0 γ 𝒪 (SVP n factor) (1 - 2⁻¹ ^ n)) ∧
  (∀ (𝒪 : RandomFunction (RatMatrix n n) fun _ => Fin n → RatVector n) (B : RatMatrix n n), HasIndependentColumns B →
    ∃ μ : PMF (Option (Fin n → RatVector n)), P₂.Runs 0 (γ, B) 𝒪.spec ⊤ ⊤ (· = μ) ∧
      P₂'.Runs 0 (γ, B) 𝒪.spec ⊤ ⊤ (· = μ.map (·.bind fun v => shortest (.ofFn v)))) ∧
  (∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (HSVP n g) (randomLattice n) →
    UntoldSolves P₃ ⌈δ⁻¹⌉₊ (g, δ) 𝒪 (MinimaFiltration n (C * √n ^ 3 * √(logb 2 (n / δ)) * g ^ 2)) (1 - 2⁻¹ ^ n)) ∧
  HaltsOnBases P₃ ⌈δ⁻¹⌉₊ (g, δ) n

/-- Theorem B, all in rank `n`: (a) SIVP from Hermite-SVP for a random lattice or its dual; (b) the filtration by
minima, in particular SVP, from a solver for SIVP; (c) the filtration from Hermite-SVP for a random lattice. The time
bounds, and the number of queries in (a), hold also if no such oracle exists. -/
def Theorem_B_detailed : Prop := ∃ C P₁ P₂ P₂' P₃, PreservesDimension C P₁ P₂ P₂' P₃

/-- After Theorem B, the partial converse to part (a): for most lattices drawn from `𝒲_n`, every vector of a solution of
`SIVP_γ` solves Hermite-SVP within `O(√n) γ`. -/
def Remark_B_converse : Prop := ∃ n₀ C : ℕ, ∀ n ≥ n₀, 1 - 2⁻¹ ^ n ≤ (randomLattice n).prob
  {B | ∀ γ : ℝ, 1 ≤ γ → ∀ v, (SIVP n γ).IsSolution B v → ∀ i, (HSVP n (C * √n * γ)).IsSolution B (v i)}

/-- The statement of Corollary 16.4 for the constant `C` and the algorithm `P`. -/
def ReducesToRandomSIVP (C : ℕ) (P : PolyOracleProgram) : Prop := ∀ n ≥ 2, ∀ γ δ : ℚ, 1 ≤ γ → 4 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  ∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (SIVP n γ) (randomLattice n) →
    UntoldSolves P ⌈δ⁻¹⌉₊ (γ, δ) 𝒪 (SIVP n (C * n * γ)) (1 - 2⁻¹ ^ n)

/-- After Theorem B: for the same algorithms, its oracles may have state, as in Remark 8.6; so may that of
Corollary 16.4 (`P₄`). The number of queries of `P₁` and their non-adaptivity hold for every oracle
(`SivpFromRandomLattices`). -/
def Theorem_B_stateful : Prop := ∃ C P₁ P₂ P₂' P₃ P₄, PreservesDimension C P₁ P₂ P₂' P₃ ∧ ReducesToRandomSIVP C P₄ ∧
  ∀ n ≥ 2, ∀ g γ δ : ℚ, 0 < g → 1 ≤ γ → 4 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  SolvesWithState P₁ ⌈δ⁻¹⌉₊ (g, δ) {𝒪 | δ ≤ RandomFunction.success 𝒪 (HermiteSVPOrDual n g) (randomLattice n)}
    (SIVP n (C * √n * g)) (1 - 2⁻¹ ^ n) ∧
  SolvesWithState P₂ 0 γ {𝒪 | RandomFunction.Solves 𝒪 (SIVP n γ) (2 / 3)}
    (MinimaFiltration n (C * √n ^ 3 * √(logb 2 n) * γ ^ 2)) (1 - 2⁻¹ ^ n) ∧
  SolvesWithState P₂' 0 γ {𝒪 | RandomFunction.Solves 𝒪 (SIVP n γ) (2 / 3)}
    (SVP n (C * √n ^ 3 * √(logb 2 n) * γ ^ 2)) (1 - 2⁻¹ ^ n) ∧
  SolvesWithState P₃ ⌈δ⁻¹⌉₊ (g, δ) {𝒪 | δ ≤ RandomFunction.success 𝒪 (HSVP n g) (randomLattice n)}
    (MinimaFiltration n (C * √n ^ 3 * √(logb 2 (n / δ)) * g ^ 2)) (1 - 2⁻¹ ^ n) ∧
  SolvesWithState P₄ ⌈δ⁻¹⌉₊ (γ, δ) {𝒪 | δ ≤ RandomFunction.success 𝒪 (SIVP n γ) (randomLattice n)}
    (SIVP n (C * n * γ)) (1 - 2⁻¹ ^ n)

/-- `Abstract_random_lattices` for programs that do not read the number `u`. -/
def Abstract_random_lattices_detailed : Prop := ∃ (C : ℕ) (P₁ P₂ : PolyOracleProgram), ∀ n ≥ 2, ∀ g δ : ℚ,
  0 < g → 4 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 → ∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (HSVP n g) (randomLattice n) →
    UntoldSolves P₁ ⌈δ⁻¹⌉₊ (g, δ) 𝒪 (SIVP n (C * √n * g)) (1 - 2⁻¹ ^ n) ∧
    UntoldSolves P₂ ⌈δ⁻¹⌉₊ (g, δ) 𝒪 (SVP n (C * √n ^ 3 * √(logb 2 (n / δ)) * g ^ 2)) (1 - 2⁻¹ ^ n)

/-- `Corollary_16_4` for programs that do not read the number `u`. -/
def Corollary_16_4_detailed : Prop := ∃ C P, ReducesToRandomSIVP C P

/-- Proposition 16.1: Theorem B (a) for `δ ≥ 2^(1-n)`. -/
def Proposition_16_1 : Prop := ∃ (C : ℕ) (P : PolyOracleProgram), ∀ n ≥ 2, ∀ g δ : ℚ, 0 < g → 2 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  SivpFromRandomLattices C P n g δ

/-- Corollary 16.6: for `δ ≥ 2^(3-n)`, SIVP within `C √n g` from an oracle that succeeds on all perturbed Haar-random
lattices, after at most `C n²/δ` queries, which are bases of bit length polynomial in `n`. The time bound holds also if
no such oracle exists. -/
def Corollary_16_6_detailed : Prop :=
  ∃ (C : ℕ) (P : PolyOracleProgram), ∀ n ≥ 2, ∀ g δ : ℚ, 0 < g → 8 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  HaltsOnBases P ⌈δ⁻¹⌉₊ (g, δ) n ∧
    ∀ 𝒪, (∀ ν, IsPerturbedHaar ν → δ ≤ RandomFunction.success 𝒪 (HermiteSVPOrDual n g) ν) →
    UntoldSolves P ⌈δ⁻¹⌉₊ (g, δ) 𝒪 (SIVP n (C * √n * g)) (1 - 2⁻¹ ^ n) ⌊C * n ^ 2 / δ⌋₊
      fun Θ => HasIndependentColumns Θ ∧ bitSize Θ ≤ n ^ C

/-- Theorem 17.2: from primal-dual pairs, vectors that approximate the filtration by minima and the smoothing
filtration relative to `ε = (δ/n)^C` (Definition 3.8). The time bound holds also if no such oracle exists. -/
def Theorem_17_2_detailed : Prop :=
  ∃ (C : ℕ) (P : PolyOracleProgram), ∀ n ≥ 2, ∀ g g' δ : ℚ, 0 < g → 0 < g' → 2 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  HaltsOnBases P ⌈δ⁻¹⌉₊ (g, g', δ) n ∧ ∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (PrimalDualPair n g g') (randomLattice n) →
    UntoldSolves P ⌈δ⁻¹⌉₊ (g, g', δ) 𝒪 ⟨HasIndependentColumns, fun B v =>
      (MinimaFiltration n (C * √(n * logb 2 (n / δ)) * g * g')).IsSolution B v ∧
        (SmoothingFiltration n ((δ / n) ^ C) (C * √n * g * g')).IsSolution B v⟩ (1 - 2⁻¹ ^ n)

/-- After Theorem B: for the same reductions, the solvers in Corollary 17.5 may have state. -/
def Corollary_17_5_stateful : Prop :=
  (∃ (C : ℕ) (P : PolyOracleProgram), ∀ n ≥ 2, ∀ γ : ℚ, 1 ≤ γ → let A := CVP n (C * γ ^ 4 * √n ^ 7 * logb 2 n)
    P.Reduces 0 γ A (SIVP (n + 1) γ) (2 / 3) ∧
      SolvesInEveryState P 0 γ {𝒪 | RandomFunction.Solves 𝒪 (SIVP (n + 1) γ) (2 / 3)} A (2 / 3)) ∧
  ∃ e : ℕ, ∀ i j, ∃ d ≤ 1, ∃ P : PolyOracleProgram, ∀ n ≥ 2, ∀ γ : ℚ, 1 ≤ γ → let A := latticeProblem n ((n * γ) ^ e) i
    P.Reduces 0 γ A (latticeProblem (n + d) γ j) (2 / 3) ∧
      SolvesInEveryState P 0 γ {𝒪 | RandomFunction.Solves 𝒪 (latticeProblem (n + d) γ j) (2 / 3)} A (2 / 3)

/-- Remark 14.3, which the text after Definition 12.2 reports: `rejectionSampling` succeeds with probability
`c_𝒲/4 > 0.17`, and then `H` is the Hermite normal form of a lattice drawn from `𝒲_n`. -/
def Remark_14_3 : Prop := ∃ C, ∀ n ≥ C, let c := weightConstant n / 4
  (rejectionSampling n).prob {o | o ≠ none} = c ∧ 0.17 < c ∧
    ∀ H, (rejectionSampling n).real (some H) / c = (randomLattice n).real (H.map (↑))

open scoped Matrix.Norms.L2Operator Pointwise in
/-- Theorem 14.4, for every function `reduce` that returns Siegel-reduced bases, as the LLL algorithm does: for an
eligible `ℒ`, `Y = S ℒ^*`, `Γ = σ⁻¹ B ℤ^n` and a matrix `U` with `U Y ⊆ Γ` and `‖U - Id‖ ≤ 0.9`, the oracle is queried
on `ℒ` with `Ũ = σ U` with probability `(1 + θ) (c_𝒲/4) 𝒲_n(ℒ) det Hom(Y, Γ) φ(U)`, `|θ| ≤ 2^(-9n)`. By (13.1),
`det Hom(Y, Γ) = (det Γ / det Y)^n`; `φ` is the Gaussian density of width `r`. -/
def Theorem_14_4 : Prop := ∃ C, ∀ n ≥ C, ∀ reduce : RatMatrix n n → RatMatrix n n,
  (∀ B, HasIndependentColumns B → latticeOf (reduce B) = latticeOf B ∧
    Euclid.IsSiegelReduced fun j => toSpace ((reduce B).col j)) →
  ∀ (B : RatMatrix n n) (s : ℚ) (σ : ℝ) (H : Matrix (Fin n) (Fin n) ℤ) (U : Matrix (Fin n) (Fin n) ℝ),
    let ℒ := latticeOf (H.map (↑) : RatMatrix n n)
    let Y := (dilation n : ℝ) • Euclid.dual ℒ
    let Γ := σ⁻¹ • latticeOf B
    HasIndependentColumns B → 0 < s → σ ∈ Set.Icc (s : ℝ) (2 ^ (2 * n) * s) → IsEligible reduce H →
    (∀ y ∈ Y, .toLp 2 (U *ᵥ y.ofLp) ∈ Γ) → ‖U - 1‖ ≤ 0.9 →
    ∃ θ : ℝ, |θ| ≤ 2⁻¹ ^ (9 * n) ∧
      (queryLaw reduce B s σ).prob {o | ∃ V N, o = some (V, N) ∧ V.map (↑) = σ • U ∧
        latticeOf (Nᵀ.map (↑) : RatMatrix n n) = ℒ} =
        (1 + θ) * (weightConstant n / 4) * (randomLattice n).real (H.map (↑)) *
          (Euclid.covolume Γ / Euclid.covolume Y) ^ n * gaussianDensity (1 / (10 * √n)) U

/-! ## Part 3: quantum reductions -/

/-- The statement of Theorem C for the constant `C`. -/
def ReducesToLWE (C : ℕ) : Prop := ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ Q : QuantumAlgorithm,
  ∀ (n k m q p : ℕ) [NeZero q] (α δ : ℚ) (solver) (D : QuantumCircuit 𝒢.Gate) (σ) (B : RatMatrix n n),
    AdmissibleNumbers n k m q α δ → D.WellFormed → AttacksLWE solver k m q p α δ (outputLaw D σ) →
    HasIndependentColumns B →
    let ε := smoothingError C n m α δ
    Q.Finds ⌈m / δ⌉₊ ((solver, k, m, q, p, α, δ), B) D (fun v =>
      (AllSublattices n (C * n * √(logb 2 (n * m * log (2 / α) / δ)) / α) (C * n / α) ε).IsSolution B v ∧
        (SmoothingFiltration n ε (C * n / α)).IsSolution B v) (1 - 2⁻¹ ^ n) σ

/-- Theorem C as in `Theorem_C`, also on the quantum machine and with coherent calls (`QuantumAlgorithm.Finds`). By the
text after the theorem, the vectors also approximate the smoothing filtration within `C n / α`. -/
def Theorem_C_detailed : Prop := ∃ C, ReducesToLWE C

/-- Abstract, third sentence, and the text after Theorem C: search SVP, and also SMP and SIVP, reduce to search and
decision LWE, with the hypotheses of Theorem C. -/
def Abstract_LWE_detailed : Prop := ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ Q₁ Q₂ : QuantumAlgorithm,
  ∀ (n k m q p : ℕ) [NeZero q] (α δ : ℚ) (solver) (D : QuantumCircuit 𝒢.Gate) (σ) (B : RatMatrix n n),
    AdmissibleNumbers n k m q α δ → D.WellFormed → AttacksLWE solver k m q p α δ (outputLaw D σ) →
    HasIndependentColumns B →
    let γ := C * n * √(logb 2 (n * m * log (2 / α) / δ)) / α
    Q₁.Finds ⌈m / δ⌉₊ ((solver, k, m, q, p, α, δ), B) D ((SVP n γ).IsSolution B) (1 - 2⁻¹ ^ n) σ ∧
    Q₂.Finds ⌈m / δ⌉₊ ((solver, k, m, q, p, α, δ), B) D
      (fun v => (SMP n γ).IsSolution B v ∧ (SIVP n γ).IsSolution B v) (1 - 2⁻¹ ^ n) σ

/-- The statements of Theorems C and 18.1 for the constants `C` and `C'`. -/
def FindsSublatticeBetween (C C' : ℕ) : Prop := 1 ≤ C' ∧ ReducesToLWE C ∧
  ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ Q : QuantumAlgorithm,
  ∀ (n k m q p : ℕ) [NeZero q] (α δ : ℚ) (solver) (D : QuantumCircuit 𝒢.Gate) (σ) (B : RatMatrix n n) (s : ℚ),
    AdmissibleNumbers n k m q α δ → D.WellFormed → AttacksLWE solver k m q p α δ (outputLaw D σ) →
    HasIndependentColumns B → 0 < s → C' * log (n * m * log (2 / α) / δ) ≤ n →
    Q.Finds ⌈m / δ⌉₊ ((solver, k, m, q, p, α, δ), B, s) D (fun ((U, V) : List (RatVector n) × List (RatVector n)) =>
      (BasisBetween n (smoothingError C n m α δ) (C' * √n / α)).IsSolution (B, s) U ∧
        IsFullList (spannedLattice (points U)) V ∧ ∀ i, ‖points V i‖ ≤ C' * n / α * s) (1 - 2⁻¹ ^ n) σ

/-- Theorem 18.1, with the number `ε` of Theorem C: for `n ≥ C' ln (n m ln (2/α) / δ)` and `s > 0`, a basis `U` of a
primitive sublattice between `L_(s)` and `L_(C' √n s / α)`, and as many independent vectors `V` of it of norm at most
`(C' n / α) s`. -/
def Theorem_18_1_detailed : Prop := ∃ C C', FindsSublatticeBetween C C'

/-- Corollary 18.2: the filtration by minima in rank `n` within `O(n √(m log m) γ)` from a circuit that solves
`GapSVP_γ` in rank `m + 1` on the instances of bit length at most `φ(m + b₀)`, where `b₀` is the bit length of `γ`. For
`γ ≤ n^c` one can take the number `m = O_c(n)` of the proof, and the factor is `O_c(n^(3/2) √(log n) γ)`. Beyond the
print, the circuit may have advice. -/
def Corollary_18_2_detailed : Prop := ∃ C degree : ℕ,
  (∀ 𝒢 : GateSet, 𝒢.Standard → ∃ Q : QuantumAlgorithm,
    ∀ (n m : ℕ) (γ : ℚ) (D : QuantumCircuit 𝒢.Gate) (σ) (B : RatMatrix n n), GapNumbersAdmissible n m γ → D.WellFormed →
      SolvesGapSVP degree m γ (asDecider D σ) → HasIndependentColumns B →
      Q.Finds m ((m, γ), B) D ((MinimaFiltration n (C * n * √(m * logb 2 m) * γ)).IsSolution B) (1 - 2⁻¹ ^ n) σ) ∧
  ∀ c : ℕ, ∃ n₀ M₀ M : ℕ, ∀ n ≥ 2, let m := gapRank c n₀ M₀ n
    m ≤ M * n ∧ C * n * √(m * logb 2 m) ≤ M * n ^ (3 / 2 : ℝ) * √(logb 2 n) ∧
      ∀ γ : ℚ, 1 ≤ γ → γ ≤ n ^ c → GapNumbersAdmissible n m γ

/-- Abstract, last paragraph: for `γ ≤ n^c`, search SVP within `O_c(n^(3/2) √(log n)) γ` reduces to `GapSVP_γ` in rank
`m + 1 = O_c(n)`; the number `m`, which is given, and the circuit are as in Corollary 18.2. -/
def Abstract_GapSVP_detailed : Prop := ∃ degree : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ Q : QuantumAlgorithm,
  ∀ c : ℕ, ∃ n₀ M₀ M : ℕ, ∀ n ≥ 2, let m := gapRank c n₀ M₀ n
    m + 1 ≤ M * n ∧ ∀ (γ : ℚ) (D : QuantumCircuit 𝒢.Gate) (σ) (B : RatMatrix n n), 1 ≤ γ → γ ≤ n ^ c →
    D.WellFormed → SolvesGapSVP degree m γ (asDecider D σ) → HasIndependentColumns B →
    Q.Finds m ((m, γ), B) D ((SVP n (M * n ^ (3 / 2 : ℝ) * √(logb 2 n) * γ)).IsSolution B) (1 - 2⁻¹ ^ n) σ

/-- Theorem 19.6, the quantum step: a decoder with success probability `S = 1 - f` shows `ρ_s(X^*) ≤ 1/S`, and `N` runs
of QSample with it yield samples from the `D_(X, r_j)` up to `√(3 f N) + N 2^(-n)`. -/
def Theorem_19_6 : Prop := QuantumStep

/-- Proposition 23.1, with the numbers `ε` and `C'` of Theorem 18.1: for `q ≥ 2^(n/2)` and a distinguisher `T` that is
given as an oracle, classical algorithms find (a) the sublattice of that theorem, and (b) a nondecreasing family of
subspaces `S_r` with finitely many values, given by numbers and generators, between the spans of the lattice vectors of
norm at most `r` and at most `γ r`, `γ = C'' n η_ε(ℤ) / α`. -/
def Proposition_23_1_detailed : Prop := ∃ (C C' C'' : ℕ) (P P' : PolyOracleProgram),
  FindsSublatticeBetween C C' ∧ P.Untold ∧ P'.Untold ∧
  ∀ (n k m q p : ℕ) [NeZero q] (α δ : ℚ) (T), AdmissibleNumbers n k m q α δ → C' * log (n * m * log (2 / α) / δ) ≤ n →
    √2 ^ n ≤ q → DistinguishesLWE k m q p α δ (RandomFunction.test T) →
    let ε := smoothingError C n m α δ
    ∀ B : RatMatrix n n, HasIndependentColumns B →
      (∀ s : ℚ, 0 < s → P.Runs (⌈m / δ⌉₊ + k + p) ((k, m, q, p, α, δ), B, s) T.spec ⊤ ⊤ fun μ =>
        1 - 2⁻¹ ^ n ≤ μ.prob {o | ∃ U ∈ o, (BasisBetween n ε (C' * √n / α)).IsSolution (B, s) U}) ∧
      P'.Runs (⌈m / δ⌉₊ + k + p) ((k, m, q, p, α, δ), B) T.spec ⊤ ⊤ fun μ =>
        1 - 2⁻¹ ^ n ≤ μ.prob {o | ∃ y ∈ o,
          let S (r : ℝ) :=
            Submodule.span ℝ {x | ∃ z ∈ (y : List (ℚ × List (RatVector n))), z.1 ≤ r ∧ ∃ v ∈ z.2, x = toSpace v}
          ∀ r > 0, Submodule.span ℝ {x | x ∈ latticeOf B ∧ ‖x‖ ≤ r} ≤ S r ∧
            S r ≤ Submodule.span ℝ {x | x ∈ latticeOf B ∧ ‖x‖ ≤ C'' * n * integerSmoothing ε / α * r}}

/-- The first sentence after Problem 23.2: for `g = √(2r)` and rank `r ≥ 16` the problem is solved in quantum polynomial
time if the algorithm is given as a circuit over the gate set; a Boolean circuit with coins is first written with NOT,
controlled-NOT, Toffoli and Hadamard gates (Lemma 19.4). Beyond the print, the circuit may be quantum and have advice;
the probability `1 - 2^(-r)` comes from Corollary 19.7. -/
def Remark_23_2a : Prop := ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ Q : QuantumAlgorithm,
  ∀ (d r : ℕ) (B : RatMatrix d r) (s : ℚ) (l) (D : QuantumCircuit 𝒢.Gate) (σ), 16 ≤ r → D.WellFormed →
    DecodesDual B s l (asSolver D σ) → Q.Finds 0 (d, r, B, s, 2 ^ l) D (AreShort B s √(2 * r)) (1 - 2⁻¹ ^ r) σ

/-- The third sentence after Problem 23.2: a classical polynomial-time algorithm `R` that solves the problem for
`g = c √r` with probability `2/3` in every rank gives Theorem C classically for `q ≥ 2^(n/2)` and distinguishers, for
all `n ≥ 2` and with `c` times the factor. The distinguisher and the randomized algorithm of the problem are both
oracles or both Boolean circuits. `C` and `ε` are those of Theorem C; input and time are as in Proposition 23.1. The
program `P` contains `R`, so it is chosen after `R` and `c`. -/
def Remark_23_2b : Prop := ∃ C : ℕ, ReducesToLWE C ∧ ∀ (R : PolyOracleProgram) (c : ℕ), 1 ≤ c →
  let good (n m : ℕ) (α δ : ℚ) (B : RatMatrix n n) (v) :=
    let ε := smoothingError C n m α δ
    let factor := (C * c : ℕ) * n / (α : ℝ)
    (AllSublattices n ((C * c : ℕ) * n * √(logb 2 (n * m * log (2 / α) / δ)) / α) factor ε).IsSolution B v ∧
      (SmoothingFiltration n ε factor).IsSolution B v
  ((∀ (d r) (B : RatMatrix d r) (s : ℚ) (l) (𝒪), DecodesDual B s l 𝒪 → R.Runs 0 (d, r, B, s, 2 ^ l) 𝒪.spec ⊤ ⊤
      fun μ => 2 / 3 ≤ μ.prob {o | ∃ v ∈ o, AreShort B s (c * √r) v}) →
    ∃ P : PolyOracleProgram, P.Untold ∧ ∀ (n k m q p : ℕ) [NeZero q] (α δ : ℚ) (T) (B : RatMatrix n n),
      AdmissibleNumbers n k m q α δ → √2 ^ n ≤ q → DistinguishesLWE k m q p α δ (RandomFunction.test T) →
      HasIndependentColumns B →
      P.Runs (⌈m / δ⌉₊ + k + p) ((k, m, q, p, α, δ), B) T.spec ⊤ ⊤
        fun μ => 1 - 2⁻¹ ^ n ≤ μ.prob {o | ∃ v ∈ o, good n m α δ B v}) ∧
  ((∀ (d r) (B : RatMatrix d r) (s : ℚ) (l coins) (D : BoolCircuit), D.WellFormed (fun _ => 2) →
      DecodesDual B s l (circuitWithCoins coins D reading) →
      FindsAlone R 0 (d, r, B, s, 2 ^ l, UnaryNumber.mk coins, D) (AreShort B s (c * √r)) (2 / 3)) →
    ∃ P : PolyOracleProgram, P.Untold ∧ ∀ (n k m q p : ℕ) [NeZero q] (α δ : ℚ) (coins) (D : BoolCircuit)
      (B : RatMatrix n n), AdmissibleNumbers n k m q α δ → √2 ^ n ≤ q →
      DistinguishesLWE k m q p α δ (circuitWithCoins coins D List.head?).test → HasIndependentColumns B →
      FindsAlone P (⌈m / δ⌉₊ + k + p) ((k, m, q, p, α, δ), B, UnaryNumber.mk coins, D) (good n m α δ B)
        (1 - 2⁻¹ ^ n))

end QL.P02

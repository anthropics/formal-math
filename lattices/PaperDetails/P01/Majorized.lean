/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.Letters
public import PaperDetails.P01.Rows
public import PaperDefs.P01.PartTwo
public import PaperDetails.P01.SamplingOracles
public import PaperDetails.Common.Hermitian
public import PaperDetails.Common.Metrics
public import PaperDetails.Common.Oracle

/-! # Paper 1, Part 3: rank-two oracles, majorized forms and partitions (Sections 16 and 17) -/

@[expose] public section

namespace QL.P01

open Crypto Matrix Real

/-- Convention 17.6: `x ≃ B`, a power of two in `[B, 4B]`. -/
def IsPowerOfTwoNear (x : ℚ) (B : ℝ) : Prop := (∃ i : ℤ, x = 2 ^ i) ∧ B ≤ x ∧ x ≤ 4 * B

/-! ### Rank-two oracles -/

section RankTwoOracles

open NumberField Module Common

variable {N : ℕ} {E : Type} [Field E] [NumberField E] (θ : Basis (Fin N) ℚ E)

/-- An input of a rank-two oracle: a lattice of rank two and the number `e^(2ϰ)`. -/
abbrev PlaneQuery (N : ℕ) : Type := WrittenLattice N 2 × ℚ

/-- An answer of a rank-two oracle: a form, or the rows of a basis of a submodule. -/
abbrev PlaneAnswer (N : ℕ) : Type := Matrix (Fin 2) (Fin 2) (Fin N → ℚ) ⊕ List (List ℤ)

/-- Definition 17.7: `q` gives `U = (𝓞², r (z₁ - t z₂)² + z₂² / r)` and `e^(2ϰ) ≥ 1`; `r` and `e^(2ϰ)` are powers of
two. -/
def IsPlaneQuery (q : PlaneQuery N) (U : HermitianLattice E (Fin 2)) : Prop :=
  IsEncodingOf θ q.1 U ∧ U.carrierModule = directSumOfIdeals (fun _ => 1) ∧ 1 ≤ q.2 ∧ ∃ (i j : ℤ) (t : E), q.2 = 2 ^ i ∧
    q.1.2.map θ.equivFun.symm = !![2 ^ j, -(2 ^ j * t); -(2 ^ j * t), 2 ^ j * t ^ 2 + (2 ^ j)⁻¹]

/-- Any matrix, or any saturated submodule of `U`; Definition 17.7 has symmetric matrices and lines only. -/
def IsPlaneAnswer (q : PlaneQuery N) (U : HermitianLattice E (Fin 2)) : PlaneAnswer N → Prop :=
  Sum.elim ⊤ (IsHNFBasis θ q.1 U)

/-- Definition 17.7: an integral form `𝔥` with `𝔤 / 3 ≤ 𝔥 ≤ a₀ e^(2ϰ) 𝔤`, or a line of degree greater than `ϰ`. -/
def IsCorrectAnswer (a₀ : ℝ) (q : PlaneQuery N) (U : HermitianLattice E (Fin 2)) (y : PlaneAnswer N) : Prop :=
  IsPlaneAnswer θ q U y ∧ y.elim
    (fun form => let 𝔥 := form.map θ.equivFun.symm
      U.IsIntegralForm 𝔥 ∧ ∀ v, U.IsAtMostAt v ((1 / 3 : ℝ) • U.metric.gram v) (𝔥.map v) ∧
        U.IsAtMostAt v (𝔥.map v) ((a₀ * q.2) • U.metric.gram v))
    fun rows => moduleRank (submoduleOfRows θ q.1 U rows).1 = 1 ∧
      log q.2 / 2 < U.metric.degree (submoduleOfRows θ q.1 U rows).1

/-- The answers of the two oracles. -/
abbrev Reply (N : ℕ) : SamplingInstance ⊕ PlaneQuery N → Type :=
  Either (fun I => Fin I.rank → ℤ) fun _ => PlaneAnswer N

/-- The laws `samplers` for sampling instances, and answers with the property `allowed` for inputs of rank two. -/
def twoOracles (samplers : OracleClass SamplingInstance fun I => Fin I.rank → ℤ)
    (allowed : PlaneQuery N → HermitianLattice E (Fin 2) → PlaneAnswer N → Prop) : OracleClass _ (Reply N)
  | .inl I => samplers I
  | .inr q => PMF.map some '' {μ : PMF (PlaneAnswer N) | ∀ U, IsPlaneQuery θ q U → ∀ y ∈ μ.support, allowed q U y}

/-- Convention 17.8. Given `input`, the classical randomized program returns only `good` outputs, calls the sampling
oracle on instances of rank at most `rank` and the other on inputs that are `asked`, for every sampling oracle
and every rank-two oracle. If the latter is correct for `a₀`, the calls have at most `bits` bits; if, moreover, the
former is Gaussian, it takes at most `steps` steps on average, conditionally on all that precedes. Correct answers
exist, and `length` bounds their lengths. -/
def WithTwoOracles {α β : Type} [Enc α] [Enc β] (program : OracleProgram) (c : ℕ) (a₀ : ℝ)
    (input : α) (good : β → Prop) (asked : PlaneQuery N → Prop) (rank bits : ℕ) (steps : ℝ) : Prop :=
  ∃ length : PlaneQuery N → ℕ,
    (∀ q U y, IsPlaneQuery θ q U → IsCorrectAnswer θ a₀ q U y → bitSize y ≤ length q) ∧
    (∀ q, ∃ y, (∀ U, IsPlaneQuery θ q U → IsCorrectAnswer θ a₀ q U y) ∧ bitSize y ≤ length q) ∧
    let best := twoOracles θ (gaussianOracles c) (IsCorrectAnswer θ a₀)
    let lengths := Sum.elim (bitSize · ^ c) length
    SolvesByLetters program input (twoOracles θ (samplingOracles c) (IsPlaneAnswer θ)) best lengths
      (Sum.elim (fun I => I.IsValid ∧ I.rank ≤ rank) fun q => asked q ∧ ∃ U, IsPlaneQuery θ q U) good
      (.ofReal steps) ∧
    SolvesByLetters program input (twoOracles θ (samplingOracles c) (IsCorrectAnswer θ a₀)) best lengths
      (Sum.elim (bitSize · ≤ bits) (bitSize · ≤ bits)) good (.ofReal steps) ∧
    AfterEveryHistory program input best lengths steps

end RankTwoOracles

/-! ### Majorized forms and partitions -/

section MajorizedForms

open NumberField Module Finset

variable {N δ : ℕ} {E : Type} [Field E] [NumberField E] (θ : Basis (Fin N) ℚ E)

/-- Definition C.2: the number of binary digits of numerator and denominator. -/
def digits (x : ℚ) : ℝ := (max 1 x.num.natAbs.size + x.den.size : ℕ)

/-- A triple `(φ, G, s)` of two forms on `L_ν`, in the coordinates `x_Q`, and a number. -/
abbrev WrittenTriple (N : ℕ) (ν : Fin δ → ℕ) : Type :=
  Matrix (SemistandardTableau ν) (SemistandardTableau ν) (Fin N → ℚ) × Matrix (SemistandardTableau ν)
    (SemistandardTableau ν) (Fin N → ℚ) × ℚ

open Classical in
/-- Definition 17.1: a majorized form on `L_ν(U)` with the bound `s`. The form `φ` is integral, `G` is a metric,
`Tr (G⁻¹ φ) ≤ 1` at every place, and `G` is at most `s` at the unit flag vectors. -/
def IsMajorized (U : HermitianLattice E (Fin δ)) {ν : Fin δ → ℕ} (f : WrittenTriple N ν) : Prop :=
  let φ := f.1.map θ.equivFun.symm
  let G := f.2.1.map θ.equivFun.symm
  (∃ L, IsWeylModule ν U L ∧ L.IsIntegralForm (onTableaux φ)) ∧ 0 < f.2.2 ∧ ∀ v : Place E,
    (G.map v).PosDef ∧ ((G.map v)⁻¹ * φ.map v).trace ≤ 1 ∧
      ∀ p, IsUnitFlagVector ν (U.metric.gram v) p → hermitianProduct (G.map v) (fun Q => p Q.1) ≤ f.2.2

/-- Definition 16.3: `𝒫_j`, the partitions `α ≠ ∅` with at most `min {g, δ - g}` rows, `α₁ ≤ 2j` and `|α|` even, by
their rows, as inputs are written (`SquareIndex` gives the partitions of `𝒜_m` by their columns: the
`i`-th column has as many boxes as there are rows of length greater than `i`). -/
abbrev EvenPartition (δ g j : ℕ) : Type :=
  {α : Fin δ → Fin (2 * j + 1) // Antitone α ∧ (∀ a : Fin δ, min g (δ - g) ≤ a → α a = 0) ∧ α ≠ 0 ∧ Even (∑ a, (α a).1)}

namespace EvenPartition

variable {g j : ℕ} (α : EvenPartition δ g j)

/-- The number `|α|` of boxes. -/
def size : ℕ := ∑ a, (α.1 a).1

/-- Definition 16.3: the shape `ν(α) = (2m - α_g, …, 2m - α₁, α₁, …, α_(δ-g))`, for `m = 2j`. -/
def shape (a : Fin δ) : ℕ :=
  if a < g then 4 * j - extendByZero (fun b => (α.1 b).1) (g - 1 - a) else extendByZero (fun b => (α.1 b).1) (a - g)

/-- Definition 21.10: `w_α = ε_α` for `|α| < 4t + 8` and `w_α = (3j)^t ε_α` otherwise, where `t = g (δ - g)` and
`ε_α ≃ 2^t binom(t + e, t)² min {1, (⌊δ/2⌋ e / m)^(e/2)}` for `e = |α|`. -/
def IsWeight (w : ℝ) : Prop :=
  let t := g * (δ - g)
  ∃ ε : ℚ, IsPowerOfTwoNear ε
      (2 ^ t * (t + α.size).choose t ^ 2 * min 1 (((δ / 2 : ℕ) * α.size / (2 * j : ℕ) : ℝ) ^ (α.size / 2 : ℝ))) ∧
    w = if α.size < 4 * t + 8 then ε else (3 * j) ^ t * ε

end EvenPartition

/-- The inequalities (16.5), for `m = 2j`. -/
def HasSmallSums {g j : ℕ} (w : EvenPartition δ g j → ℝ) : Prop :=
  ∀ e : ℕ, 2 ≤ e → (∑ α with α.size = e, w α ≤ (2 * j : ℝ) ^ (2 * δ ^ 2)) ∧
    ((e : ℝ) ≤ (2 * j : ℝ) ^ (1 / 4 : ℝ) → ∑ α with α.size = e, w α ≤ exp (δ ^ 2 * e) * (2 * j : ℝ) ^ (-(e : ℝ) / 8))

end MajorizedForms

end QL.P01

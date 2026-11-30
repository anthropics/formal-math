/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import PaperDefs.P01.Notions
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-! # Paper 1, Part 4 (Sections 26 to 30): list decoding up to absolute distance one; short vectors in ideals

**What the paper proves.** Let `T(m, β) = m^(4 log m + 4 log log 4m) β^C`, which is quasi-polynomial in `m` and
polynomial in the length `β` of the input.
* Theorem 26.1. Given `m` independent dual vectors of norm at most `12 m` of an integral lattice of rank `m`, quantum
  programs list all lattice points within distance one of a target, with probability `1 - ε`, and sample discrete
  Gaussians on the dual lattice within `ε` under (Width for radius `1`), in `T(m, β)` steps.
* Theorem 26.3. For a number field of degree `n` that is Galois over a totally real subfield and has `k` complex
  conjugations, Las Vegas quantum programs compute, in `k^(log n) T(n, β)` steps on average, an integral form on a
  fractional ideal within a factor 3 of a small multiple of the squared canonical norm, and `n` independent elements
  within the factor `C n (k + ln 2n)^(1/2) rd_K` of the first minimum.
* Abstract. This approximates SVP and SIVP on ideals within `n^O(1) rd_K`.
* Propositions 30.5 and 30.6. Short vectors in ideals of subfields, and discrete Gaussian samples on ideals.

**What is assumed.** Nothing. Sets of gates as in Definition A.8 exist (`ElementaryGatesExist`).

**How to read.** The input is given in `κ` machine words, `β = 64 κ`, and the program is told `κ`. Programs use the
steps and the gates of the machine; the circuit in 26.1 (b) is over any set of gates as in Definition A.8. Each
statement has its own exponent of `β`. A bound for the qubits is for the number held at one time and, in
`LasVegasCounted`, for the number of Definition A.8. Dual vectors `y` are written as the integers `b(y, e_i)`, and sets
as lists without repetition.

**Where things are.** The definitions stand below, in `Notions` (with `T`, as `runningTime`) and in `Common`
(Definition A.8 in `Circuits`; the canonical norm, the first minimum and the bases of ideals in `Lattices`). Remark
26.4, the side sentences and the row on ideals of Table 1 in detail (`Abstract_ideals_detailed`) are in
`PaperDetails/P01/PartFour`. Differences from the print: `docs/departures.md`. -/

@[expose] public section

/-! ## What list decoding and Gaussian sampling return (Theorems 26.1 and 38.3) -/

namespace QL.P01

open Crypto Matrix Real

section

variable {m : ℕ} (G : Square m)

/-- The output is a set of lattice points within distance `ϱ` of `t`, and with probability at least `1 - ε` it holds all
of them. -/
def PointsWithin (t : Fin m → ℚ) (ϱ ε : ℚ) : (Set (List (Fin m → ℤ)) → ℝ) → Prop :=
  OneSided (fun l => l.Nodup ∧ ∀ v ∈ l, squaredDistance G t v ≤ ϱ ^ 2)
    (fun l => ∀ v, v ∈ l ↔ squaredDistance G t v ≤ ϱ ^ 2) ε

/-- The condition (Width for radius `ϱ`). -/
def HasWidthForRadius (Sigma : Square m ℚ) (ε : ℚ) (ϱ : ℝ) : Prop :=
  IsWide G Sigma (28 * log (2 / ε)) (ϱ * √(8 * π))

end

/-- Given `x` in `κ` words, the classical program `W` writes within `bound` steps a unitary circuit of at most `bound`
gates on at most `bound` qubits that maps `|0⟩` to within `ε` of `∑ p(y)^(1/2) |y⟩ ⊗ |0⟩`, without a global phase. The
low qubits hold `y`, with `words ≤ β^C` words for each integer, and there are `further` ancillas. `W` writes both
numbers before the gates. -/
def WritesPreparation {α : Type} [Enc α] {m : ℕ} (gates : GateSet) (W : Prog Empty Empty) (C κ : ℕ) (x : α)
    (bound : ℝ) (p : (Fin m → ℤ) → ℝ) (ε : ℝ) : Prop :=
  ∀ input, Gives κ input x →
    ∃ (further words steps : ℕ) (circuit : List (Placed (further + wordBits * words * m) gates.Gate)),
      steps ≤ bound ∧ words ≤ (64 * κ) ^ C ∧ Prints W [κ] input steps (further, words, circuit) ∧
        circuit.length ≤ bound ∧ (further + wordBits * words * m : ℕ) ≤ bound ∧ Prepares circuit p ε

end QL.P01

/-! ## The four problems on ideals (Theorems 26.3 and 38.5, Propositions 30.5 and 30.6)

For a number field: `FractionalIdealOf K` are the fractional ideals, `canonicalNorm` is the norm of the canonical
embedding, `firstMinimum` is `λ₁`, and `element o x` is the element with the coordinates `x` in the basis `o`. -/

/-- Definition 26.2. The complex conjugations: the automorphisms `c` with `σ(c(x)) = conj σ(x)` for all `x`, for some
embedding `σ`. -/
def QL.NumberFields.Conjugation (K : Type) [Field K] [NumberField K] : Type :=
  {c : K ≃ₐ[ℚ] K // ∃ σ : K →+* ℂ, ∀ x, σ (c x) = starRingEnd ℂ (σ x)}

namespace QL.P01

open Crypto Matrix Real NumberField Module NumberFields FractionalIdeal

/-! ### The input and the bounds -/

/-- Definition 26.2: a number field of degree `n` that is Galois over a totally real subfield is given by a basis of its
ring of integers, the multiplication table (`table i` is the matrix of multiplication by `basis i`), and the matrices of
its `k` complex conjugations. -/
structure GivenField (K : Type) [Field K] [NumberField K] (n k : ℕ) : Type where
  galois : ∃ F : IntermediateField ℚ K, IsTotallyReal F ∧ IsGalois F K
  basis : Basis (Fin n) ℤ (𝓞 K)
  conjugation : Fin k ≃ Conjugation K
  table : Fin n → Square n
  matrices : Fin k → Square n
  mul : ∀ i j, basis i * basis j = ∑ l, table i l j • basis l
  conj : ∀ a j, (conjugation a).1 (basis j) = ∑ l, matrices a l j • (basis l : K)

variable {K : Type} [Field K] [NumberField K] {n k : ℕ} (F : GivenField K n k)

/-- The input: the field and the `rest`. -/
def GivenField.input {α : Type} (rest : α) := ((F.table, F.matrices), rest)

/-- The elements of `K` whose coordinates are the rows of `B`. -/
noncomputable def GivenField.rows {r : ℕ} (B : Matrix (Fin r) (Fin n) ℚ) (i : Fin r) : K := element F.basis (B i)

/-- The combination of these elements with the integer coefficients `z`. -/
noncomputable def GivenField.combination {r : ℕ} (B : Matrix (Fin r) (Fin n) ℚ) (z : Fin r → ℤ) : K :=
  ∑ j, z j • F.rows B j

/-- The probability of `S` under the discrete Gaussian `D_(I,s,u)`; elements of `I` are written in the basis `B`. -/
noncomputable def GivenField.gaussian (B : Square n ℚ) (widthSquared : ℚ) (u : K) (S : Set (Fin n → ℤ)) : ℝ :=
  gaussianShare (fun z => canonicalNorm (F.combination B z - u) ^ 2 / widthSquared) S

/-! ### The problems

`C` is the absolute constant in the bounds for the outputs, and `Z = k + ln 2n`. The Las Vegas programs take
`k^(log n) T(n, β)` steps on average and `T(n, β)` qubits. -/

variable (C : ℝ) (T : (n κ : ℕ) → ℝ) (P : Prog Empty Empty)

/-- For an ideal `𝔪`, `P` computes elements `θ_c = c(θ_c)` and a number `a > 0` such that
`b(x, y) = ∑_c Tr(θ_c x c(y))` is symmetric and integral on `𝔪`, `a ‖x‖²/3 ≤ b(x, x) ≤ a ‖x‖²` and
`a ≤ C n Z Nm(𝔪)^(-2/n)`, where `Z = k + ln 2n`. -/
def FindsForms : Prop := ∀ (K : Type) [Field K] [NumberField K] n k (F : GivenField K n k) (B : Square n ℚ)
  (𝔪 : FractionalIdealOf K), IsIdealBasis 𝔪 (F.rows B) → ∀ κ,
    LasVegasCounted P κ (F.input B) (k ^ logb 2 n * T n κ) (T n κ) fun y : (Fin k → Fin n → ℚ) × ℚ =>
      let θ := F.rows y.1
      let b (x x' : K) : ℚ := ∑ c, Algebra.trace ℚ K (θ c * x * (F.conjugation c).1 x')
      let a := y.2
      (∀ c, (F.conjugation c).1 (θ c) = θ c) ∧ 0 < a ∧ (∀ x x', b x x' = b x' x) ∧
        (∀ x ∈ 𝔪, ∀ x' ∈ 𝔪, ∃ z : ℤ, b x x' = z) ∧
        (∀ x, a / 3 * canonicalNorm x ^ 2 ≤ b x x ∧ b x x ≤ a * canonicalNorm x ^ 2) ∧
        a ≤ C * n * (k + log (2 * n)) * (absNorm 𝔪 : ℝ) ^ (-2 / n : ℝ)

/-- For an ideal `I`, `P` computes `n` independent elements, by their coordinates in the given basis of `I`, with
`‖y_i‖ ≤ C n^(3/2) Z^(1/2) rd_K Nm(I)^(1/n) ≤ C n Z^(1/2) rd_K λ₁(I)`; the second inequality speaks of `I` only. -/
def FindsShortVectors : Prop := ∀ (K : Type) [Field K] [NumberField K] n k (F : GivenField K n k) (B : Square n ℚ)
  (I : FractionalIdealOf K), IsIdealBasis I (F.rows B) → ∀ κ,
    LasVegasCounted P κ (F.input B) (k ^ logb 2 n * T n κ) (T n κ) fun Y : Square n =>
      let bound := C * (n : ℝ) ^ (3 / 2 : ℝ) * √(k + log (2 * n)) * rootDiscr K * (absNorm I : ℝ) ^ (1 / n : ℝ)
      (LinearIndependent ℚ fun i => F.combination B (Y i)) ∧ (∀ i, canonicalNorm (F.combination B (Y i)) ≤ bound) ∧
        bound ≤ C * n * √(k + log (2 * n)) * rootDiscr K * firstMinimum I

/-- For an ideal `I` of a subfield `E` (printed: `F`), with the basis `A` over `ℚ`, `P` computes independent elements,
as many as the degree of `E`, with `‖y_i‖ ≤ C n Z^(1/2) rd_E λ₁(I)` in the norm of `E`. -/
def FindsShortVectorsInSubfields : Prop := ∀ (K : Type) [Field K] [NumberField K] n k (F : GivenField K n k)
  (E : IntermediateField ℚ K) (A B : Matrix (Fin (finrank ℚ E)) (Fin n) ℚ) (I : FractionalIdealOf E),
    Submodule.span ℚ (Set.range (F.rows A)) = E.toSubmodule →
    (∃ b : Fin _ → E, IsIdealBasis I b ∧ F.rows B = (↑) ∘ b) → ∀ κ,
      LasVegasCounted P κ (F.input (A, B)) (k ^ logb 2 n * T n κ) (T n κ) fun Y : Square (finrank ℚ E) =>
        ∃ y : Fin (finrank ℚ E) → E, (∀ i, (y i : K) = F.combination B (Y i)) ∧ LinearIndependent ℚ y ∧
          ∀ i, canonicalNorm (y i) ≤ C * n * √(k + log (2 * n)) * rootDiscr E * firstMinimum I

/-- For an ideal `I` and `ε`, the Las Vegas program `I₀` computes an advice string `χ`, whose length is polynomial of
degree `e`. Given an output `χ` of `I₀`, a point `u` and `s² ≥ C n Z (n + ln(1/ε)) rd_K² Nm(I)^(2/n)`, the program `I₁`
returns a sample within `2 ε` of `D_(I,s,u)`; this holds for every such `χ`, so conditionally on `χ` and on all earlier
executions. It takes at most `T(n, β)` steps, where `β` does not count `χ`. -/
def SamplesFromIdeals (I₀ I₁ : Prog Empty Empty) : Prop := ∃ e, ∀ (K : Type) [Field K] [NumberField K] n k
  (F : GivenField K n k) (B : Square n ℚ) (I : FractionalIdealOf K) (ε : ℚ),
  IsIdealBasis I (F.rows B) → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    LasVegasCounted I₀ κ (F.input (B, ε)) (k ^ logb 2 n * T n κ) (T n κ) fun χ : BinaryTree =>
      bitSize χ ≤ (64 * κ) ^ e ∧ ∀ (widthSquared : ℚ) (u : Fin n → ℚ),
        C * n * (k + log (2 * n)) * (n + log (1 / ε)) * rootDiscr K ^ 2 * (absNorm I : ℝ) ^ (2 / n : ℝ) ≤ widthSquared →
          ReturnsWithAdvice I₁ (F.input (B, ε, widthSquared, u)) (F.input (B, ε, widthSquared, u, χ)) (T n) fun _ =>
            Samples (F.gaussian B widthSquared (element F.basis u)) (2 * ε)

end QL.P01

namespace QL.P01

open Crypto Matrix Real NumberField NumberFields

/-! ## Main theorems -/

/-- Theorem 26.1 (a). `G` is the Gram matrix and the rows of `X` are the short dual vectors. The output is always a set
of lattice points within distance one of `t`, and with probability at least `1 - ε` it holds all of them. -/
def Theorem_26_1a : Prop := ∃ (P : Prog Empty Empty) (C : ℕ), ∀ m ≥ 1, ∀ (G X : Square m) (ε : ℚ) (t : Fin m → ℚ),
  IsGramMatrix G → IsShortDualSet G X → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    Returns P κ (G, X, ε, t) (runningTime C m κ) (runningTime C m κ) (PointsWithin G t 1 ε)

/-- The hypotheses of Theorem 26.1 (b), with (Width for radius `1`). -/
def IsRadiusOneInput {m : ℕ} (G X : Square m) (ε : ℚ) (Sigma : Square m ℚ) : Prop :=
  IsGramMatrix G ∧ IsShortDualSet G X ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ HasWidthForRadius G Sigma ε 1

/-- Theorem 26.1 (b): a sample within `ε` of the discrete Gaussian on the dual lattice; and, over every set of gates as
in Definition A.8, a unitary circuit of size `T(m, β)` that prepares the Gaussian state within `ε`. So that the circuit
holds no advice, the classical program `W` writes it from the input in `T(m, β)` steps. An entry of a sample has at most
`β^C'` words (Convention A.9: registers have polynomially many qubits). -/
def Theorem_26_1b : Prop :=
  (∃ P C, ∀ m ≥ 1, ∀ (G X : Square m) ε Sigma (c : Fin m → ℚ), IsRadiusOneInput G X ε Sigma → ∀ κ,
    Returns P κ (G, X, ε, Sigma, c) (runningTime C m κ) (runningTime C m κ) (Samples (gaussian G Sigma c) ε)) ∧
  ∀ gates : GateSet, gates.Elementary → ∃ W C C', ∀ m ≥ 1, ∀ (G X : Square m) ε Sigma (c : Fin m → ℚ),
    IsRadiusOneInput G X ε Sigma → ∀ κ,
      WritesPreparation gates W C' κ (G, X, ε, Sigma, c) (runningTime C m κ) (fun y => gaussian G Sigma c {y}) ε

/-- There is a set of gates as in Definition A.8. -/
def ElementaryGatesExist : Prop := ∃ gates : GateSet, gates.Elementary

/-- Theorem 26.3. With `Z = k + ln 2n`, Las Vegas quantum programs compute (a) an integral form `b` on an ideal `𝔪` and
a number `a ≤ C n Z Nm(𝔪)^(-2/n)` with `a ‖x‖²/3 ≤ b(x, x) ≤ a ‖x‖²`, and (b) `n` independent elements of an ideal `I`
with `‖y_i‖ ≤ C n^(3/2) Z^(1/2) rd_K Nm(I)^(1/n) ≤ C n Z^(1/2) rd_K λ₁(I)`, in `k^(log n) T(n, β)` steps on average and
on `T(n, β)` qubits. As `λ₁ ≤ λ_n`, (b) solves SVP and SIVP with the factor `C n Z^(1/2) rd_K` (Table 1). `C'` is the
exponent of `β` in `T`. -/
def Theorem_26_3 : Prop :=
  ∃ C C', (∃ P, FindsForms C (runningTime C') P) ∧ ∃ P, FindsShortVectors C (runningTime C') P

/-- Abstract: SVP and SIVP on ideals within a factor `n^O(1) rd_K`, here `C n² rd_K`, in quasi-polynomial time, here
`n^(log n) T(n, β)` steps on average, with at most `T(n, β)` qubits held at one time. The `n` elements of `I` are
independent, and their norms are within this factor of `λ₁(I)`; as `λ₁ ≤ λ_n`, this is SVP and SIVP. -/
def Abstract_ideals : Prop := ∃ (P : Prog Empty Empty) (C : ℝ) (C' : ℕ), ∀ (K : Type) [Field K] [NumberField K] n k
  (F : GivenField K n k) (B : Square n ℚ) (I : FractionalIdealOf K), IsIdealBasis I (F.rows B) → ∀ κ,
    LasVegas P κ (F.input B) ((n : ℝ) ^ logb 2 n * runningTime C' n κ) (runningTime C' n κ) fun Y : Square n =>
      (LinearIndependent ℚ fun i => F.combination B (Y i)) ∧ ∀ i,
        canonicalNorm (F.combination B (Y i)) ≤ C * n ^ 2 * rootDiscr K * firstMinimum I

/-! ## Further theorems -/

/-- Proposition 30.5: for an ideal `I` of a subfield `E`, as many independent elements as the degree of `E`, with
`‖y_i‖ ≤ C n Z^(1/2) rd_E λ₁(I)`; steps and qubits as in Theorem 26.3. -/
def Proposition_30_5 : Prop := ∃ C C' P, FindsShortVectorsInSubfields C (runningTime C') P

/-- Proposition 30.6: Gaussian samples from ideals. `I₀` computes an advice string, with steps and qubits as in
Theorem 26.3. Given this and `s² ≥ C n Z (n + ln(1/ε)) rd_K² Nm(I)^(2/n)`, `I₁` returns a sample within `2 ε` of
`D_(I,s,u)`, always in `T(n, β)` steps and on `T(n, β)` qubits, where `β` does not count the advice string. -/
def Proposition_30_6 : Prop := ∃ C C' I₀ I₁, SamplesFromIdeals C (runningTime C') I₀ I₁

end QL.P01

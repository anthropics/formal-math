/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import PaperDefs.P01.Notions
public import PaperDetails.P01.ClassState
public import PaperDetails.P01.Lifting
public import PaperDetails.P01.Preparation
public import PaperDetails.Common.Linear
public import PaperDetails.Common.Tree

/-! # Paper 1, Sections 5 to 7: inputs and outputs of the circuits and programs -/

@[expose] public section

namespace QL.P01

open Crypto Matrix Real

/-! ## Lists of unimodular summands -/

section Summands

variable {r : ℕ} (G : Square r) (words : ℕ)

/-- A matrix as an entry of fixed length: each integer in two's complement with `64 · words` bits, lowest first, and
each bit beside its negation: the codes of the two bits differ in length, and so all entries have strings of the same
length. -/
def entry (T : Square r) : List (Bool × Bool) :=
  (List.ofFn T.row).flatMap fun row => (List.finRange r).flatMap fun j => (List.range (64 * words)).map fun i =>
    let bit := (row j % 2 ^ (64 * words)).toNat.testBit i
    (bit, !bit)

/-- The string for a list of at most `r` matrices (Convention A.9): `r` entries, of which the last are zero matrices.
No member is zero, so the marks of `HoldsList` are not needed. -/
def listString (l : List (Square r)) : List Bool := bitsOf ((List.range r).map fun j => entry words (l.getD j 0))

/-- A sorted list of pairwise orthogonal nonzero unimodular summands, each given by the Hermite normal form of
a basis, followed by zero rows. -/
structure IsSummandList (l : List (Square r)) : Prop where
  length_le : l.length ≤ r
  fits : ∀ T ∈ l, ∀ i j, -2 ^ (64 * words) ≤ 2 * T i j ∧ 2 * T i j < 2 ^ (64 * words)
  hermite : ∀ T ∈ l, ∃ (rank : ℕ) (le : rank ≤ r),
    IsHNF (T.submatrix (Fin.castLE le) id) ∧ ∀ i : Fin r, rank ≤ i → T i = 0
  summand : ∀ T ∈ l, rowSpan T ≠ ⊥ ∧ G.toBilin'.IsSummand (rowSpan T) ⊤ ∧ IsUnimodular G (rowSpan T)
  orthogonal : l.Pairwise fun T T' => ∀ u ∈ rowSpan T, ∀ v ∈ rowSpan T', u ⬝ᵥ G *ᵥ v = 0
  sorted : l.Pairwise fun T T' => bitsOf (entry words T) ≤ bitsOf (entry words T')

end Summands

/-! ## The decoder, Gaussian sampling and short dual vectors -/

section Loop

variable {m : ℕ} (G : Square m)

/-- `z ∈ t + Λ` and `‖z‖ < 1/2`. -/
def IsSmallError (t z : Fin m → ℚ) : Prop := (∃ v : Fin m → ℤ, z = t + fun i => (v i : ℚ)) ∧ form G z z < 1 / 4

/-- The input of Proposition 6.3: a Gram matrix, short dual vectors and a target, in at most `β` bits. -/
def IsTargetInput (X : Square m) (t : Fin m → ℚ) (β : ℕ) : Prop :=
  bitSize (G, X, t) ≤ β ∧ IsGramMatrix G ∧ IsShortDualSet G X

/-- `N(m + 1, 145 m²) β^C` for `β = 64 κ`. -/
noncomputable def decoderTime (C m κ : ℕ) : ℝ := Sieve.parN (m + 1) (145 * m ^ 2) * ((64 * κ : ℕ) : ℝ) ^ C

/-- The hypotheses of Proposition 7.3. `H` is the Gram matrix of a second inner product `⟨·,·⟩`, `A = H⁻¹ G` the
operator with `b(z, z') = ⟨z, A z'⟩`, and the last condition is (7.1); the norm is the largest eigenvalue. -/
def IsSamplingInput (H : Square m ℚ) (X : Square m) (widthSquared ε : ℚ) : Prop :=
  let A : Square m ℝ := (H⁻¹ * G.map (↑) : Square m ℚ).map (↑)
  IsGramMatrix G ∧ IsShortDualSet G X ∧ H.PosDef ∧ 0 < widthSquared ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧
    √A.trace + √(4 * log (8 / ε) * sSup (spectrum ℝ A)) ≤ √(2 * π) * √widthSquared

/-- The probability of `S` under `D_{Λ*,s,c}`, where `Λ*` is the dual of `Λ` for `⟨·,·⟩`. A point `y` is written as the
integers `n_i = ⟨y, e_i⟩`, the center as the numbers `c_i = ⟨c, e_i⟩`; then `⟨y - c, y - c⟩ = (n - c)ᵀ H⁻¹ (n - c)`. -/
noncomputable def widthGaussian (H : Square m ℚ) (c : Fin m → ℚ) (widthSquared : ℚ) (S : Set (Fin m → ℤ)) : ℝ :=
  gaussianShare (fun n => (((fun i => (n i : ℚ)) - c) ⬝ᵥ H⁻¹ *ᵥ ((fun i => (n i : ℚ)) - c) / widthSquared : ℚ)) S

/-- The statement of Proposition 7.3 with the bound `factor m p · poly(β)`, for the Gram matrices that admit the further
parameter `p`. Over every set of gates as in Definition A.8, a unitary circuit of this size maps `|0⟩` to within `ε` of
the superposition of the samples, with `words ≤ poly(β)` words for an integer `⟨y, e_i⟩`, `further` ancillas and no
global phase; a measurement of the first register has a law within `ε` of that of the samples in statistical distance;
the classical program `writer` writes `words`, `further` and the gates in as many steps. And a program returns such a
sample, of at most `2 (b + 2)^C` bits for an input of `b` bits. Neither program is given `p`. -/
def SamplesWithWidth {E : Type} (Admits : ∀ {m}, Square m → E → Prop) (factor : ℕ → E → ℝ) : Prop :=
  (∀ 𝒢 : GateSet, 𝒢.Elementary → ∃ (writer : Prog Empty Empty) (C : ℕ),
    ∀ m ≥ 1, ∀ (G X : Square m) (H : Square m ℚ) (c : Fin m → ℚ) (widthSquared ε : ℚ) (p : E) (β : ℕ),
      let x := (UnaryNumber.mk m, G, H, X, c, widthSquared, ε)
      let T : ℝ := factor m p * (β + 2) ^ C
      IsSamplingInput G H X widthSquared ε → Admits G p → bitSize x ≤ β →
      ∃ (words further : ℕ) (circuit : List (Placed (further + wordBits * words * m) 𝒢.Gate)),
        DeterministicTime writer x T (· = (words, further, circuit)) ∧ words ≤ (β + 2) ^ C ∧
          circuit.length ≤ T ∧ (further + wordBits * words * m : ℕ) ≤ T ∧
          Prepares circuit (fun y => widthGaussian H c widthSquared {y}) ε ∧
          Samples (widthGaussian H c widthSquared) ε (measuredProbability circuit)) ∧
  ∃ P, ∃ C : ℕ, ∀ m ≥ 1, ∀ (G X : Square m) (H : Square m ℚ) (c : Fin m → ℚ) (widthSquared ε : ℚ) (p : E),
    IsSamplingInput G H X widthSquared ε → Admits G p → ∀ κ,
    let x := (UnaryNumber.mk m, G, H, X, c, widthSquared, ε)
    let T : ℝ := factor m p * (64 * κ : ℕ) ^ C
    CircuitQubitsAtMost P κ x T ∧ Returns P κ x T T fun probability =>
      Samples (widthGaussian H c widthSquared) ε probability ∧ probability {y | bitSize y ≤ 2 * (bitSize x + 2) ^ C} = 1

/-- The program `P` meets the statement of Proposition 7.4 with the constant `C`: from `m` independent dual vectors of
norm at most `12 m`, such vectors of norm at most `6 m`, or, with probability at most `ε`, `none` for «failure». -/
def HalvesDualSets (P : Prog Empty Empty) (C : ℕ) : Prop := ∀ m ≥ 1, ∀ (G X : Square m) (ε : ℚ),
  IsGramMatrix G → IsShortDualSet G X → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    CircuitQubitsAtMost P κ (G, X, ε) (decoderTime C m κ) ∧
      Returns P κ (G, X, ε) (decoderTime C m κ) (decoderTime C m κ)
        (OneSided (fun o : Option (Square m) => ∀ Y ∈ o, IsDualSet G Y ((6 * m) ^ 2)) (· ≠ none) ε)

end Loop

end QL.P01

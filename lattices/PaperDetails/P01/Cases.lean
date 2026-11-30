/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Notions
public import PaperDefs.P01.Cases

/-! # Paper 1: vectors of norm one and unimodular summands, from short dual vectors

Two short consequences of Theorem 5.2 (`Theorem_5_2` in `PartOne`), in the form of `PaperDefs.P01.Cases`. -/

@[expose] public section

namespace QL.Minimal.IntegralLattice

open Crypto Matrix

/-! ## The problems -/

/-- A square integer matrix. -/
abbrev IntegerMatrix (rank : ℕ) : Type := Matrix (Fin rank) (Fin rank) ℤ

/-- The same matrix over `ℚ`. -/
abbrev IntegerMatrix.overRationals {rank : ℕ} (M : IntegerMatrix rank) : Matrix (Fin rank) (Fin rank) ℚ := M.map (↑)

/-- An output: `rank²` vectors of `ℤ^rank`. -/
abbrev Rows (rank : ℕ) : Type := Fin (rank * rank) → Fin rank → ℤ

/-- The lattice `ℤ^rank` with Gram matrix `G`, and `rank` independent dual vectors of squared norm at most `bound`; a
row of `X` holds the inner products of one of them with the basis. Every number fits in `entryWords` words. -/
structure Input (rank bound entryWords : ℕ) : Type where
  (G X : IntegerMatrix rank)
  posDef : G.overRationals.PosDef
  independent : X.det ≠ 0
  short : ∀ i, (X.overRationals * G.overRationals⁻¹ * X.overRationalsᵀ) i i ≤ bound
  fits : bound < 2 ^ (wordBits * entryWords - 1) ∧
    ∀ i j, |G i j| < 2 ^ (wordBits * entryWords - 1) ∧ |X i j| < 2 ^ (wordBits * entryWords - 1)

/-- The number of bits of the input, which consists of `2 rank² + 2` numbers. -/
def inputBits (rank entryWords : ℕ) : ℕ := wordBits * entryWords * (2 * rank ^ 2 + 2)

open Classical in
/-- Given `G`, `X` and `bound` (a rational number in the paper, here an integer, written with the denominator `1`),
write rows `Y` with `goal G Y`, `inputBits ^ degree` words an entry. -/
noncomputable def search (rank bound entryWords degree : ℕ) (goal : IntegerMatrix rank → Rows rank → Prop) :
    Problem Empty Empty where
  ar := .empty
  Inst := Input rank bound entryWords
  input x :=
    write entryWords x.G ++ write entryWords x.X ++ write entryWords !![(bound : ℤ)] ++ write entryWords !![1]
  oracle _ := nofun
  outLen := wordBits * inputBits rank entryWords ^ degree * (rank * rank * rank)
  score x _ y := winScore (goal x.G (read _ y))

/-- The problem: every vector of norm one is to be, up to sign, one of the rows. -/
noncomputable def unitVectorsFromDualVectors (rank bound entryWords degree : ℕ) : Problem Empty Empty :=
  search rank bound entryWords degree fun G Y => ∀ v, v ⬝ᵥ G *ᵥ v = 1 → ∃ i, Y i = v ∨ Y i = -v

/-- A sublattice of `ℤ^rank`. -/
abbrev Sublattice (rank : ℕ) : Type := Submodule ℤ (Fin rank → ℤ)

variable {rank : ℕ} (G : IntegerMatrix rank)

/-- `Q` is an orthogonal summand of `L`: `L = Q ⊥ (L ∩ Q^⊥)`. -/
def IsSummand (Q L : Sublattice rank) : Prop := Q ≤ L ∧ ∀ y ∈ L, ∃ u ∈ Q, ∀ v ∈ Q, v ⬝ᵥ G *ᵥ (y - u) = 0

/-- `L ≠ 0`, and its only orthogonal summands are `0` and `L`. -/
def IsIndecomposable (L : Sublattice rank) : Prop := L ≠ ⊥ ∧ ∀ Q, IsSummand G Q L → Q = ⊥ ∨ Q = L

/-- The sublattice that the `j`-th block of `rank` rows generates. -/
def block (Y : Rows rank) (j : Fin rank) : Sublattice rank := .span ℤ (.range fun i => Y (finProdFinEquiv (j, i)))

/-- The problem: the nonzero blocks are to be exactly the indecomposable unimodular summands of the lattice with Gram
matrix `G`. -/
noncomputable def summandsFromDualVectors (rank bound entryWords degree : ℕ) : Problem Empty Empty :=
  search rank bound entryWords degree fun G Y =>
    ∀ L, (L ≠ ⊥ ∧ ∃ j, block Y j = L) ↔ IsSummand G L ⊤ ∧ P01.IsUnimodular G L ∧ IsIndecomposable G L

/-! ## The statements -/

/-- One quantum program writes a list that contains, up to sign, all vectors of norm one of the lattice, given short
dual vectors, in time `2^(O(log² (rank · bound)))` times a polynomial in the length of the input. -/
def UnitVectorsTheorem : Prop :=
  ∃ program : QuantumProgram, ∃ c degree : ℕ, ∀ rank ≥ 1, ∀ bound ≥ 2, ∀ entryWords,
    program.SolvesEveryInstance (unitVectorsFromDualVectors rank bound entryWords degree)
      (told := [rank, entryWords]) (time := 2 ^ (c * (rank * bound).log2 ^ 2) * inputBits rank entryWords ^ c)

/-- One quantum program finds all indecomposable unimodular summands of the lattice, given short dual vectors,
in time `2^(O(log² (rank · bound)))` times a polynomial in the length of the input. -/
def SummandsTheorem : Prop :=
  ∃ program : QuantumProgram, ∃ c degree : ℕ, ∀ rank ≥ 1, ∀ bound ≥ 2, ∀ entryWords,
    program.SolvesEveryInstance (summandsFromDualVectors rank bound entryWords degree)
      (told := [rank, entryWords]) (time := 2 ^ (c * (rank * bound).log2 ^ 2) * inputBits rank entryWords ^ c)

end QL.Minimal.IntegralLattice

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.PartOne

/-! TRUSTED. Paper 1: the algorithms of Theorems 1.1 and 5.2 in the format of `PaperDefs/P01/Cases`. Matrices are
tables of machine words: the program is told the rank and the number `κ` of words of an entry of the input, and an entry
of the output has `β^e` words. Nothing is assumed. -/

public section

namespace QL.IntLat

open Crypto Matrix
open Sieve (parN unitsSig frame unitsTrial)

/-! ## Lists of sublattices

`m` blocks of `m` rows; the rows of a block generate a member, a zero block is no member. -/

section

variable {m κ : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (y : MatrixInMemory κ (m * m) m)

/-- The block `j`. -/
@[expose] def block (j : Fin m) : Matrix (Fin m) (Fin m) ℤ := fun i => y.mat (finProdFinEquiv (j, i))

/-- The sublattice that it generates. -/
@[expose] def member (j : Fin m) : Submodule ℤ (Fin m → ℤ) := Submodule.span ℤ (Set.range (block y j))

/-- The members are pairwise orthogonal unimodular summands of `Λ`. -/
@[expose] def IsSummandTable : Prop :=
  (∀ j, IsUnimodularSummand G (member y j)) ∧
    ∀ j k, j ≠ k → ∀ u ∈ member y j, ∀ v ∈ member y k, (ratM G).bilin (ratV u) (ratV v) = 0

/-- The members are all indecomposable unimodular summands of `Λ`. -/
@[expose] def IsComplete : Prop :=
  ∀ P, (P ≠ ⊥ ∧ ∃ j, member y j = P) ↔ IsUnimodularSummand G P ∧ G.bilin.IsIndecomposable P

/-- A matrix in Hermite normal form (Definition 3.2) with `k` rows, followed by zero rows. -/
@[expose] def IsPaddedHNF (T : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∃ (k : ℕ) (p : Fin m → Fin m), (∀ i : Fin m, k ≤ i → T i = 0) ∧ ∀ i : Fin m, i < k →
    (∀ j < p i, T i j = 0) ∧ 0 < T i (p i) ∧ ∀ l < i, p l < p i ∧ 0 ≤ T l (p i) ∧ T l (p i) < T i (p i)

/-- The bit string that represents the block `j`, as it stands in the memory. -/
@[expose] def blockBits (j : Fin m) : List Bool :=
  List.ofFn fun i : Fin (matrixBits κ m m) => y.getLsbD (matrixBits κ m m * j + i)

/-- The members are pairwise orthogonal unimodular summands, each given by the Hermite normal form of a basis, and the
list is sorted: the members come first, in the lexicographic order of the bit strings that represent them. -/
@[expose] def IsHermiteList : Prop :=
  IsSummandTable G y ∧ (∀ j, IsPaddedHNF (block y j)) ∧
    ∀ j k, j < k → block y k ≠ 0 → block y j ≠ 0 ∧ blockBits y j ≤ blockBits y k

/-- The list as the program writes it: one block for each member, and zero blocks. -/
@[expose] noncomputable def blocks (l : List (Submodule ℤ (Fin m → ℤ))) : Matrix (Fin (m * m)) (Fin m) ℤ :=
  .of fun p => padded (l.getD p.divNat ⊥) p.modNat

end

/-! ## The two algorithms -/

variable [Means] [Elimination] (P : Prog Empty Empty) (N : ℕ → ℕ → ℝ) (C e : ℕ)

/-- Beside `RotationTheorem`: the algorithm of Theorem 1.1, with the clauses of `ThmRotations`. -/
@[expose] def RotationsOnTables : Prop := ∃ books : Books,
  ∀ m κ, 1 ≤ m → 1 ≤ κ → ∀ G : MatrixInMemory κ m m, (∃ B : Matrix (Fin m) (Fin m) ℤ, IsUnit B ∧ G.mat = Bᵀ * B) →
    let β := bits (toWords G)
    RunsOnInputs P [m, κ] (toWords G) (S := Sampler.drawSig ⊞ unitsSig)
      (Sum.rec Sampler.Draw.runs amplifying) (frame G.mat) (writtenAs (β ^ e) id) (books [m, κ] .nil).1
      (Sum.elim 0 1) ∧
    (LasVegasOn P [m, κ] (toWords G) (N m β) (N m β) fun U : MatrixInMemory (β ^ e) m m =>
      IsUnit U.mat ∧ U.matᵀ * G.mat * U.mat = 1) ∧
    CircuitQubits P [m, κ] (toWords G) (N m β)

/-- Beside `SummandsTheorem` and `UnitVectorsTheorem`: the program reads `R` from its input and runs the circuit of
Theorem 5.2 (`UnitsCircuit`) for the parameters `r`, `β'`, `R` on the input `G`, `(χ_i)`. -/
@[expose] def UnitsOnTables : Prop := ∃ plans,
  ∀ r κ, 1 ≤ r → 1 ≤ κ → ∀ (G X : MatrixInMemory κ r r) (R : RatWord κ 1 1), Matrix.PosDef G.mat → 2 ≤ R.mat 0 0 →
    IsShortDual G.mat X.mat (R.mat 0 0) →
    let input := toWords G ++ toWords X ++ R.words
    let β := bits input
    let β' := leafCount (G.mat, X.mat, R.mat 0 0) + r
    (∃ F ∈ onInput r β' (R.mat 0 0) (fun x : UnitsData r β' (R.mat 0 0) => unitsTrial β' (R.mat 0 0) x.G x.W)
      (G.mat, X.mat), WritesOnInput P [r, κ] input (β ^ e) plans (F.map blocks)) ∧
    MonteCarlo P [r, κ] input (parN r (R.mat 0 0) * β ^ C) (parN r (R.mat 0 0) * β ^ C) (1 / 4)
      (IsHermiteList (κ := β ^ e) G.mat) (IsComplete (κ := β ^ e) G.mat)

end QL.IntLat

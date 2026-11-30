/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Notions
public import PaperDetails.Common.Sublattices
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Distributions.Uniform
public import PaperDetails.Common.Gram
public import PaperDetails.Common.Linear
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperDetails.Common.Interface

/-! Paper 1: module lattices in coordinates, as the texts of the algorithms of Part 2 read them (the text after
Definition 9.3 and «Representation» in Section 11.1), and the filtration oracle for these texts (Definition 9.10). A
module lattice is given by the Gram matrix of a `ℤ`-basis and the matrix of `ζ`; points are given by their coordinates,
sublattices are subgroups of `ℤ^r`. These are the bare data that a text computes; `ModuleLattice` is the same notion
with the basis vectors, in which the results are stated, and `ModuleLattice.query` passes from it to the data. -/

@[expose] public section

namespace QL

open Matrix Module Submodule

variable {r : ℕ}

/-- The data that give a module lattice of rank `r` over `ℤ`. -/
structure Given (r : ℕ) where
  /-- the Gram matrix of the basis -/
  G : Matrix (Fin r) (Fin r) ℚ
  /-- the matrix of `ζ`, acting on columns of coordinates -/
  Z : Matrix (Fin r) (Fin r) ℚ

/-- The HNF basis of a sublattice, as the rows of a matrix. -/
noncomputable def hnfOf (W : Submodule ℤ (Fin r → ℤ)) : Matrix (Fin (finrank ℤ W)) (Fin r) ℤ := hnfBasis _ W

/-- The Gram matrix of the HNF basis of `W`. -/
noncomputable def gramOf (G : Matrix (Fin r) (Fin r) ℚ) (W : Submodule ℤ (Fin r → ℤ)) :
    Matrix (Fin (finrank ℤ W)) (Fin (finrank ℤ W)) ℚ := rowsGram G (hnfOf W)

/-- The HNF basis of a sublattice, as a list of rows. -/
noncomputable def ModuleLattices.basisRows (W : Submodule ℤ (Fin r → ℤ)) : List (Fin r → ℤ) := List.ofFn (hnfOf W)

namespace Given

/-- `q` gives a module lattice of ring degree `n` and rank `k` (Definition 9.3). -/
structure Valid (n k : ℕ) (q : Given r) : Prop where
  pow_two : ∃ a, n = 2 ^ a
  rank_eq : r = k * n
  posDef : q.G.PosDef
  int : ∀ i j, ∃ z : ℤ, q.Z i j = z
  iso : q.Zᵀ * q.G * q.Z = q.G
  pow : q.Z ^ n = -1

/-- The data of a submodule `W` in its HNF basis (Lemma C.1 (c)). -/
noncomputable def sub (q : Given r) (W : Submodule ℤ (Fin r → ℤ)) : Given (finrank ℤ W) where
  G := gramOf q.G W
  Z := (gramOf 1 W)⁻¹ * (hnfOf W).map (Int.cast : ℤ → ℚ) * q.Z * ((hnfOf W).map (Int.cast : ℤ → ℚ))ᵀ

/-- The data of `(Λ, ζ^m)`. -/
def pow (q : Given r) (m : ℕ) : Given r := ⟨q.G, q.Z ^ m⟩

end Given

instance instEncGiven : Enc (Given r) := ⟨fun q => enc (q.G, q.Z)⟩

/-! ## The filtration oracle -/

/-- A query to the filtration oracle: a module lattice of ring degree `n` and rank `r` over `ℤ`. -/
structure FiltQuery where
  /-- the ring degree -/
  n : ℕ
  /-- the rank over `ℤ` -/
  r : ℕ
  /-- the Gram matrix and the matrix of `ζ` -/
  q : Given r

/-- The rank of a query over its ring. -/
def FiltQuery.k (x : FiltQuery) : ℕ := x.r / x.n

/-- The query is a module lattice. -/
def FiltQuery.Valid (x : FiltQuery) : Prop := x.q.Valid x.n x.k

/-- The filtration oracle (Definition 9.10): the answer is a chain of sublattices. -/
@[reducible] def filtSig : Interface := ⟨FiltQuery, fun x => List (Submodule ℤ (Fin x.r → ℤ))⟩

/-- The ring degree that the matrix of `ζ` shows: the least `n` with `ζⁿ = -1`. -/
def Given.ringDegree (q : Given r) : ℕ := ((List.range (r + 1)).find? fun n => q.Z ^ n = -1).getD 0

/-- A module lattice is written as its two matrices. Only another number `n` than the ring degree is written too. -/
instance instEncFiltQuery : Enc FiltQuery :=
  ⟨fun x => if x.n = x.q.ringDegree then enc x.q else .cons .nil (enc (x.n, x.q))⟩

namespace ModuleLattices

/-- The module lattice as a query; it is written as `Λ.data`. -/
@[reducible] def ModuleLattice.query (Λ : ModuleLattice) : FiltQuery := ⟨Λ.n, Λ.r, ⟨Λ.G, Λ.Z⟩⟩

/-- The filtration oracle answers a nonzero module lattice by its canonical filtration, in coordinates. -/
def filtrationProblem : Common.Search FiltQuery filtSig.Answer where
  IsInstance x := x.Valid ∧ 1 ≤ x.k
  IsSolution x Y := ∀ b : Fin x.r → EuclideanSpace ℝ (Fin x.r), Matrix.gram ℝ b = x.q.G.map (↑) →
    IsCanonicalList (spannedLattice b) (Y.map (latOf b))

end ModuleLattices

/-! ## Lemma 11.6: the sublattice `X^(≤ λ)`, from the canonical filtration -/

/-- Two successive terms `M_(i-1)`, `M_i`. -/
abbrev TermPair (r : ℕ) : Type := Submodule ℤ (Fin r → ℤ) × Submodule ℤ (Fin r → ℤ)

/-- The pairs of successive terms. -/
def termPairs (Y : List (Submodule ℤ (Fin r → ℤ))) : List (TermPair r) := Y.zip Y.tail

/-- The rank `g` of `M_i / M_(i-1)`. -/
noncomputable def TermPair.rank (p : TermPair r) : ℕ := finrank ℤ p.2 - finrank ℤ p.1

/-- `α_i^(2g)`, for `α_i = nd (M_i / M_(i-1))` -/
noncomputable def TermPair.det (G : Matrix (Fin r) (Fin r) ℚ) (p : TermPair r) : ℚ :=
  (gramOf G p.2).det / (gramOf G p.1).det

/-- Lemma 11.6 (a): the numbers `α_i^(2ga)` and `λ^(2ga)` that the tests `α_i ≤ λ` compare, for the quotients of the
chain `Y` and `L = λ^(2a)`. -/
noncomputable def compared (G : Matrix (Fin r) (Fin r) ℚ) (a : ℕ) (L : ℚ) (Y : List (Submodule ℤ (Fin r → ℤ))) :
    List (ℚ × ℚ) := (termPairs Y).map fun p => (p.det G ^ a, L ^ p.rank)

/-- Lemma 11.6 (b): the last `X_i` with `nd (X_i / X_{i-1}) ≤ λ`, or `0`, from these numbers. -/
def belowOf (Y : List (Submodule ℤ (Fin r → ℤ))) (c : List (ℚ × ℚ)) : Submodule ℤ (Fin r → ℤ) :=
  ((((Y.tail.zip c).filter fun x => x.2.1 ≤ x.2.2).map Prod.fst).getLast?).getD ⊥

end QL

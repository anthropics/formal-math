/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P02
public import PaperDetails.P02.Greedy
public import QLStatement.Base.Lattice.Basic
public import QLStatement.Base.Lattice.Columns

/-! TRUSTED; no machine here. Paper 2: the two filtrations, mixtures of discrete Gaussians; matrices as points, and
their expectations. The term `X_(s)` of P02 Definition 3.4 and P03 Definition 4.10 is `smoothTerm`. -/

public section

namespace QL.P02

open Euclid

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ}

/-- P02 Definition 3.6: the smoothing minimum `𝔰_i(X)`. -/
@[expose] noncomputable def smMin (ε : ℝ) (X : Submodule ℤ F) (i : ℕ) : ℝ :=
  sInf {s | 0 < s ∧ i ≤ latticeRank (smoothTerm ε X s)}

/-- P02 Definition 1.2; P03 Definition 1.4: a term of the filtration by minima. -/
@[expose] def minimaTerm (L : Submodule ℤ F) (r : ℝ) : Submodule ℤ F :=
  L ⊓ (Submodule.span ℝ {x | x ∈ L ∧ ‖x‖ ≤ r}).restrictScalars ℤ

/-- P02 Definition 1.2; P03 Definition 1.4: approximation of the filtration within `γ`. -/
structure ApproxMinima (L : Submodule ℤ F) (γ : ℝ) (v : Fin k → F) : Prop extends IsFull L v where
  span_le : ∀ x ∈ L, x ∈ spanOfShort v (γ * ‖x‖)

/-- P02 Definition 3.8; P03 Definition 4.11: approximation within `γ`. -/
structure ApproxSmooth (ε : ℝ) (L : Submodule ℤ F) (γ : ℝ) (v : Fin k → F) : Prop extends IsFull L v where
  span_le : ∀ s > 0, ∀ x ∈ smoothTerm ε L s, x ∈ spanOfShort v (γ * s)

end

section
open MeasureTheory

variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V]

/-- P02 Definition 5.1: `ν` has density `ρ` with respect to a measure that is invariant under the translations by
`N`. -/
@[expose] def CondGauss (N : Submodule ℤ V) (ν : Measure V) : Prop :=
  ∃ m : Measure V, (∀ y ∈ N, m.map (· + y) = m) ∧ ν = m.withDensity fun x => ENNReal.ofReal (gaussianWeight 1 x)

/-- P02 Definition 5.1: `g` is conditionally Gaussian along `N` on `A`. -/
abbrev CondGaussOn {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → V) (A : Set Ω) (N : Submodule ℤ V) : Prop :=
  CondGauss N ((P.restrict A).map g)

end

/-- A matrix as a point of the Euclidean space of matrices. -/
@[expose] def ofMat {k ι : Type} (A : Matrix k ι ℝ) : Tens (EuclideanSpace ℝ k) ι :=
  WithLp.toLp 2 fun j => WithLp.toLp 2 fun i => A i j

/-- The expectation of a random matrix. -/
@[expose] noncomputable def meanMat {Ω m ι : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (R : Ω → Matrix m ι ℝ) : Matrix m ι ℝ :=
  .of fun i j => ∫ ω, R ω i j ∂μ

end QL.P02

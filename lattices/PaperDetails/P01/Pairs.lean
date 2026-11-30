/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.PartFive
public import Mathlib.Algebra.Module.Lattice

/-! # Paper 1, Part 5, details: pairs of nested lattices -/

@[expose] public section

namespace QL.P01

open Matrix

variable {r : ℕ}

/-- Definition 31.3: a pair of nested lattices `N ⊆ L` of rank `r ≥ 1` for the form `G`. -/
def IsPair (G : Square r ℚ) (N L : Sublattice r) : Prop := G.PosDef ∧ N.IsLattice ℚ ∧ L.IsLattice ℚ ∧ N ≤ L ∧ 1 ≤ r

/-- Definition 31.3: `g Ω_i g⁻¹ = Ω'_i` for all `i`, written as `g Ω_i = Ω'_i g`. -/
def Respects (g : Square r ℚ) (Ω Ω' : EndomorphismStructure r) : Prop :=
  List.Forall₂ (fun (A : Finset _) (A' : Finset _) => (g * ·) '' (A : Set _) = (· * g) '' (A' : Set _)) Ω Ω'

/-- Definition 33.1: `𝔅(L, N)`, the orthogonal projections `p` with `p L ⊆ N`. -/
def projectionsInto (G : Square r ℚ) (L N : Sublattice r) : Set (Square r ℚ) :=
  {p | p * p = p ∧ pᵀ * G = G * p ∧ p ∈ homs L N}

/-- `X = ℤ^n` with the Gram matrix `G` is integral, and the rows of `B` generate a lattice `L` with `X♯ ⊆ L`. -/
def ContainsDual {n : ℕ} (G : Square n) (B : Square n ℚ) : Prop :=
  IsGramMatrix G ∧ (rational G).toBilin'.dualSubmodule ℤ^n ≤ .span ℤ (.range B)

end QL.P01

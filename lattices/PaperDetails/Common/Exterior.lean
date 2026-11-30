/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Exterior and tensor powers in coordinates (paper 1) -/

@[expose] public section

namespace QL

open Matrix

/-- The span of the values of `μ` at the tuples with entries in the sets `s j`. -/
def multiSpan (S : Type*) {ι N : Type*} {M : ι → Type*} [Semiring S] [AddCommMonoid N] [Module S N]
    (μ : (∀ j, M j) → N) (s : ∀ j, Set (M j)) : Submodule S N := .span S {z | ∃ x, (∀ j, x j ∈ s j) ∧ z = μ x}

section

open Set.powersetCard

variable {R : Type*} [CommRing R] {m n δ c : ℕ}

/-- The sets of `c` indices below `δ`, which index the basis `e_S` of `∧^c`. -/
abbrev IndexSubset (δ c : ℕ) : Type := Set.powersetCard (Fin δ) c

/-- The increasing enumeration of a set of indices. -/
abbrev IndexSubset.increasingList (S : IndexSubset δ c) : Fin c ↪o Fin δ := ofFinEmbEquiv.symm S

/-- The matrix of `∧^c g`, whose entries are the minors of `g` of size `c`. -/
def compound (c : ℕ) (g : Matrix (Fin m) (Fin n) R) : Matrix (IndexSubset m c) (IndexSubset n c) R :=
  of fun S T => (g.submatrix S.increasingList T.increasingList).det

/-- The set has `c` members. -/
theorem IndexSubset.card (S : IndexSubset δ c) : S.1.card = c := S.2

/-- There are at most `δ` indices. -/
theorem IndexSubset.le (S : IndexSubset δ c) : c ≤ δ := by
  simpa [S.card] using S.1.card_le_univ

/-- The exterior product `x_1 ∧ … ∧ x_c` in the basis `e_S`: its coordinate at `S` is the determinant of the entries
of the `x_r` in the places of `S`. -/
def wedge : (Fin δ → R) [⋀^Fin c]→ₗ[R] (IndexSubset δ c → R) :=
  .pi fun S => detRowAlternating.compLinearMap (.funLeft R R S.increasingList)

variable (c) in
/-- `∧^c W`, the span of the `x_1 ∧ … ∧ x_c` with `x_r ∈ W`. -/
abbrev wedgeSpan {S : Type*} [CommRing S] [Module S R] (W : Submodule S (Fin δ → R)) :
    Submodule S (IndexSubset δ c → R) := multiSpan S wedge fun _ => W

end

variable {R : Type*} [CommRing R] {J : Type*} [Fintype J] {σ τ : J → Type*}

/-- The tensor `⨂_j x_j`: its coordinate at `a` is the product of the `x_j (a_j)`. -/
def tensorOfFamily : MultilinearMap R (fun j => σ j → R) ((∀ j, σ j) → R) :=
  .pi fun a => (MultilinearMap.mkPiAlgebra R J R).compLinearMap fun j => .proj (a j)

/-- The module `⨂_j X_j`, spanned by the pure tensors. -/
abbrev tensorSpanOfFamily {S : Type*} [CommRing S] [Algebra S R] (X : ∀ j, Submodule S (σ j → R)) :
    Submodule S ((∀ j, σ j) → R) := multiSpan S tensorOfFamily fun j => X j

/-- The matrix of `⨂_j A_j`. -/
def tensorMatrixOfFamily (A : ∀ j, Matrix (τ j) (σ j) R) : Matrix (∀ j, τ j) (∀ j, σ j) R :=
  of fun a b => ∏ j, A j (a j) (b j)

end QL

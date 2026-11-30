/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.PartFive
public import PaperDetails.P01.Residue
public import PaperDetails.Common.Exterior
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.RingTheory.DedekindDomain.Different

/-! # Paper 1, Sections 31.4, 41, 42: programs as in 31.1, scales, Pauli matrices, the lattice `𝖬` -/

@[expose] public section

namespace QL.P01

open Crypto Matrix Real

/-- What Theorem 31.1 says of the program `P` and the constant `C`. -/
def Decomposes (P : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ m ≥ 1, ∀ (G : Square m ℚ) (ε : ℚ), G.PosDef → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    Returns P κ (G, ε) (sharperTime C m m κ) (sharperTime C 1 m κ) (BlocksOf G ε)

variable {r : ℕ}

/-- `s` is the least of the numbers `s(P)` for the indecomposable summands `P`, where `s(P)` is the positive generator
of the group that the inner products of vectors of `P` generate. -/
def IsLeastScale (G : Square r ℚ) (s : ℚ) : Prop :=
  IsLeast {t | ∃ P, G.toBilin'.IsSummand P ℤ^r ∧ G.toBilin'.IsIndecomposable P ∧ 0 < t ∧
    Submodule.span ℤ {a | ∃ x ∈ P, ∃ y ∈ P, a = x ⬝ᵥ G *ᵥ y} = .span ℤ {t}} s

/-- Definition 41.4: the extraspecial group `E` that the matrices `1 ⊗ ⋯ ⊗ σ ⊗ ⋯ ⊗ 1` for `σ = σ_x, σ_z` generate. -/
def pauliGroup (l : ℕ) : Subgroup (GL (Fin l → Fin 2) ℚ) := .closure
  {g | ∃ i, ∃ σ ∈ ({!![0, 1; 1, 0], !![1, 0; 0, -1]} : Set _), g.1 = tensorMatrixOfFamily (Function.update 1 i σ)}

/-- The hypotheses of Proposition 42.1 in rank `m ≥ 1`; `R ≡ U` modulo `c`, and `0 < ε ≤ 1/2`. -/
def IsResidueOf (q : Pair.ResidueQuery) (U : Square q.m) : Prop :=
  1 ≤ q.m ∧ IsGramMatrix q.G₁ ∧ IsGramMatrix q.G₂ ∧ IsUnit U.det ∧ q.G₁ = Uᵀ * q.G₂ * U ∧ 3 ≤ q.c ∧
    (∀ i j, U i j ≡ q.R i j [ZMOD q.c]) ∧ 0 < q.ε ∧ q.ε ≤ 1 / 2

/-- Remark 42.2, the lattice. The columns of `q.basis`, which is made from `c` and `R`, are a basis of `𝖬`; in the
coordinates of this basis `𝖬` is `ℤ^(2m)` with the Gram matrix `q.gram`. Each indecomposable summand lies in one of
the two summands in Proposition 42.1, and the first, the graph of `U`, is the sum of those on which
`b((u, w), (u', w')) = uᵀ G₁ u'`. -/
def SplitsAlongGraph (q : Pair.ResidueQuery) (U : Square q.m) : Prop :=
  let point (u w : Fin q.m → ℤ) : Fin q.m ⊕ Fin q.m → ℚ := Sum.elim (u ·) (w ·)
  let first (y : Fin (q.m + q.m) → ℚ) := (q.basis *ᵥ y) ∘ .inl
  let summands := {Q | q.gram.toBilin'.IsSummand Q (integerVectors _) ∧ q.gram.toBilin'.IsIndecomposable Q}
  (∀ z, (∃ y ∈ integerVectors _, q.basis *ᵥ y = z) ↔ ∃ u w, z = point u w ∧ ∀ i, w i ≡ (U *ᵥ u) i [ZMOD q.c]) ∧
  (∀ Q ∈ summands, (∀ y ∈ Q, ∃ x, q.basis *ᵥ y = point x (U *ᵥ x)) ∨
    ∀ y ∈ Q, ∃ z, q.basis *ᵥ y = point (-(q.c - 1) • z) (U *ᵥ z)) ∧
  ∀ y, y ∈ sSup {Q ∈ summands | ∀ y ∈ Q, ∀ y' ∈ Q, y ⬝ᵥ q.gram *ᵥ y' = form q.G₁ (first y) (first y')} ↔
    ∃ x, q.basis *ᵥ y = point x (U *ᵥ x)

end QL.P01

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Data.Pairs
public import PaperDetails.P01.Residue
public import PaperDetails.Common.Interface

/-! TRUSTED; no machine here. Paper 1, Part 5: dual families, reduced representatives, the condition (31.2), the numbers
of Table 36.1, and the inputs and outputs of the algorithms and circuits.

The quadratic space is `ι → ℚ` with the Gram matrix `S`, so `b = S.bilin`; lattices are subgroups of it, and linear maps
are matrices that act by `*ᵥ`. A lattice that is given by the Gram matrix of a basis is `integerVectors ι`. -/

public section

namespace QL.Pair

open Matrix
open scoped Pointwise

/-! ## Lattices -/

section
variable {ι : Type} {r : ℕ}

/-- The number `k = max(1, dim (N + 2L)/2L)` of Theorem 31.2. -/
@[expose] noncomputable def kOf (L N : Submodule ℤ (ι → ℚ)) : ℕ := max 1 (dimTwo (N ⊔ (2 : ℤ) • L) ((2 : ℤ) • L))

variable [Fintype ι]

/-- The square of the Gram-Schmidt norm of a family. -/
@[expose] def gsNormSq (S : Matrix ι ι ℚ) (v : Fin r → ι → ℚ) : ℚ :=
  (Finset.univ.image fun i => quad S (S.bilin.gramSchmidt v i)).fold max 0 id

/-- Two families of vectors, in the places of `(ẽ'_i)` and `(n_l)`. -/
abbrev Planes (ι : Type) (r : ℕ) : Type := (Fin r → ι → ℚ) × (Fin r → ι → ℚ)

/-- The Gram-Schmidt vectors `ẽ'_i` of the basis `(e'_i)` of `M^♯`, and the basis `(n_l)` of `M` that is dual to it. -/
@[expose] noncomputable def planes (S : Matrix ι ι ℚ) (e' : Fin r → ι → ℚ) : Planes ι r :=
  (S.bilin.gramSchmidt e', S.bilin.dualFamily e')

/-- The nearest plane algorithm for `y + M` and the center `c` (after Definition 34.1): `y`, and the vector after each
round; the round `i` determines `z_i`. -/
@[expose] def planeRounds (S : Matrix ι ι ℚ) (p : Planes ι r) (c y : ι → ℚ) : List (ι → ℚ) :=
  (List.finRange r).scanl (fun y i => y - ⌈S.bilin (y - c) (p.1 i) - 1 / 2⌉ • p.2 i) y

/-- Definition 34.1. The representative of `y + M` that is reduced at `c`: the last of these vectors
(`existsUnique_reduced`). -/
@[expose] def reducedBy (S : Matrix ι ι ℚ) (p : Planes ι r) (c y : ι → ℚ) : ι → ℚ := (planeRounds S p c y).getLastD 0

variable [DecidableEq ι]

/-- `X^†`, the adjoint for `b`. -/
@[expose] noncomputable def adj (S X : Matrix ι ι ℚ) : Matrix ι ι ℚ := S⁻¹ * Xᵀ * S

end

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- (31.2), for a subgroup `𝔮` of `𝔯`. -/
structure IsNil (r q : Submodule ℤ (Matrix ι ι ℚ)) (f : ℕ) : Prop where
  le : q ≤ r
  two_le : (2 : ℤ) • r ≤ q
  mul_le : q * q ≤ q
  one_le : 1 ≤ f
  pow_le : q ^ f ≤ (2 : ℤ) • r

/-- The least positive integer `f` with `𝔮^f ⊆ 2𝔯` (Definition 35.2). -/
@[expose] noncomputable def nilIndex (r q : Submodule ℤ (Matrix ι ι ℚ)) : ℕ := sInf {f | 1 ≤ f ∧ q ^ f ≤ (2 : ℤ) • r}

end QL.Pair

/-! ## The numbers of Table 36.1

The real numbers `R₁` and `R` are given by their squares `R₁²`, `R²`, which are rational. The numbers `μ₀, …, μ_(j₀-1)`
are the list `μ`, and `j₀` is its length. -/

namespace QL.Adjoint

variable (r D : ℕ) (μ : List ℕ) (R₁sq Rsq : ℚ)

/-- Table 36.1, first row; the other rows are the definitions that follow, in the order of the table.
`λ = ⌈lg (4 r R)⌉`, the least integer with `4^λ ≥ 16 r² R²`. -/
@[expose] def lam : ℕ := Nat.clog 4 ⌈16 * r ^ 2 * Rsq⌉₊

/-- `κ`, the least integer with `κ ≥ 7` and `2^κ ≥ 8 R`. -/
@[expose] def kap : ℕ := max 7 (Nat.clog 4 ⌈64 * Rsq⌉₊)

/-- `ℓ = j₀ + κ - 1` -/
@[expose] def len : ℕ := μ.length + kap Rsq - 1

/-- `d = 2^9 λ²` -/
@[expose] def dd : ℕ := 2 ^ 9 * lam r Rsq ^ 2

/-- `a²`, the least integer with `4^(a²) ≥ 169 r² (r + 2d)`. -/
@[expose] def aSq : ℕ := Nat.clog 4 (169 * r ^ 2 * (r + 2 * dd r Rsq))

/-- `s² = a² R₁²` -/
@[expose] def sSq : ℚ := aSq r Rsq * R₁sq

/-- `ν = 8 d (r + 2d) 2^⌈a²/7⌉` -/
@[expose] def nu : ℕ := 8 * dd r Rsq * (r + 2 * dd r Rsq) * 2 ^ ((aSq r Rsq + 6) / 7)

/-- `s_*² = s² (r + 2d) / 3` -/
@[expose] def sStarSq : ℚ := 1 / 3 * sSq r R₁sq Rsq * (r + 2 * dd r Rsq)

/-- `w` -/
@[expose] def ww : ℕ := if μ.length = 0 then D + 1 else D + dd r Rsq

/-- `w'` -/
@[expose] def ww' : ℕ := if μ.length = 0 then 1 else ww r D μ Rsq * (μ.tail.map (· + dd r Rsq)).prod

/-- The numbers of generators `μ₀, …, μ_(j₀-1), D, …, D`; `gens D μ j` is the number for `φ_(j+1)`. -/
@[expose] def gens (j : ℕ) : ℕ := μ.getD j D

/-- `μ_Σ` -/
@[expose] def muSum : ℕ := ∑ j ∈ Finset.range (len μ Rsq), gens D μ j

/-- `μ̄` -/
@[expose] def muBar : ℕ :=
  (Finset.range (len μ Rsq)).sup (gens D μ) + Nat.clog 2 (16 * len μ Rsq * (1 + muSum D μ Rsq))

/-- `𝖲 = μ̄ ℓ (1 + μ_Σ) w^(κ-2) w'` -/
@[expose] def sz : ℕ := muBar D μ Rsq * len μ Rsq * (1 + muSum D μ Rsq) * ww r D μ Rsq ^ (kap Rsq - 2) * ww' r D μ Rsq

/-- `𝖲_max = (24 d r⁴)^(κ + 2λ + 20)` -/
@[expose] def szMax : ℕ := (24 * dd r Rsq * r ^ 4) ^ (kap Rsq + 2 * lam r Rsq + 20)

/-- `ε₁ = 1 / (16 𝖲_max)` -/
@[expose] def eps₁ : ℚ := 1 / (16 * szMax r Rsq)

end QL.Adjoint

namespace QL.Pair

open Matrix

/-! ## Inputs and outputs of the algorithms -/

/-- `⌈½ lg (1/ε)⌉`, the least integer `n` with `4^n ≥ 1/ε`. -/
@[expose] def repeats (ε : ℚ) : ℕ := Nat.clog 4 ⌈1 / ε⌉₊

/-- The longer of two lists. -/
@[expose] def longer {α : Type} (l a : List α) : List α := if l.length < a.length then a else l

/-- The `q_a = (1 - h_a)/2`. -/
@[expose] def halves {ι : Type} [DecidableEq ι] (l : List (Matrix ι ι ℚ)) : List (Matrix ι ι ℚ) :=
  l.map fun h => (1 / 2 : ℚ) • (1 - h)

/-- An integral form and a number `ε`. -/
structure FormQuery where
  m : ℕ
  G : Matrix (Fin m) (Fin m) ℤ
  ε : ℚ

instance encFormQuery : Enc FormQuery := ⟨fun q => enc (UnaryNumber.mk q.m, q.G, q.ε)⟩

/-- The answer is a full-rank set in `Λ♯`, in the coordinates of the dual basis, or "failure". -/
@[expose, reducible] def dualSig : Interface := ⟨FormQuery, fun q => Option (Matrix (Fin q.m) (Fin q.m) ℤ)⟩

/-- A pair and a number `ε`. -/
structure PairQuery where
  r : ℕ
  S : Matrix (Fin r) (Fin r) ℚ
  L : Submodule ℤ (Fin r → ℚ)
  N : Submodule ℤ (Fin r → ℚ)
  ε : ℚ

noncomputable instance encPairQuery : Enc PairQuery := ⟨fun q => enc (UnaryNumber.mk q.r, q.S, q.L, q.N, q.ε)⟩

/-- The same with full-rank sets in `L` and in `N♯`, and the given bases of `L` and `N`. -/
structure FrameQuery extends PairQuery where
  v : Fin r → Fin r → ℚ
  v' : Fin r → Fin r → ℚ
  b : Fin r → Fin r → ℚ
  b' : Fin r → Fin r → ℚ

noncomputable instance encFrameQuery : Enc FrameQuery := ⟨fun q => enc (q.toPairQuery, q.v, q.v', q.b, q.b')⟩

/-- `R²` for `R = max(1, R₁ R₂)`. -/
@[expose] def FrameQuery.RSq (q : FrameQuery) : ℚ := max 1 (gsNormSq q.S q.v * gsNormSq q.S q.v')

/-- The answer is a list of sublattices. -/
@[expose, reducible] def framesSig : Interface := ⟨FrameQuery, fun q => List (Submodule ℤ (Fin q.r → ℚ))⟩

@[expose, inherit_doc framesSig, reducible] def summandsSig : Interface :=
  ⟨PairQuery, fun q => List (Submodule ℤ (Fin q.r → ℚ))⟩

/-- The input of Theorem 31.4. -/
structure GroupQuery extends FrameQuery where
  Ω : List (List (Matrix (Fin r) (Fin r) ℚ))
  q : Submodule ℤ (Matrix (Fin r) (Fin r) ℚ)

noncomputable instance encGroupQuery : Enc GroupQuery := ⟨fun q => enc (q.toFrameQuery, q.Ω, q.q)⟩

/-- The answer is a list of matrices. -/
@[expose, reducible] def groupsSig : Interface := ⟨GroupQuery, fun q => List (Matrix (Fin q.r) (Fin q.r) ℚ)⟩

/-- A rational form and a number `ε`. -/
structure GramQuery where
  m : ℕ
  G : Matrix (Fin m) (Fin m) ℚ
  ε : ℚ

instance encGramQuery : Enc GramQuery := ⟨fun q => enc (UnaryNumber.mk q.m, q.G, q.ε)⟩

namespace Blocks

variable {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) (U : Blocks m)

/-- The lattice that the columns in the block of the column `i` span. -/
@[expose] def span (i : Fin m) : Submodule ℤ (Fin m → ℚ) := .span ℤ {y | ∃ j, U.2 j = U.2 i ∧ y = ratV (U.1.col j)}

/-- `U ∈ GL_m(ℤ)`, and `Uᵀ G U` is block diagonal. -/
structure Ok : Prop where
  unit : IsUnit U.1.det
  mono : Monotone U.2
  zero : ∀ i j, U.2 i ≠ U.2 j → ((ratM U.1)ᵀ * G * ratM U.1) i j = 0

/-- The blocks are Gram matrices of the indecomposable orthogonal summands. -/
@[expose] def Good : Prop :=
  ∀ P, G.bilin.IsSummand P ℤ^m ∧ G.bilin.IsIndecomposable P ↔ ∃ i, P = U.span i

/-- If `G = Bᵀ B` with `B ∈ GL_m(ℤ)`, then `Uᵀ G U = 1` and `B U` is a signed permutation matrix. -/
@[expose] def Signed : Prop := ∀ B : Matrix (Fin m) (Fin m) ℤ, IsUnit B.det → G = ratM (Bᵀ * B) →
  (ratM U.1)ᵀ * G * ratM U.1 = 1 ∧
    ∃ (σ : Equiv.Perm (Fin m)) (s : Fin m → ℤˣ), ∀ i j, (B * U.1) i j = if i = σ j then (s j : ℤ) else 0

end Blocks

/-- The answer is such a matrix. -/
@[expose, reducible] def blocksSig : Interface := ⟨GramQuery, fun q => Blocks q.m⟩

/-! ## Inputs and outputs of the circuits -/

/-- The input of the circuit of Theorem 34.3. -/
structure Input (ι : Type) (r : ℕ) : Type where
  /-- the Gram matrix -/
  S : Matrix ι ι ℚ
  /-- `L` -/
  L : Submodule ℤ (ι → ℚ)
  /-- `M` -/
  M : Submodule ℤ (ι → ℚ)
  /-- `Ω` -/
  Ω : EndStr ι
  /-- `(v_i)` -/
  v : Fin r → ι → ℚ
  /-- `(v'_i)` -/
  v' : Fin r → ι → ℚ
  /-- the given basis of `L` -/
  b : Fin r → ι → ℚ
  /-- the given basis of `M` -/
  b' : Fin r → ι → ℚ

/-- A query with its rank and the name of its type of coordinates. -/
structure GenCall : Type where
  rank : ℕ
  ix : Ix
  query : GenQuery rank ix.T

/-- The query `q`, whose type of coordinates has the name `I`. -/
abbrev GenQuery.call (I : Ix) {r : ℕ} (q : GenQuery r I.T) : GenCall := ⟨r, I, q⟩

/-- The answer is a list of matrices. -/
@[expose, reducible] def genSig : Interface := ⟨GenCall, fun q => List (Matrix q.ix.T q.ix.T ℚ)⟩

/-- The query has the further parameter `k`. -/
@[expose, reducible] def split2Sig : Interface := ⟨GenCall × ℕ, fun q => List (Submodule ℤ (q.1.ix.T → ℚ))⟩

end QL.Pair

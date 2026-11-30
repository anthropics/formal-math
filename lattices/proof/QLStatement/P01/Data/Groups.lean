/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Probability
public import QLStatement.P01.Data.Pairs
public import PaperDetails.Common.Spans

/-! TRUSTED; no machine here. Paper 1: the inputs and the outputs of Theorem 36.3, Corollary 36.5 and Theorem 37.14. -/

public section

/-- Definition 36.1: the hypotheses on `r`, `D`, `j₀`, `(μ_j)`, `R₁`, `R`. -/
structure QL.Adjoint.Params (r D : ℕ) (μ : List ℕ) (R₁sq Rsq : ℚ) : Prop where
  one_le_r : 1 ≤ r
  one_le_D : 1 ≤ D
  D_le : D ≤ r ^ 2
  len_le : 2 ^ μ.length ≤ 4 * r ^ 2
  mem : ∀ x ∈ μ, 1 ≤ x ∧ x ≤ D
  R₁_pos : 0 < R₁sq
  one_le_R : 1 ≤ Rsq

namespace QL.Pair

open Matrix Adjoint

/-- Definition 2.2, Definition 33.1: the atoms of a set of projections, for the order `p' ≤ p ↔ p p' = p'`. -/
@[expose] def atoms {R : Type} [Mul R] [Zero R] (B : Set R) : Set R :=
  {p | p ∈ B ∧ p ≠ 0 ∧ ∀ p' ∈ B, p * p' = p' → p' = 0 ∨ p' = p}

variable {r : ℕ} {ι : Type}

/-- The sets `Ω_i` are nonempty. -/
@[expose] def EndStr.Valid (Ω : EndStr ι) : Prop := ∀ A ∈ Ω, A.Nonempty

/-- All sets `Ω_i` are singletons. -/
@[expose] def EndStr.Single (Ω : EndStr ι) : Prop := ∀ A ∈ Ω, A.card = 1

variable [Fintype ι]

section
variable (S : Matrix ι ι ℚ) (L N : Submodule ℤ (ι → ℚ)) (Ω : EndStr ι) (l : List (Submodule ℤ (ι → ℚ)))

/-- The members of `l` are orthogonal summands of `L` that lie in `N` and are pairwise orthogonal. -/
structure SummandsOk : Prop where
  summand : ∀ P ∈ l, S.bilin.IsSummand P L
  le : ∀ P ∈ l, P ≤ N
  orth : l.Pairwise fun P P' => P' ≤ S.bilin.perp P

/-- The members of `l` are all the indecomposable orthogonal summands of `L` that lie in `N`. -/
@[expose] def SummandsAll : Prop := ∀ P, P ∈ l ↔ S.bilin.IsSummand P L ∧ S.bilin.IsIndecomposable P ∧ P ≤ N

/-- `𝔅_Ω(L, N) = 𝔅(L, N) ∩ 𝔯` (Definition 35.2). -/
@[expose] def BBE : Set (Matrix ι ι ℚ) := BB S L N ∩ rr L N Ω

/-- The list consists of the `p L` for pairwise orthogonal nonzero `p ∈ 𝔅_Ω(L, N)`. -/
@[expose] def SplitOk : Prop := ∃ ps : List (Matrix ι ι ℚ), (∀ p ∈ ps, p ∈ BBE S L N Ω ∧ p ≠ 0) ∧
  ps.Pairwise (fun p p' => p * p' = 0) ∧ l = ps.map (act · L)

/-- These `p` are all the atoms of `𝔅_Ω(L, N)`. -/
@[expose] def SplitAll : Prop := ∀ P, P ∈ l ↔ ∃ p ∈ atoms (BBE S L N Ω), act p L = P

/-- What Corollary 36.5 says of the distribution `K` of the output. -/
structure Splits (K : PMF (List (Submodule ℤ (ι → ℚ)))) : Prop where
  ok : ∀ o ∈ K.support, SplitOk S L N Ω o ∧ SummandsOk S L N o
  all : 3 / 4 ≤ K.prob {o | SplitAll S L N Ω o}
  summands : Ω = [] → ∀ o, SplitAll S L N Ω o ↔ SummandsAll S L N o

end

variable [DecidableEq ι]

/-- The matrices in the list `l` are elements of `H`. -/
@[expose] def AllIn (l : List (Matrix ι ι ℚ)) (H : Set (GL ι ℚ)) : Prop := ∀ x ∈ l, ∃ h ∈ H, h.1 = x

/-- They generate `H`. -/
@[expose] def Generates (l : List (Matrix ι ι ℚ)) (H : Set (GL ι ℚ)) : Prop :=
  (Subgroup.closure {h : GL ι ℚ | h.1 ∈ l} : Set (GL ι ℚ)) = H

/-- `O(L; 𝔮)`: the isometries `h` of `L` with `h Ω_i h⁻¹ = Ω_i` for all `i` and `h - 1 ∈ 𝔮`. -/
@[expose] def OrthQ (S : Matrix ι ι ℚ) (L : Submodule ℤ (ι → ℚ)) (Ω : EndStr ι) (q : Submodule ℤ (Matrix ι ι ℚ)) :
    Set (GL ι ℚ) := {h | (IsIsometry S L S L h.1 ∧ Respects h.1 Ω Ω) ∧ h.1 - 1 ∈ q}

namespace GenQuery

variable (q : GenQuery r ι)

/-- `O(L; 𝔮₀)` -/
@[expose] def group : Set (GL ι ℚ) := OrthQ q.S q.L (endStr q.Ω) (q.term 0)

/-- The hypotheses of Theorem 36.3, but for those on `β`. -/
structure Valid : Prop where
  params : Params r q.D q.μ q.R₁sq q.Rsq
  pair : IsPair q.S q.N q.L
  endStr : (endStr q.Ω).Valid
  rank : Module.finrank ℤ q.ring = q.D
  length : q.chain.length = q.μ.length + 1
  chain : IsChain q.ring q.term q.μ.length
  dim : ∀ j < q.μ.length, dimTwo (q.term j) (q.term (j + 1)) ≤ q.μ.getD j 0
  index : (q.term 0).toAddSubgroup.relIndex q.ring.toAddSubgroup = 2 ^ q.D₂
  frame : IsFrame q.S q.L q.v q.R₁sq
  frame' : IsFrame q.S (sharp q.S q.N) q.v' (q.Rsq / q.R₁sq)
  basis : IsBasis q.b q.L ℚ
  basis' : IsBasis q.b' q.N ℚ

/-- What Theorem 36.3 says of the distribution `K` of the output. -/
structure Returns (K : PMF (List (Matrix ι ι ℚ))) : Prop where
  sound : ∀ l ∈ K.support, AllIn l q.group
  complete : 3 / 4 ≤ K.prob {l | Generates l q.group}

/-- The hypotheses of Construction 36.4. -/
structure ValidSplit : Prop extends q.Valid where
  zero : q.μ = []
  single : (Pair.endStr q.Ω).Single

/-- The inputs of Theorem 37.14, for the parameter `k`. -/
structure ValidTwo (k : ℕ) : Prop extends q.ValidSplit where
  one_le : 1 ≤ k
  le : k ≤ r
  border : dimTwo q.ring (Four.ctilde q.ring) ≤ 2 * k * r

end GenQuery

/-- The parameters of the circuit, but for `r` and `β`. (The circuit does not depend on the type of `Ω`.) -/
structure GenPar where
  D : ℕ
  D₂ : ℕ
  μ : List ℕ
  R₁sq : ℚ
  Rsq : ℚ

instance encGenPar : Enc GenPar := ⟨fun P => enc (UnaryNumber.mk P.D, UnaryNumber.mk P.D₂, P.μ, P.R₁sq, P.Rsq)⟩

/-- The parameters in a query. -/
abbrev GenQuery.par (q : GenQuery r ι) : GenPar := ⟨q.D, q.D₂, q.μ, q.R₁sq, q.Rsq⟩

/-- The hypotheses on `β`. -/
@[expose] def GenPar.Within (p : GenPar) (r β : ℕ) : Prop := r ≤ β ∧ leafCount p.R₁sq ≤ β ∧ leafCount p.Rsq ≤ β

/-- The input of Theorem 36.3: a form, bases of `L` and `N`, `Ω`, bases (or generators) of the terms of the chain,
`(v_i)` and `(v'_i)`. For the Gram matrix of a basis of `L`, take `Fin r` for `ι` and the unit vectors for `b`. -/
structure GenInput (r : ℕ) (ι : Type) : Type where
  S : Matrix ι ι ℚ
  b : Fin r → ι → ℚ
  b' : Fin r → ι → ℚ
  Ω : List (List (Matrix ι ι ℚ))
  chain : List (List (Matrix ι ι ℚ))
  v : Fin r → ι → ℚ
  v' : Fin r → ι → ℚ

instance encGenInput {ι : Type} [Enumeration ι] [Enc ι] : Enc (GenInput r ι) :=
  ⟨fun x => enc (x.S, x.b, x.b', x.Ω, x.chain, x.v, x.v')⟩

/-- The input together with the parameters `p`. -/
@[expose] def GenInput.query {ι : Type} (x : GenInput r ι) (p : GenPar) : GenQuery r ι :=
  { x, p with
    L := .span ℤ (Set.range x.b), N := .span ℤ (Set.range x.b'), chain := x.chain.map fun l => .span ℤ {X | X ∈ l} }

/-- The inputs for the parameters `r`, `β`, `p` with the property `ok`, in the coordinates `I`. -/
abbrev GenData (I : Ix) (r β : ℕ) (p : GenPar) (ok : GenQuery r I.T → Prop) : Type :=
  {x : GenInput r I.T // leafCount x ≤ β ∧ ok (x.query p)}

end QL.Pair

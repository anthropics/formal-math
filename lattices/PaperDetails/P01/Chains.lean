/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
public import PaperDefs.P01.PartFive
public import PaperDetails.P01.Pairs
public import PaperDetails.P01.PartOne
public import PaperDetails.P01.Splitting

/-! # Paper 1, Sections 35 to 39: admissible chains; the inputs and outputs of the circuits for generators, summands and
list decoding; the lattice `J(L, N)` -/

@[expose] public section

namespace QL.P01

open Crypto Matrix Real
open Pair (spans)
open scoped Pointwise

/-! ## Admissible chains -/

section

variable {r : ℕ}

/-- Definition 35.2: `𝔮₀ ⊇ ⋯ ⊇ 𝔮_(j₀) = 2𝔯` is an admissible chain of length `j₀` in `𝔯`. -/
def IsAdmissibleChain (𝔯 : Submodule ℤ (Square r ℚ)) (𝔮 : ℕ → Submodule ℤ (Square r ℚ)) (j₀ : ℕ) : Prop :=
  𝔮 0 ≤ 𝔯 ∧ (∀ j < j₀, 𝔮 (j + 1) ≤ 𝔮 j) ∧ 𝔮 j₀ = (2 : ℤ) • 𝔯 ∧ (∀ j ≤ j₀, 𝔮 0 * 𝔮 j ⊔ 𝔮 j * 𝔮 0 ≤ 𝔮 j) ∧
    ∀ j < j₀, 𝔮 j * 𝔮 j ≤ 𝔮 (j + 1)

/-- The dimension of `A/B` over `𝔽₂`, for `2 A ⊆ B ⊆ A`: the logarithm of the index. -/
noncomputable def dimensionModTwo (A B : Submodule ℤ (Square r ℚ)) : ℕ :=
  Nat.log 2 (B.toAddSubgroup.relIndex A.toAddSubgroup)

/-- Definition 37.1: `𝔠̃ = {X ∈ 𝔯 : X 𝔯 + 𝔯 X ⊆ 2 𝔯}`. -/
def annihilatorModTwo (𝔯 : Submodule ℤ (Square r ℚ)) : Submodule ℤ (Square r ℚ) where
  carrier := {X | X ∈ 𝔯 ∧ ∀ Y ∈ 𝔯, X * Y ∈ (2 : ℤ) • 𝔯 ∧ Y * X ∈ (2 : ℤ) • 𝔯}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun Y hY => by
    rw [add_mul, mul_add]; exact ⟨add_mem (ha.2 Y hY).1 (hb.2 Y hY).1, add_mem (ha.2 Y hY).2 (hb.2 Y hY).2⟩⟩
  smul_mem' c _ ha := ⟨Submodule.smul_mem _ c ha.1, fun Y hY => by
    rw [smul_mul_assoc, mul_smul_comm]
    exact ⟨Submodule.smul_mem _ c (ha.2 Y hY).1, Submodule.smul_mem _ c (ha.2 Y hY).2⟩⟩

end

/-! ## Circuits for the generators of `O(L; 𝔮)` -/

/-- The parameters of Definition 36.1 and Theorem 36.3 but for `r` and `β`. The numbers `μ₀, …, μ_(j₀-1)` are the list
`μ`, and `R₁`, `R` are given by their squares. -/
structure ChainParameters : Type where
  (D D₂ : ℕ)
  μ : List ℕ
  (R₁sq Rsq : ℚ)

namespace ChainParameters

instance : Enc ChainParameters := ⟨fun p => enc (UnaryNumber.mk p.D, UnaryNumber.mk p.D₂, p.μ, p.R₁sq, p.Rsq)⟩

variable (p : ChainParameters) (r : ℕ)

/-- The hypotheses of Definition 36.1, and those of Theorem 36.3 on `β`. -/
def Admissible (β : ℕ) : Prop :=
  1 ≤ r ∧ 1 ≤ p.D ∧ p.D ≤ r ^ 2 ∧ 2 ^ p.μ.length ≤ 4 * r ^ 2 ∧ (∀ m ∈ p.μ, 1 ≤ m ∧ m ≤ p.D) ∧ 0 < p.R₁sq ∧
    1 ≤ p.Rsq ∧ p.D₂ ≤ p.D ∧ r ≤ β ∧ bitSize p.R₁sq ≤ β ∧ bitSize p.Rsq ≤ β

/-- `λ = ⌈log (4 r R)⌉`, the least integer with `4^λ ≥ 16 r² R²`. -/
def logRadius : ℕ := Nat.clog 4 ⌈16 * r ^ 2 * p.Rsq⌉₊

/-- `κ`, the least integer with `κ ≥ 7` and `2^κ ≥ 8 R`. -/
def level : ℕ := max 7 (Nat.clog 4 ⌈64 * p.Rsq⌉₊)

/-- `μ_Σ`, the sum of the `ℓ = j₀ + κ - 1` numbers `μ₀, …, μ_(j₀-1), D, …, D`. -/
def generators : ℕ := ∑ j ∈ Finset.range (p.μ.length + p.level - 1), p.μ.getD j p.D

/-- Table 36.1: `𝖲 = μ̄ ℓ (1 + μ_Σ) w^(κ-2) w'`, with the numbers `ℓ`, `d`, `w`, `w'`, `μ̄` of the table. -/
def copies : ℕ :=
  let ℓ := p.μ.length + p.level - 1
  let d := 2 ^ 9 * p.logRadius r ^ 2
  let w := if p.μ.length = 0 then p.D + 1 else p.D + d
  let w' := if p.μ.length = 0 then 1 else w * (p.μ.tail.map (· + d)).prod
  let μbar := (Finset.range ℓ).sup (p.μ.getD · p.D) + Nat.clog 2 (16 * ℓ * (1 + p.generators))
  μbar * ℓ * (1 + p.generators) * w ^ (p.level - 2) * w'

end ChainParameters

/-- The input of Theorem 36.3: a form `G` on `ℚ^r`; bases of `L` and `N` (rows; for the Gram matrix of a basis of `L`
the first basis consists of the unit vectors); the sets `Ω_i`; generators of the terms of the chain; `(v_i)` and
`(v'_i)`. -/
structure ChainInput (r : ℕ) : Type where
  G : Square r ℚ
  (basisL basisN : Fin r → Fin r → ℚ)
  (sets chain : List (List (Square r ℚ)))
  (v v' : Fin r → Fin r → ℚ)

namespace ChainInput

variable {r : ℕ} (x : ChainInput r)

instance : Enc (ChainInput r) := ⟨fun x => enc (x.G, x.basisL, x.basisN, x.sets, x.chain, x.v, x.v')⟩

/-- `L` -/
def L : Sublattice r := .span ℤ (.range x.basisL)

/-- `N` -/
def N : Sublattice r := .span ℤ (.range x.basisN)

/-- `Ω` -/
def Ω : EndomorphismStructure r := x.sets.map List.toFinset

/-- `𝔯` -/
def ring : Submodule ℤ (Square r ℚ) := operatorRing x.L x.N x.Ω

/-- `𝔮_j` -/
def term (j : ℕ) : Submodule ℤ (Square r ℚ) := .span ℤ {X | X ∈ x.chain.getD j []}

/-- The input is as in Theorem 36.3, for the parameters `p` and `β`. -/
structure Valid (p : ChainParameters) (β : ℕ) : Prop where
  bits : bitSize x ≤ β
  form : x.G.PosDef
  bases : LinearIndependent ℚ x.basisL ∧ LinearIndependent ℚ x.basisN
  pair : x.N ≤ x.L
  nonempty : ∀ A ∈ x.Ω, A.Nonempty
  rank : Module.finrank ℤ x.ring = p.D
  length : x.chain.length = p.μ.length + 1
  chain : IsAdmissibleChain x.ring x.term p.μ.length
  dimension : ∀ j < p.μ.length, dimensionModTwo (x.term j) (x.term (j + 1)) ≤ p.μ.getD j 0
  index : (x.term 0).toAddSubgroup.relIndex x.ring.toAddSubgroup = 2 ^ p.D₂
  short : IsFullRankSet x.G x.L (of x.v) p.R₁sq
  dualShort : IsFullRankSet x.G (x.G.toBilin'.dualSubmodule x.N) (of x.v') (p.Rsq / p.R₁sq)

end ChainInput

/-- From `r`, `β` and the parameters `told` the program lists one circuit of size `bound · poly(β)` and space `poly(β)`.
On each valid input with the property `ok` its output is a list of elements of `O(L; 𝔮₀)`, in `μ_Σ` entries, which
generate this group with probability at least `3/4`. The program is not told the type of `Ω`. -/
def FindsIsometries {α : Type} [Enc α] (𝒢 : GateSet) (P : Prog Empty Empty) (C r β : ℕ) (p : ChainParameters) (told : α)
    (bound : ℝ) (ok : ChainInput r → Prop) : Prop :=
  ReturnsList 𝒢 P (UnaryNumber.mk r, UnaryNumber.mk β, told) ((β + 2) ^ C) (bound * (β + 2) ^ C) ((β + 2) ^ C)
    p.generators
    fun x : {x : ChainInput r // x.Valid p β ∧ ok x} =>
      GeneratorsOf (isometryGroup x.1.G x.1.L x.1.Ω (x.1.term 0)) (1 / 4)

/-- The vectors are the rows of a matrix in Hermite normal form, divided by a common denominator. -/
def IsRationalHermiteForm {r : ℕ} (vectors : List (Fin r → ℚ)) : Prop :=
  ∃ (rank denominator : ℕ) (T : Matrix (Fin rank) (Fin r) ℤ), 0 < denominator ∧ IsHNF T ∧
    vectors = .ofFn fun i j => (T i j : ℚ) / denominator

/-- Construction 36.4, after the execution of the given circuit with the output `(h_a)`. The list of the projections `p`
is computed from the `q_a = (1 - h_a) / 2` as in Step 2 of the proof of Theorem 5.2, beginning with the empty list. The
output `l` consists of the sublattices `p L`, each given by the Hermite normal form of a basis, and is sorted in the
lexicographic order of their strings. -/
def IsDecomposition {r : ℕ} (L : Sublattice r) (h : List (Square r ℚ)) (l : List (List (Fin r → ℚ))) : Prop :=
  let projections := (h.map fun h => (1 / 2 : ℚ) • (1 - h)).foldl Pair.splitBy []
  (spans l).Perm (projections.map (image · L)) ∧ (∀ basis ∈ l, IsRationalHermiteForm basis) ∧
    l.Pairwise (bitsOf · ≤ bitsOf ·)

/-! ## List decoding (Proposition 38.1) -/

section

variable {m : ℕ}

/-- The points `z ∈ t + Λ` with `‖z‖ ≤ radius`. -/
def cosetBall (G : Square m) (radius : ℚ) (t : Fin m → ℚ) : Set (Fin m → ℚ) :=
  {z | (∃ y : Fin m → ℤ, z = t + fun i => (y i : ℚ)) ∧ form G z z ≤ radius ^ 2}

/-- The input of Proposition 38.1, in at most `β` bits: a Gram matrix of rank at most `k - 1` modulo two, a full-rank
set in `Λ♯` of Gram-Schmidt norm at most `R₁`, and a target. -/
def IsDecoderInput (β k : ℕ) (R₁sq : ℚ) (x : Square m × Square m × (Fin m → ℚ)) : Prop :=
  bitSize x ≤ β ∧ IsGramMatrix x.1 ∧ IsDualFullRankSet x.1 x.2.1 R₁sq ∧ rankModTwo x.1 ≤ k - 1

/-- `𝖲_k'(m + 1, R)` of Theorem 37.14, with an absolute constant `C₄`, for `k' = min(k + 1, m + 1)` and
`R = max(R₁², 1/τ)`; `λ` and `κ` are as in Definition 36.1. -/
noncomputable def decoderSize (C₄ m k : ℕ) (τ R₁sq : ℚ) : ℝ :=
  let r := m + 1
  let k' := min (k + 1) r
  let R := max R₁sq (1 / τ)
  let lambda := Nat.clog 4 ⌈16 * r ^ 2 * R ^ 2⌉₊
  let kappa := max 7 (Nat.clog 4 ⌈64 * R ^ 2⌉₊)
  min ((r : ℝ) ^ 2 + 1) (C₄ * (k' * r + √(k' * r) * lambda)) ^ (kappa + C₄)

/-- From `m`, `β` and the parameters `told` the program lists one circuit of size `size · poly(β)` and space
`q poly(β)`. Its output is a subset of the ball, as a list that is sorted by the strings, in a register with the given
number of entries, and with probability at least `1 - ε` it is the ball. -/
def ListsBall {α : Type} [Enc α] (𝒢 : GateSet) (P : Prog Empty Empty) (C m β k q entries : ℕ) (told : α) (size : ℝ)
    (ε R₁sq radius : ℚ) : Prop :=
  ReturnsList 𝒢 P (UnaryNumber.mk m, UnaryNumber.mk β, told) ((β + 2) ^ C) (size * (β + 2) ^ C)
    (q * (β + 2) ^ C) entries
    fun x : {x // IsDecoderInput (m := m) β k R₁sq x} =>
      let ball := cosetBall x.1.1 radius x.1.2.2
      OneSided (fun l => l.Pairwise (bitsOf · < bitsOf ·) ∧ ∀ z ∈ l, z ∈ ball) (∀ z, z ∈ · ↔ z ∈ ball) ε

/-- The hypotheses of Proposition 38.1 on the numbers; `q` is the least positive integer with `q² τ² ≥ 4 m R₁²`. -/
def AreDecoderParameters (m β k q : ℕ) (ε τ R₁sq : ℚ) : Prop :=
  1 ≤ m ∧ m ≤ β ∧ 1 ≤ k ∧ k ≤ m + 1 ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < τ ∧ τ ≤ 1 / 2 ∧ 0 < R₁sq ∧ bitSize ε ≤ β ∧
    bitSize R₁sq ≤ β ∧ IsLeast {n : ℕ | 0 < n ∧ 4 * m * R₁sq ≤ n ^ 2 * τ ^ 2} q

/-- The number of entries of the output register, which Proposition 38.1 does not print: `m + 1` for each of
`⌈½ log (q / ε)⌉` executions on each of `q` lattices (proof of Proposition 27.1). -/
def decoderEntries (m q : ℕ) (ε : ℚ) : ℕ := q * (Nat.clog 4 ⌈q / ε⌉₊ * (m + 1))

end

/-! ## The lattice `J(L, N)` -/

variable {r : ℕ}

/-- A vector of `V^8 = V^4 × V^4`. -/
abbrev EightVectors (r : ℕ) : Type := (Fin 4 ⊕ Fin 4) × Fin r → ℚ

/-- Definition 39.1: `y` lies in `J(L, N) = N^8 + {(x, x Q) : x ∈ (L♯)^4}`, for `L = ℤ^r`; `Λ♮` is `J(Λ, Λ)`. -/
def InEightfold (G : Square r ℚ) (N : Sublattice r) (Q : Square 4) (y : EightVectors r) : Prop :=
  ∃ x : Fin 4 → Fin r → ℚ, (∀ a, x a ∈ G.toBilin'.dualSubmodule ℤ^r) ∧ (∀ a, y.curry (.inl a) - x a ∈ N) ∧
    ∀ b, y.curry (.inr b) - ∑ a, Q a b • x a ∈ N

/-- The Gram-Schmidt vectors of the family `v` have squared norm at most `bound` for the form `b`: each `v i` is within
this squared distance of the span of the vectors before it. -/
def GramSchmidtAtMost {V : Type} [AddCommGroup V] [Module ℚ V] {k : ℕ} (b : V → V → ℚ) (v : Fin k → V) (bound : ℚ) :
    Prop :=
  ∀ i, ∃ u ∈ Submodule.span ℚ (v '' Set.Iio i), b (v i - u) (v i - u) ≤ bound

/-- The form on `V^8`. -/
def eightfoldForm (G : Square r ℚ) (y y' : EightVectors r) : ℚ := ∑ a, y.curry a ⬝ᵥ G *ᵥ y'.curry a

end QL.P01

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.Descent
public import PaperDetails.P01.Shapes

/-! # Paper 1, Part 3: the algorithm Approx (Constructions 17.12, 17.13 and 17.15)

The numbers `38`, `182`, `3400`, `27700000` and `2^880` are values of the absolute constants `C_c`, `C_Θ`, `C_m`, `C_M`
and `C_a`. In place of the algorithms in the proofs of Propositions 19.7 and 21.14, Approx takes any values with the
properties (Rank one) and (Square root), after any calls of the sampling oracle. -/

@[expose] public section

namespace QL.P01

open Crypto Matrix Real NumberField Module Procedure Function

variable {N δ : ℕ} {E : Type} [Field E] [NumberField E]

/-! ### Products and families -/

open Classical in
/-- Lemma 17.2 (c): `c` is the product on `L_ν` of the triples in the list. A form on `V_ν` is determined by its values
at the tensors `γ 𝗉_ν`, which are the tensor products of the `γ 𝗉_μ` for the shapes `μ` of the factors. -/
def IsProduct (l : List (Σ μ : Fin δ → ℕ, Triple E μ)) {ν : Fin δ → ℕ} (c : Triple E ν) : Prop :=
  let value {μ} (F : Matrix _ _ E) γ γ' := semistandard (flagVector μ γ) ⬝ᵥ F *ᵥ semistandard (flagVector μ γ')
  (∀ γ γ', value c.φ γ γ' = (l.map fun f => value f.2.φ γ γ').prod ∧
    value c.G γ γ' = (l.map fun f => value f.2.G γ γ').prod) ∧ c.s = (l.map (·.2.s)).prod

/-- A triple for each shape; only finitely many are read. -/
abbrev Family (E : Type) (δ : ℕ) : Type := ∀ ν : Fin δ → ℕ, Triple E ν

/-- The entry at `ν` as a factor of a product; a factor of shape `0` is omitted. -/
def factor (C : Family E δ) (ν : Fin δ → ℕ) : List (Σ μ : Fin δ → ℕ, Triple E μ) := if ν = 0 then [] else [⟨ν, C ν⟩]

/-- Definition 16.1: `λ° = λ - a_δ ω_δ`. -/
def reduced (μ : Fin δ → ℕ) (a : Fin δ) : ℕ := μ a - columnCount μ δ

/-- Definition 17.11: the factors of `𝒞(λ)` for `λ = λ° + k ω_δ`; the family `O` holds the forms of (Rank one). -/
def factors (O C : Family E δ) (μ : Fin δ → ℕ) : List (Σ μ : Fin δ → ℕ, Triple E μ) :=
  factor C (reduced μ) ++ factor O (columnCount μ δ • fundamentalWeight δ δ)

/-- `ν` is a shape with `a_δ = 0` and `l` columns. -/
def IsReducedShape (l : ℕ) (ν : Fin δ → ℕ) : Prop := Antitone ν ∧ columnCount ν δ = 0 ∧ extendByZero ν 0 = l

/-- The number `α₁` of columns. -/
def EvenPartition.columns {g j : ℕ} (α : EvenPartition δ g j) : ℕ := extendByZero (fun a => (α.1 a).1) 0

/-- Definition 16.3: `∑_k ω_(f c_k)` over the lengths `c_k` of the columns of `α`; this is `λ^±(α)` for
`f c = g ± c`. -/
def EvenPartition.side {g j : ℕ} (α : EvenPartition δ g j) (f : ℕ → ℕ) : Fin δ → ℕ :=
  ∑ k ∈ Finset.range α.columns, fundamentalWeight δ (f (Finset.card {a | k < α.1 a}))

/-! ### The numbers -/

/-- The numbers of Approx that do not depend on the lattice. -/
structure ApproxNumbers (δ : ℕ) where
  /-- `M` of Section 16.2 -/
  M : ℕ
  /-- `m_c` of Section 16.2 -/
  m : ℕ
  /-- `Θ` of Definition 22.2 -/
  Θ : ℚ
  /-- `a₀` of Definition 17.7 -/
  a₀ : ℚ
  /-- the `w_α` of Definition 21.10 -/
  w : ∀ g j, EvenPartition δ g j → ℝ

/-- `D = 16 τ M`, where `τ = ⌊δ²/4⌋`. -/
def ApproxNumbers.D (n : ApproxNumbers δ) : ℕ := 16 * (δ ^ 2 / 4) * n.M

/-- The numbers that Convention 17.6 allows. -/
structure ApproxNumbers.IsAllowed (n : ApproxNumbers δ) (N : ℕ) (η : ℚ) : Prop where
  M : IsPowerOfTwoNear n.M (exp (27700000 * (log (2 * N) + δ ^ 2 + log (1 / η))))
  m : IsPowerOfTwoNear n.m (3400 * δ ^ 2 * log (2 * δ * N / η) / η)
  Θ : IsPowerOfTwoNear n.Θ ((2 ^ δ ^ 2 * N * logb 2 n.D) ^ 182)
  a₀ : IsPowerOfTwoNear n.a₀ (2 ^ 880 * roundingFactor N ^ 4)
  w : ∀ g j α, EvenPartition.IsWeight α (n.w g j α)

/-! ### The two stages -/

section

variable (θ : Basis (Fin N) ℚ E) (x : WrittenLattice N δ) (U : HermitianLattice E (Fin δ)) (𝒪 : Oracles N) (η : ℚ)
  (M : ℕ) (a₀ Θ : ℚ) (w : ∀ g j, EvenPartition δ g j → ℝ) (O C : Family E δ)

local notation "τ" => (δ ^ 2 / 4 : ℕ)
local notation "D" => 16 * (δ ^ 2 / 4) * M
local notation "ϑ₀" => log (roundingFactor N)
local notation "h" => Matrix.map (Prod.snd x) (LinearEquiv.symm (Basis.equivFun θ))

/-- Construction 17.12, the round for `g` and `m = 2j`. The entry of `G` at `i ω_g` is `𝒢_g(i)`; `B` is `B_g(m)` of
(16.8). -/
noncomputable def ascentRound (p : ℕ → ℝ) (A : ℚ) (g j : ℕ) (G : Family E δ) :
    Procedure (Family E δ ⊕ U.Saturated) := do
  let ω := fundamentalWeight δ g
  let odd ← any (IsProduct (factor G ((2 * j - 2) • ω) ++ factors O C ω))
  let G := update G ((2 * j - 1) • ω) odd
  let c ← any (IsProduct (factor G ((2 * j - 2) • ω) ++ factors O C (2 • ω)))
  let forms ← any fun forms : ∀ α : EvenPartition δ g j, Triple E α.shape => ∀ α,
    let row := factor G ((2 * j - α.columns) • ω)
    IsProduct (row ++ row ++ factors O C (α.side (g - ·)) ++ factors O C (α.side (g + ·))) (forms α)
  let B : ℝ := 2 * (2 * j) * p g + (1 - 1 / (2 * τ)) * A * (g * (δ - g)) * (2 * j) + A * M / 2 +
    (4 * ϑ₀ + 38 * δ ^ 2 * (1 + log M))
  let y ← any (IsPowerOfTwoNear · (exp (B - 22 * log Θ - 2)))
  Sum.map (update G ((2 * j) • ω)) id <$> descent θ x U 𝒪 Θ a₀ (w g j) forms c y

/-- Construction 17.12, the first stage: `g = 1, …, δ - 1` and `m = M + 2, M + 4, …, D`. -/
noncomputable def firstStage (𝒲 : List U.Saturated) (A : ℚ) : Procedure (Family E δ ⊕ U.Saturated) :=
  forEachUntil (fun g => forEachUntil (ascentRound θ x U 𝒪 M a₀ Θ w O C (polygonOf U {W | W ∈ 𝒲}) A g)
    (List.range' (M / 2 + 1) (D / 2 - M / 2))) (List.range' 1 (δ - 1)) C

/-- Construction 17.13, part 2, for one shape `ν` with `l` columns: (Square root), for the shapes `λ(α)` of Proposition
21.14. -/
noncomputable def rootRound (l : ℕ) (C' : Family E δ) (ν : Fin δ → ℕ) : Procedure (Family E δ) := do
  let forms ← any fun forms : ∀ α : DominantTableau ν ν, Triple E α.shape => ∀ α,
    IsProduct (factors O (if l < extendByZero (reduced α.shape) 0 then C' else C) α.shape) (forms α)
  update C' ν <$> 𝒪.computes fun c => ∀ Ω, (∀ α, IsMajorized θ U (writeForm θ (forms α)) ∧ log (forms α).s ≤ Ω) →
    IsSquareRoot θ U Ω (writeForm θ c)

open Classical in
/-- Construction 17.13, the second stage. -/
noncomputable def secondStage (G : Family E δ) : Procedure (Family E δ) := do
  let C' : Family E δ ← any fun C' => ∀ l ν, D < 2 * l → l ≤ D → IsReducedShape l ν → ∃ T c, IsRestriction ν h T ∧
    IsProduct ((List.range' 1 δ).flatMap fun g => factor G (columnCount ν g • fundamentalWeight δ g)) c ∧
    C' ν = normalization θ T c
  (List.range' 1 (D / 2)).reverse.foldlM (init := C') fun C' l => do
    let shapes : List _ ← any fun shapes => shapes.Nodup ∧ ∀ ν, ν ∈ shapes ↔ IsReducedShape l ν
    shapes.foldlM (rootRound θ U 𝒪 O C l) C'

/-! ### Approx -/

/-- Construction 17.15, part 2: the test `A > A_*` and an outer iteration, for the state `(𝒲, A, 𝒞)`. The chain is
listed by increasing rank. -/
noncomputable def outerRound (s : List U.Saturated × ℚ × Family E δ) :
    Procedure ((List U.Saturated × ℚ × Family E δ) ⊕ List U.Saturated × Family E δ) :=
  let (𝒲, A, C) := s
  if η / (4 * τ) < A then do
    mark .outerIteration
    let (𝒲, G) ← loop (s := 𝒲) fun 𝒲 => do
      match ← firstStage θ x U 𝒪 M a₀ Θ w O C 𝒲 A with
      | .inl G => return .inr (𝒲, G)
      | .inr W => mark .newSubmodule; return .inl (𝒲.orderedInsert (moduleRank ·.1 ≤ moduleRank ·.1) W)
    let C' ← secondStage θ x U 𝒪 M O C G
    return .inl (𝒲, max (η / (4 * τ)) ((1 - 1 / (4 * τ)) * A), C')
  else pure (.inr (𝒲, C))

/-- (Rank one) for `k`, added to the family `O`. -/
noncomputable def rankOneRound (k : ℕ) : Procedure (Family E δ) :=
  update O (k • fundamentalWeight δ δ) <$> 𝒪.computes fun c =>
    IsMajorized θ U (writeForm θ c) ∧ log c.s ≤ 2 * k * U.metric.degree U.carrierModule + (2 * ϑ₀ + 12)

/-- Construction 17.15, the algorithm Approx, with the numbers `n`. -/
noncomputable def approx (n : ApproxNumbers δ) : Procedure (Approximation N δ) := do
  mark (.approx n.D)
  let b ← any (IsLeast {b : ℕ | 1 ≤ b ∧ U.HasIntegralValues ((b : E) • h)})
  let A₀ ← any (IsPowerOfTwoNear · (max 1 (log b - 2 * U.slopeOfLattice)))
  let O ← (List.range' 1 n.D).foldlM (rankOneRound θ U 𝒪) fun _ => ⟨0, 0, 0⟩
  let C : Family E δ ← any fun C => ∀ l ν, 1 ≤ l → l ≤ n.D → IsReducedShape l ν → ∃ T, IsRestriction ν h T ∧
    IsRestriction ν ((b : E) • h) (C ν).φ ∧ (C ν).G = ((C ν).s : E) • T ∧
    IsPowerOfTwoNear (C ν).s (finrank ℚ (flagSpan δ (columnLength ν) ℚ) *
      exp (2 * weightedSum ν (polygonOf U ({⊥, ⊤} : Set U.Saturated)) + A₀ * weightedSum ν fun g => g * (δ - g)))
  let (𝒲, C) ← loop (outerRound θ x U 𝒪 η n.M n.a₀ n.Θ n.w O) ([⊥, ⊤], A₀, C)
  let chain ← any (List.Forall₂ (fun W rows => IsHNFBasis θ x U rows ∧ submoduleOfRows θ x U rows = W) 𝒲)
  let last := C (fundamentalWeight δ 1)
  let F : Matrix _ _ E ← any fun F => ∀ Q Q' a b, column Q.1 0 = {a} → column Q'.1 0 = {b} → F a b = last.φ Q Q'
  return ⟨chain, n.m, fun _ => (C _).φ.map θ.equivFun, F.map θ.equivFun, last.s, fun _ => inferInstance⟩

end

end QL.P01

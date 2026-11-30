/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P02
public import PaperDetails.Common.Oracle

/-! # Paper 2: time bounds, repeated runs, and oracles with state (Remark 8.6) -/

@[expose] public section

namespace QL.P02

open Common Crypto Matrix

/-- Given the numbers `a` and a basis of rank `n`, `P` keeps its time bound, also if no oracle of the assumed kind
exists. -/
def HaltsOnBases {α : Type} [Enc α] (P : PolyOracleProgram) (u : ℕ) (a : α) (n : ℕ) : Prop :=
  ∀ B : RatMatrix n n, HasIndependentColumns B → P.Halts u (a, B)

/-- `SolvesWith`, by a program that does not read `u`. -/
def UntoldSolves {α I J : Type} {O : I → Type} {O' : J → Type} [Enc α] [Enc I] [Enc J] [∀ x, Enc (O x)]
    [∀ x, Enc (O' x)] (P : PolyOracleProgram) (u : ℕ) (a : α) (𝒪 : RandomFunction J O') (A : Search I O) (p : ℝ)
    (queries : ℕ∞ := ⊤) (ok : J → Prop := ⊤) : Prop :=
  P.Untold ∧ SolvesWith P u a 𝒪 A p queries ok

/-- `FindMinimaAndClosest`, by such programs. -/
def UntoldFind {α J : Type} {O : J → Type} [Enc α] [Enc J] [∀ x, Enc (O x)] (P₁ P₂ : PolyOracleProgram) (u₁ u₂ : ℕ)
    (a : α) (𝒪 : RandomFunction J O) (n : ℕ) (γ : ℝ) : Prop :=
  UntoldSolves P₁ u₁ a 𝒪 (MinimaFiltration n γ) (1 - 2⁻¹ ^ n) ∧ UntoldSolves P₂ u₂ a 𝒪 (CVP (n - 1) γ) (1 - 2⁻¹ ^ n)

/-- Given `j₀` in place of `δ`, the program `Q` returns what `pick` makes of the outputs of independent runs of `P` with
`δ = 2^(-j)`, `0 ≤ j ≤ j₀`, where runs without output are dropped: its output has this law. The times are polynomial in
`u (1/δ)` and in `u (2^j₀)`. -/
def PicksFromRuns {α γ : Type} [Enc α] [Enc γ] (Q P : PolyOracleProgram) (u : ℕ → ℕ) {n m q : ℕ} (βsq j₀ : ℕ) (x : α)
    (𝒪 : RandomFunction (Matrix (Fin n) (Fin m) (ZMod q)) fun _ => Fin m → ℤ) (pick : List γ → Option γ) : Prop :=
  ∃ μ : ℕ → PMF (Option γ), (∀ j, P.Runs (u (2 ^ j)) ((n, m, q, βsq, (2⁻¹ ^ j : ℚ)), x) 𝒪.spec ⊤ ⊤ (· = μ j)) ∧
    Q.Runs (u (2 ^ j₀)) ((n, m, q, βsq, j₀), x) 𝒪.spec ⊤ ⊤
      (· = ((List.range (j₀ + 1)).mapM μ).map fun found => pick found.reduceOption)

variable {α I J : Type} {O : I → Type} {O' : J → Type} [Enc α] [Enc I] [Enc J] [∀ x, Enc (O x)] [∀ x, Enc (O' x)]
  (P : PolyOracleProgram) (u : ℕ) (a : α) (𝒮 : Set (RandomFunction J O')) (A : Search I O) (p : ℝ)

/-- `P` solves `A` with every oracle with state: its answers depend on the earlier queries and answers `l` only, and in
each such state it answers as a member of `𝒮`, as far as answers fit into a word. If `𝒮` is empty, only
halting is claimed. `P` halts within its time bound. -/
def SolvesInEveryState : Prop :=
  ∀ x, A.IsInstance x → P.Halts u (a, x) ∧ P.Outputs u (a, x) (fun {W} K =>
    (∀ l, ∃ 𝒪 ∈ 𝒮, ∀ t : Transcript (oracleAndCoin W), t.base.log = l → ∀ q y, IsQuery q y → ∀ z : O' y,
      bitSize z ≤ W → (K t q).toOuterMeasure {w | Holds w z} = 𝒪 y (some z)) ∧
    ∀ t t', t.base.log = t'.base.log → K t = K t') fun μ => p ≤ A.wins x μ

/-- Moreover, `P` does not read `u`. -/
def SolvesWithState : Prop := P.Untold ∧ SolvesInEveryState P u a 𝒮 A p

end QL.P02

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.Majorized
public import PaperDetails.P01.TensorProducts

/-! # Paper 1, Part 3: functions on shapes and the square-root step (for Propositions 16.6 and 21.14) -/

@[expose] public section

namespace QL.P01

open Crypto Real NumberField Module

/-- The hypotheses of Proposition 16.6 on a function `H` on the shapes, for the numbers `M`, `D`, `ϑ₀`, `C_z`, `c_Q` and
`w_α`. -/
structure HasShapeRules {δ : ℕ} (M D : ℕ) (ϑ₀ Cz cQ : ℝ) (w : ∀ g j, EvenPartition δ g j → ℝ) (p : ℕ → ℝ)
    (H : (Fin δ → ℕ) → ℝ) : Prop where
  zero : H 0 = 0
  subadditivity : ∀ ν ν', Antitone ν → Antitone ν' → H (ν + ν') ≤ H ν + H ν'
  rankOne : ∀ k : ℕ, 1 ≤ k → H (k • fundamentalWeight δ δ) ≤ 2 * k * p δ + (2 * ϑ₀ + 12)
  squareRoot : ∀ ν, Antitone ν → let l := extendByZero ν 0
    1 ≤ l → 2 * l ≤ D →
      ∃ μ, Antitone μ ∧ IsDominatedBy μ (2 • ν) ∧ H ν ≤ H μ / 2 + ϑ₀ + Cz * δ ^ 2 * log (1 + l)
  weighted : ∀ g j, 0 < g → g < δ → M < 2 * j → 2 * j ≤ D → H ((2 * j) • fundamentalWeight δ g) ≤
    max (2 * (2 * j) * p g) (log (∑ α, w g j α * exp (H α.shape / 2))) + cQ + 2

noncomputable instance {δ : ℕ} {ν ν' : Fin δ → ℕ} : Enc (DominantTableau ν ν') := inferInstanceAs (Enc (Subtype _))

noncomputable instance {δ : ℕ} {ν ν' : Fin δ → ℕ} : Enumeration (DominantTableau ν ν') :=
  inferInstanceAs (Enumeration (Subtype _))

/-- The triple is `(F, s T, s)` with `(3/10) s T ≤ rk(L_ν) F ≤ s T`, where `T` is the metric of `L_ν(U)`. -/
def IsBalanced {N δ : ℕ} {E : Type} [Field E] [NumberField E] (θ : Basis (Fin N) ℚ E) (U : HermitianLattice E (Fin δ))
    {ν : Fin δ → ℕ} (f : WrittenTriple N ν) : Prop :=
  ∃ L, IsWeylModule ν U L ∧ ∀ v : Place E,
    let F := (onTableaux (f.1.map θ.equivFun.symm)).map v
    let G := (onTableaux (f.2.1.map θ.equivFun.symm)).map v
    let sT := (f.2.2 : ℝ) • L.metric.gram v
    L.IsAtMostAt v G sT ∧ L.IsAtMostAt v sT G ∧
      L.IsAtMostAt v ((3 / 10 : ℝ) • sT) ((L.rank : ℝ) • F) ∧ L.IsAtMostAt v ((L.rank : ℝ) • F) sT

/-- The output in (Square root) of Proposition 17.9: a majorized form on `L_ν` with (17.2), where `ν` has `l` columns
and `z(l) = C_z δ² log(1 + l)`; `6` is a value of `C_z`. -/
def IsSquareRoot {N δ : ℕ} {E : Type} [Field E] [NumberField E] (θ : Basis (Fin N) ℚ E) (U : HermitianLattice E (Fin δ))
    (Ω : ℝ) {ν : Fin δ → ℕ} (f : WrittenTriple N ν) : Prop :=
  let l := extendByZero ν 0
  IsMajorized θ U f ∧ IsBalanced θ U f ∧ log f.2.2 ≤ Ω / 2 + log (roundingFactor N) + 6 * δ ^ 2 * log (1 + l)

end QL.P01

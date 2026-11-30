/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Trace
public import QLStatement.P01.Data.Modules
public import QLStatement.P01.Text.Decoding.Compare
public import PaperDefs.Common.Lattices

/-! TRUSTED. The results of Section 11 of paper 1 on which Theorem 11.14 rests. Nothing is assumed.
`IsBelow X l W` says that `W = X^{≤ λ}` for `λ = l`; the quotients `Y_(i+1) / Y_i` of a chain are numbered from `0`. -/

public section

namespace QL.ModuleLattices

open InnerProductSpace (gramSchmidt)
open Euclid Finset

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Corollary 11.2. -/
structure BelowContains (X : Submodule ℤ F) : Prop where
  /-- (a) -/
  vectors : ∀ l > 0,
    ∀ W, IsBelow X l W → (∀ x ∈ X, ‖x‖ ≤ l → x ∈ W) ∧ ∀ Y ≤ X, Semistable Y → normalizedDet Y ≤ l → Y ≤ W
  /-- (b) -/
  covol_le : ∀ l > 0, ∀ W, IsBelow X l W → covolume W ≤ l ^ latticeRank W
  /-- (c) -/
  mono : ∀ l > 0, ∀ l' ≥ l, ∀ W W', IsBelow X l W → IsBelow X l' W' → W ≤ W'
  isometry : ∀ l > 0, ∀ W, IsBelow X l W → ∀ f : F →ₗ[ℝ] F, linearImage f X = X → (∀ x ∈ linearSpan X, ‖f x‖ = ‖x‖) →
    linearImage f W = W
  chains : ∀ Y p, IsSaturatedChain X Y p →
    ⨅ i < p, extendedMinNormalizedDet (quotientLattice (Y i) (Y (i + 1))) ≤ extendedMinNormalizedDet X ∧
      .ofReal (determinantSmoothing X) ≤
        ⨆ i < p, ENNReal.ofReal (determinantSmoothing (quotientLattice (Y i) (Y (i + 1))))

/-- Corollary 11.4, for `X ≠ 0`: the assertions on `X^{≤ λ}`, chains and bases. -/
structure Profile (X : Submodule ℤ F) : Prop where
  /-- (a): `X^{≤ λ} = X_i` for `α_i ≤ λ < α_(i+1)` -/
  terms : ∀ Y s, IsCanonical X Y s → ∀ i ≤ s, ∀ l > 0, (i = 0 ∨ normalizedDet (quotientLattice (Y (i - 1)) (Y i)) ≤ l) →
    (i = s ∨ l < normalizedDet (quotientLattice (Y i) (Y (i + 1)))) → IsBelow X l (Y i)
  least : ∀ j ∈ Icc 1 (latticeRank X),
    IsLeast {l | 0 < l ∧ ∃ W, IsBelow X l W ∧ j ≤ latticeRank W} (successiveNormalizedDet X j)
  /-- (b) -/
  chains : ∀ Y p, IsSaturatedChain X Y p → ∀ i < p, ∀ j ∈ Ioc (latticeRank (Y i)) (latticeRank (Y (i + 1))),
    ⨅ i' ∈ Set.Ico i p, extendedMinNormalizedDet (quotientLattice (Y i') (Y (i' + 1))) ≤
        .ofReal (successiveNormalizedDet X j) ∧
      .ofReal (successiveNormalizedDet X j) ≤
        ⨆ i' ≤ i, ENNReal.ofReal (determinantSmoothing (quotientLattice (Y i') (Y (i' + 1))))
  bases : ∀ r (b : Fin r → F), IsBasis b X → ∀ j : Fin r,
    (∃ i ≥ j, ‖gramSchmidt ℝ b i‖ ≤ successiveNormalizedDet X (j + 1)) ∧
      ∃ i ≤ j, successiveNormalizedDet X (j + 1) ≤ ‖gramSchmidt ℝ b i‖

/-- Lemma 11.5, for the module lattice `(Λ, ζ)` of ring degree `n`: the assertions on `Λ^{≤ λ}` and on lines. -/
structure BelowModule (n : ℕ) (Λ : Submodule ℤ F) (ζ : F ≃ₗᵢ[ℝ] F) : Prop where
  /-- (a) -/
  submodule : ∀ l > 0, ∀ W, IsBelow Λ l W → IsSubmod ζ W Λ ∧ IsSaturated W Λ
  /-- (c); `Λ ∩ K x` is the only line that contains `x` -/
  vector : ∀ x ∈ Λ,
    x ≠ 0 → (∃! L, IsLine n ζ L Λ ∧ x ∈ L) ∧ ∀ L, IsLine n ζ L Λ → x ∈ L → normalizedDet L ≤ normalizedDet (cyc ζ x)
  norm : ∀ x ∈ Λ, x ≠ 0 → normalizedDet (cyc ζ x) ≤ ‖x‖
  lines : ∀ l > 0, ∀ W, IsBelow Λ l W →
    (∀ L, IsLine n ζ L Λ → normalizedDet L ≤ l → L ≤ W) ∧ ∀ x ∈ Λ, x ≠ 0 → normalizedDet (cyc ζ x) ≤ l → x ∈ W

end

/-- The input of Lemma 11.6 (a): the Gram matrix of `W`, the number `a` in unary, and `λ^(2a)`. -/
abbrev Comparison : Type := Σ r : ℕ, Matrix (Fin r) (Fin r) ℚ × UnaryNumber × ℚ

/-- Lemma 11.6 (a), for any lattice `W ≠ 0` with a rational Gram matrix: a sublattice, or a quotient
`quotientLattice W₁ W₂`. -/
@[expose] def Compares (P : Crypto.Prog Empty Empty) (C : ℕ) : Prop := ∃ y : Comparison → Bool × Bool × Bool,
  FPByText P C (·.2) (fun x => compareNd x.2.1 x.2.2.1.n x.2.2.2) y ∧
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (W : Submodule ℤ F) r
    (b : Fin r → F) (G : Matrix (Fin r) (Fin r) ℚ) (a : ℕ) (L : ℚ) (l : ℝ), W ≠ ⊥ → IsBasis b W →
    Matrix.gram ℝ b = G.map (↑) → 1 ≤ a → 0 < l → l ^ (2 * a) = L →
      ((y ⟨r, G, ⟨a⟩, L⟩).1 ↔ normalizedDet W < l) ∧ ((y ⟨r, G, ⟨a⟩, L⟩).2.1 ↔ normalizedDet W = l) ∧
        ((y ⟨r, G, ⟨a⟩, L⟩).2.2 ↔ l < normalizedDet W)

end QL.ModuleLattices

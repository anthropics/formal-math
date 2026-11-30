/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Abstract
public import QLStatement.Base.Lattice.Realized
public import QLStatement.P01.Side.NTRU.Trapdoors

/-! TRUSTED. Paper 1, the texts after Proposition 13.5 and Corollary 13.6: the worst-case problems of [LS15] and [FPS22]
that the programs of Theorems B (b) and D (b) solve; the sentence of the abstract on rank two. Nothing is assumed. -/

public section

namespace QL.Euclid

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- [FPS22, Definition 2.12]: `M` is a `γ`-uSVP instance. There the norm is `√n` times that of the coefficients, for
which `𝒩(M)^(1/2n)` is `nd M`; the condition does not change if the norm is scaled. -/
@[expose] def IsUSVP (n : ℕ) (γ : ℝ) (M : Submodule ℤ F) : Prop := ∃ s ∈ M, s ≠ 0 ∧ √n * ‖s‖ ≤ normalizedDet M / γ

/-- [FPS22, Definition 2.14]: `L` is a densest submodule of rank one, a solution of `γ`-wc-uSVP_mod. -/
structure IsDensest (n : ℕ) (ζ : F ≃ₗᵢ[ℝ] F) (L M : Submodule ℤ F) : Prop extends IsSubmod ζ L M where
  rk_eq : latticeRank L = n
  nd_le : ∀ N, IsSubmod ζ N M → latticeRank N = n → normalizedDet L ≤ normalizedDet N

end QL.Euclid

namespace QL

open Crypto ModuleLattices

/-- On `Λ`, given in `κ` words: if `γ(Λ) > 1`, `P` returns the densest submodule of rank one; it
solves `γ`-wc-uSVP_mod for every `γ > 1`. If `γ(Λ) ≤ 1` it returns a certificate, and only then `V` accepts a string
with a chain of two sublattices. -/
@[expose] def ModuleLattices.ModuleLattice.UniqueSolved (Λ : ModuleLattice) (P V : Prog Empty Empty) (C κ : ℕ) : Prop :=
  ∃ ζ, Λ.query.q.Realizes Λ.b (spannedLattice Λ.b) ζ ∧
    let densest := SolvesWithin P κ Λ.data (steps C Λ.n 2 κ) fun o : List (List (Fin Λ.r → ℤ)) × List Bool =>
      ∃ B₀ B B₂, o.1 = [B₀, B, B₂] ∧ Euclid.IsDensest Λ.n ζ (sublattice Λ.b B) (spannedLattice Λ.b)
    (1 < Euclid.gap Λ.n ζ (spannedLattice Λ.b) → densest) ∧
      (∀ γ, 1 < γ → Euclid.IsUSVP Λ.n γ (spannedLattice Λ.b) → densest) ∧
    (Euclid.gap Λ.n ζ (spannedLattice Λ.b) ≤ 1 → SolvesWithin P κ Λ.data (steps C Λ.n 2 κ)
      fun o : List (List (Fin Λ.r → ℤ)) × List Bool => o.1.length = 2 ∧ Λ.IsCertificate V C o.1 o.2) ∧
    ∀ (Y : List (List (Fin Λ.r → ℤ))) (w : List Bool), Y.length = 2 → 1 < Euclid.gap Λ.n ζ (spannedLattice Λ.b) →
      Maps V C (Λ.data, Y, w) false

/-- The text after Corollary 13.6. -/
@[expose] def ModuleLattices.UniqueSVP (P V : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ (Λ : ModuleLattice) κ, Λ.k = 2 → 1 ≤ κ → Λ.UniqueSolved P V C κ

/-- The abstract, rank two: in quasi-polynomial time `P` computes the densest submodule of rank one if it is denser than
the lattice. -/
@[expose] def ModuleLattices.DensestInRankTwo (P : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ (a κ : ℕ) (Λ : ModuleLattice), Λ.n = 2 ^ a → 1 ≤ a → Λ.k = 2 → 1 ≤ κ →
    ∃ ζ, Λ.query.q.Realizes Λ.b (spannedLattice Λ.b) ζ ∧ ∀ L, Euclid.IsDensest Λ.n ζ L (spannedLattice Λ.b) →
      normalizedDet L < normalizedDet (spannedLattice Λ.b) →
      SolvesWithin P κ Λ.data (quasiSteps C 0 a κ) fun o : List (List (Fin Λ.r → ℤ)) × List Bool =>
        ∃ B₀ B B₂, o.1 = [B₀, B, B₂] ∧ sublattice Λ.b B = L

/-- The text after Proposition 13.5: for ranks `d ≤ lg^b n`, `P` solves Mod-GIVP in quasi-polynomial time, with the
factor of [LS15, Theorem 4.7], for every noise rate `α ≤ f/√n`. As in the proposition, `N = n d ≥ 9`. -/
@[expose] def LS15.SmallRates (P : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ (b a κ : ℕ) (Λ : ModuleLattice) (f α ε : ℝ), Λ.IsSmall b a → 9 ≤ Λ.r → 0 < α → α ≤ f / √Λ.n → 0 < ε → ε ≤ 1 / 2 →
    1 ≤ κ → SolvesWithin P κ Λ.data (quasiSteps C b a κ) (Λ.SolvesGIVP ε (gamma Λ.n Λ.k f α))

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Trace
public import QLStatement.P01.Data.Formats
public import QLStatement.P01.Slopes
public import QLStatement.P01.Text.Three.Pseudo
public import QLStatement.P01.Lemmas.Three.Dictionary

/-! TRUSTED. Lemma 15.7 of paper 1: module lattices as lattices over `𝓞_N`. Nothing is assumed. -/

public section

namespace QL.ModuleLattices

open Matrix Euclid
open scoped InnerProductSpace

variable [DegreeFacts]

/-- What Lemma 15.7 says of the lattice `M` over `𝓞_N`, `N = 2^l`, of the module lattice `(Λ, ζ)` of ring degree `n` and
rank `k`. -/
structure SameLattice {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (n k : ℕ)
    (Λ : Submodule ℤ F) {l δ : ℕ} (M : HermitianLattice (EN l) (Fin δ)) (φ : (Fin δ → EN l) →+ F) : Prop where
  group : imageZ φ M.carrierModule = Λ
  norm : ∀ x, ‖φ x‖ = √(M.metric.inner x x)
  filtration : ∀ Y s, M.IsSlopeChain Y s → IsCanonical Λ (fun i => imageZ φ (Y i).1) s
  rank : M.rank * 2 ^ l = k * n ∧ M.rank ≤ 2 * k
  /-- for rational inner products, `h` is defined over `E_N`, by `G`, and `tr(a h(x, y)) = ⟨a x, y⟩` -/
  over : IsRational Λ → ∃ G, M.metric.Over G ∧ ∀ a x y, (tr (a * x ⬝ᵥ G *ᵥ y) : ℝ) = ⟪φ (a • x), φ y⟫_ℝ

/-- Lemma 15.7, of the program `P`. It returns the encoding `U`, the vectors `θ_j y_a` in the given basis of `Λ`, and
the pseudo-basis of `U` in the basis `(y_a)`. -/
structure ModulesOverRing (P : Crypto.Prog Empty Empty) (C : ℕ) : Prop where
  lattice : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (Λ : Submodule ℤ F)
    ζ n k, IsModLat n k Λ ζ →
      (∃ (δ : ℕ) (M : HermitianLattice (EN (halfLog n)) (Fin δ)), ∃ φ, IsLatticeOver n Λ ζ M φ) ∧
      ∀ l δ (M : HermitianLattice (EN l) (Fin δ)) φ, IsLatticeOver n Λ ζ M φ → SameLattice n k Λ M φ
  encoding : ∃ o : ∀ Λ : ModuleLattice, ZEncoded Λ.r (Given.overRank Λ.r Λ.n) (halfLog Λ.n),
    FPByText P C ModuleLattice.data (fun Λ => Λ.query.q.overText Λ.n) o ∧
    ∀ Λ ζ, (∀ x, ζ (rationalPoint Λ.b x) = rationalPoint Λ.b (Λ.Z *ᵥ x)) → ∃ φ,
      (∀ x, φ x = rationalPoint Λ.b ((o Λ).2.1.fromE ((o Λ).2.2 *ᵥ x))) ∧
        IsLatticeOver Λ.n (spannedLattice Λ.b) ζ (o Λ).1.lat φ

end QL.ModuleLattices

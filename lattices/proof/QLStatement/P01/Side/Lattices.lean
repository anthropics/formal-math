/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Given
public import QLStatement.Base.Number.Extension
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import QLStatement.Base.Machine.Bits
public import QLStatement.P01.Lemmas.Three.Forms
public import QLStatement.Base.Tie.Gauss.Oracle
public import QLStatement.P01.Data.Integral

/-! TRUSTED; no machine here. Lemma 9.6 and claims in the running text of Sections 9.2 and 10 of paper 1. Nothing is
assumed. -/

public section

namespace QL.ModuleLattices

open Euclid

/-- The text after Definition 9.3, on modules in `K^l`, `n = 2^a`. A finitely generated `R`-module is a finitely
generated group that `ζ` maps into itself. -/
structure CoefficientClaims (a l : ℕ) : Prop where
  modules : ∀ M : Submodule ℤ (Fin l → Negacyclic ℚ (2 ^ a)), M.FG → (∀ z ∈ M, Negacyclic.zeta ℚ (2 ^ a) • z ∈ M) →
    ∃ Λ k, IsModLat (2 ^ a) k Λ (zetaVec (Fin l) _) ∧ IsRational Λ ∧
      ∀ x, x ∈ Λ ↔ ∃ z ∈ M, ∀ p, x p = ((z p.1).coefficients p.2 : ℚ)
  norm : ∀ z : Fin l → Negacyclic ℚ (2 ^ a), √(∑ p : Fin l × Fin _, (((z p.1).coefficients p.2 : ℚ) : ℝ) ^ 2) =
    ((2 ^ a : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * √(∑ i, ∑ᶠ σ : Negacyclic ℚ (2 ^ a) →+* ℂ, ‖σ (z i)‖ ^ 2)

/-- `X` is the ring of integers of `E` with the norm induced by the canonical embedding `φ`. -/
structure IsCanonicalRing (E : Type) [Field E] [NumberField E] (φ : E →+ EuclideanSpace ℂ (Place E ℂ × Unit))
    (X : Submodule ℤ (EuclideanSpace ℂ (Place E ℂ × Unit))) : Prop where
  norm : ∀ x, ‖φ x‖ ^ 2 = ∑ σ : E →+* ℂ, ‖σ x‖ ^ 2
  mem : ∀ y, y ∈ X ↔ ∃ x, IsIntegral ℤ x ∧ φ x = y

open Matrix IntLat in
/-- Lemma 9.6 (a), (b) in the words of Corollary 1.5; part (c) is `IntLat.RunsInstance` with `IntLat.HypSampler`. An
element `y` of `L^∨` is given by the integers `y(e_i)`. -/
structure InstanceLaws (I : SamplingInstance) (Sg : Matrix (Fin I.D) (Fin I.D) ℚ) (c' : Fin I.D → ℚ) : Prop where
  operator : ∀ x y, x ⬝ᵥ I.S *ᵥ y = (ratM I.b).bilin (Sg *ᵥ x) y
  point : ∀ x, I.c ⬝ᵥ x = (ratM I.b).bilin c' x
  wide : IsWide I.b Sg I.eps
  /-- `ofDual b n` is the `y` with `b(y, e_i) = n_i`, the only one in `L_ℝ` -/
  dual : ∀ (n : Fin I.D → ℤ) (y : Fin I.D → ℝ), (∀ i, ∑ j, y j * I.b j i = n i) ↔
    y = fun j => (Pair.ofDual I.b n j : ℝ)
  gauss : ∀ A, gaussProb I.b Sg c' A = I.law.prob A

end QL.ModuleLattices

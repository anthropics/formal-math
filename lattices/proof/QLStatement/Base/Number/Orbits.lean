/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix

/-! TRUSTED. No machine here. Orbits of compact groups that act irreducibly (paper 1, Lemma 17.2 (a)). -/

public section

namespace QL

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `X` is an irreducible representation of `G`, through the continuous family of matrices `ρ`. -/
structure IsIrred {G : Type} [Group G] [TopologicalSpace G] (ρ : G →* Matrix ι ι ℂ) (X : Submodule ℂ (ι → ℂ)) :
    Prop where
  continuous : Continuous ρ
  invariant : ∀ γ, ∀ x ∈ X, ρ γ *ᵥ x ∈ X
  ne_bot : X ≠ ⊥
  irred : ∀ W ≤ X, (∀ γ, ∀ x ∈ W, ρ γ *ᵥ x ∈ W) → W = ⊥ ∨ W = X

/-- `P` is an orbit of a compact group that acts irreducibly on `ι → ℂ` and preserves the Hermitian form `T(x, ȳ)`
(Lemma 17.2 (a)). -/
@[expose] def IsOrbit (T : Matrix ι ι ℝ) (P : Set (ι → ℂ)) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G)
    (ρ : G →* Matrix ι ι ℂ), IsIrred ρ ⊤ ∧ (∀ γ, (ρ γ)ᴴ * T.map (↑) * ρ γ = T.map (↑)) ∧
    ∃ p, P = Set.range fun γ => ρ γ *ᵥ p

end QL

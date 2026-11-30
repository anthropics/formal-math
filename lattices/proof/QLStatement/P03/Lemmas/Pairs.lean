/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Gauss.Operator
public import QLStatement.Base.Lattice.Notions
public import QLStatement.P02.Lemmas.Three.Overlattice
public import QLStatement.P03.Lemmas.Notions

/-! TRUSTED; no machine here. Paper 3, Lemma 16.2: pairs from challenges. The space `F` is the span `V` of `X`.
Distributions that depend on a random point are composed with `Measure.bind`. -/

public section

namespace QL.P03

open P02 Euclid MeasureTheory Real
open scoped InnerProductSpace

/-- `μ` and `ν` are within max-log distance `ε` (before Lemma 16.2). -/
@[expose] def MaxLog {α : Type} [MeasurableSpace α] (μ ν : Measure α) (ε : ℝ) : Prop :=
  ∃ (κ : Measure α) (f g : α → ℝ), Measurable f ∧ Measurable g ∧ (∀ x, 0 < f x) ∧ (∀ x, 0 < g x) ∧
    μ = κ.withDensity (fun x => .ofReal (f x)) ∧ ν = κ.withDensity (fun x => .ofReal (g x)) ∧
    ∀ x, |log (f x) - log (g x)| ≤ ε

/-- `ϵ₂ = ln ((1 + ε₁) / (1 - ε₁))` -/
@[expose] noncomputable def eps₂ (ε₁ : ℝ) : ℝ := log ((1 + ε₁) / (1 - ε₁))

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Submodule ℤ F} {k q : ℕ}

/-- The map `K v = (v, 0)`. -/
@[expose] noncomputable def mapK (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : F →ₗ[ℝ] Ext F :=
  (WithLp.linearEquiv 2 ℝ (F × ℝ)).symm.toLinearMap ∘ₗ LinearMap.inl ℝ F ℝ

/-- The map `J v = (v, -⟨ū, v⟩)`. -/
@[expose] noncomputable def mapJ (ub : F) : F →ₗ[ℝ] Ext F :=
  (WithLp.linearEquiv 2 ℝ (F × ℝ)).symm.toLinearMap ∘ₗ LinearMap.id.prod (-innerₗ F ub)

/-- `Σ' = Id - K Kᵀ / 2 - J Jᵀ / 4` -/
@[expose] noncomputable def sigma' [FiniteDimensional ℝ F] (ub : F) : Ext F →ₗ[ℝ] Ext F :=
  LinearMap.id - (1 / 2 : ℝ) • (mapK F ∘ₗ LinearMap.adjoint (mapK F)) -
    (1 / 4 : ℝ) • (mapJ ub ∘ₗ LinearMap.adjoint (mapJ ub))

/-- The law of `z = σ z̄`, where `z̄` is drawn from the discrete Gaussian of width `1/√2` on `σ⁻¹ Y` with center
`c = G_V`. -/
@[expose] noncomputable def barLaw (Y : Submodule ℤ F) (σ : ℝ) (c : F) : PMF Y := latticeGaussian Y (σ / √2) (σ • c)

section
variable (O : Over X k q) (σ χ : ℝ)

/-- The standing hypotheses of Section 16.2 and of Lemma 16.2. -/
structure Smooth (ε₁ : ℝ) : Prop where
  spans : IsFullRankLattice X
  σ_pos : 0 < σ
  χ_pos : 0 < χ
  ε_pos : 0 < ε₁
  ε_lt : ε₁ < 1
  eta_le : √2 * smoothingParameter ε₁ O.Y ≤ σ

/-- The distribution of `Pair_x(G)`. -/
@[expose] noncomputable def pairAt (x : F) (G : Ext F) : Measure (P02.Pair O.k' q) :=
  ((barLaw O.Y σ G.fst).map fun z => O.pair x z (χ * G.snd)).toMeasure

/-- The distribution of `Pair_x(G)` for the challenge `P` in Lemma 16.2 (a). -/
@[expose] noncomputable def chEmb (x : F) (P : Ext F) : Measure (P02.Pair O.k' q) :=
  (gaussianMeasure ℝ (1 / √2)).bind fun r => pairAt O σ χ x (P + WithLp.toLp 2 (0, r))

/-- The distribution of `Pair_u(G)` for the challenge `c` in Lemma 16.2 (b). -/
@[expose] noncomputable def chTorus [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (ub c : F) :
    Measure (Pair O.k' q) :=
  (normal (sigma' ub).toContinuousLinearMap).bind fun P' => pairAt O σ χ ((χ / σ) • ub) (σ⁻¹ • mapJ ub c + P')

end

end QL.P03

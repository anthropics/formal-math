/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Basic

/-! TRUSTED; no machine here. Paper 2, Section 20.2: second moments for an invariant function. -/

public section

namespace QL.P02

open Euclid Real MeasureTheory
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] {m : ℕ}

/-- P02 Definition 5.1; P03 Definition 1.7: the distribution `D_G`. -/
@[expose] def IsGaussPoint (G : AddSubgroup E) (ν : Measure E) : Prop :=
  IsProbabilityMeasure ν ∧ ∃ m : Measure G, m.IsAddHaarMeasure ∧
    ν = (m.map (↑)).withDensity fun x => ENNReal.ofReal (gaussianWeight 1 x)

/-- The hypotheses of Definition 20.4, but for `F > 0`. -/
structure InvAccept (G : AddSubgroup E) (Λ : Submodule ℤ E) (ν : Measure E) (Φ : (Fin m → E) → ℝ) : Prop where
  closed : IsClosed (G : Set E)
  isLat : IsDiscreteLattice Λ
  le : Λ.toAddSubgroup ≤ G
  gauss : IsGaussPoint G ν
  meas : Measurable Φ
  mem : ∀ g, Φ g ∈ Set.Icc (0 : ℝ) 1
  inv : ∀ g y : Fin m → E, (∀ i, g i ∈ G) → (∀ i, y i ∈ Λ) → Φ (g + y) = Φ g

/-- P02 Definition 20.4: the second-moment difference of `Φ`, where `ν` is the distribution of a Gaussian sample. -/
@[expose] noncomputable def response [InnerProductSpace ℝ E] (ν : Measure E) (Φ : (Fin m → E) → ℝ) (w : E) : E :=
  (2 * π) • ((∫ g, Φ g ∂Measure.pi fun _ => ν)⁻¹ • ∫ g, Φ g • ∑ i, ⟪g i, w⟫_ℝ • g i ∂(Measure.pi fun _ => ν) -
    ∫ g : Fin m → E, ∑ i, ⟪g i, w⟫_ℝ • g i ∂Measure.pi fun _ => ν)

end QL.P02

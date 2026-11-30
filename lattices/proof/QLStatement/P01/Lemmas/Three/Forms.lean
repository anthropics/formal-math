/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Slopes
public import QLStatement.P01.Lemmas.Three.Dictionary
public import QLStatement.P01.Three.Forms

/-! TRUSTED. Section 15 of paper 1: determinants of lattices over `𝓞_N`. Nothing is assumed. -/

public section

namespace QL

open Matrix NumberField Real

namespace HermitianLattice

variable [DegreeFacts] {k r : ℕ} (M : HermitianLattice (EN k) (Fin r))

/-- Lemma 15.5. -/
structure Determinants : Prop where
  /-- (a) and (15.1); `φ` is an isometry for the Euclidean norm, which makes `M` a Euclidean lattice of rank `rk M · N`
  (Definition 15.4) -/
  covol : ∃ φ : (Fin r → EN k) →+ EuclideanSpace ℝ (Place (EN k) × Fin r),
    (∀ x, ‖φ x‖ = √(mean fun v => M.metric.squaredNormAt v x)) ∧
      Euclid.IsDiscreteLattice (imageZ φ M.carrierModule) ∧ latticeRank (imageZ φ M.carrierModule) =
        M.rank * 2 ^ k ∧
      Euclid.covolume (imageZ φ M.carrierModule) = 2 ^ (M.rank * ((2 : ℝ) ^ k - 1) / 2) * exp (-(2 ^ k * M.deg)) ∧
      Euclid.normalizedDet (imageZ φ M.carrierModule) = cDict k * exp (-M.slopeOfLattice) ∧ 1 ≤ cDict k ∧ cDict k < √2
  /-- (b) -/
  line : ∀ x ∈ M.carrierModule,
    x ≠ 0 → -(mean fun v => log √(M.metric.squaredNormAt v x)) ≤ M.metric.degree (M.intersection (.span _ {x})) ∧
    (mean fun v => log √(M.metric.squaredNormAt v x)) ≤ log √(mean fun v => M.metric.squaredNormAt v x)

end HermitianLattice

end QL

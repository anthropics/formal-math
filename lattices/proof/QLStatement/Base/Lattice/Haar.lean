/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Notions
public import QLStatement.Base.Math.RealMatrix

/-! TRUSTED; no machine here. Haar-random lattices of a given determinant in a Euclidean space, and lattices that are
Haar-random up to scaling. A function of a lattice is measurable if it is so as a function of a basis. -/

public section

namespace QL.Haar

open MeasureTheory Module Euclid
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

/-- The lattice `B ℤ^k` of a point `B SL_k(ℤ)`. -/
@[expose] noncomputable def lattice (x : LatticeSpace k) : Submodule ℤ (EuclideanSpace ℝ (Fin k)) :=
  latM x.out.1

/-- The measures `μ_k`, `k ≥ 1`. -/
@[expose] def Family (μ : ∀ k, Measure (LatticeSpace k)) : Prop := ∀ k, 1 ≤ k → IsHaarRandom (μ k)

/-- The lattice `v^(1/k) ι(Z)`. -/
@[expose] noncomputable def place (ι : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E) (v : ℝ) (x : LatticeSpace k) :
    Submodule ℤ E :=
  linearImage (v ^ (k : ℝ)⁻¹ • ι.toLinearMap) (lattice x)

/-- A linear isometry from `ℝ^k` onto `W`. -/
@[expose] noncomputable def frame (W : Submodule ℝ E) : EuclideanSpace ℝ (Fin (finrank ℝ W)) →ₗᵢ[ℝ] E :=
  W.subtypeₗᵢ.comp (stdOrthonormalBasis ℝ W).repr.symm.toLinearIsometry

/-- P02 Definition 13.3; P03 Definition 4.2: `∫ F dμ_(W,v)`. For measurable `F` (`LatMeas`). -/
@[expose]
noncomputable def mean (μ : ∀ k, Measure (LatticeSpace k)) (W : Submodule ℝ E) (v : ℝ) (F : Submodule ℤ E → ℝ≥0∞) :
    ℝ≥0∞ :=
  ∫⁻ x, F (place (frame W) v x) ∂μ _

/-- `F` is a measurable function of a point and a lattice. -/
@[expose] def LatMeas [MeasurableSpace E] {α : Type} [MeasurableSpace α] (F : α → Submodule ℤ E → ℝ≥0∞) : Prop :=
  ∀ r, Measurable fun p : α × {b : Fin r → E // LinearIndependent ℝ b} => F p.1 (spannedLattice p.2.1)

variable {Ω : Type} [MeasurableSpace Ω]

/-- P02 Definition 13.3; P03 Definition 4.2. The random lattice `Y` in `E` is Haar-random up to scaling: its determinant
`v` and its shape `x ∼ μ_k` are independent. -/
@[expose] def UpToScaling (P : Measure Ω) (Y : Ω → Submodule ℤ E) : Prop :=
  ∃ (μ : Measure (LatticeSpace (finrank ℝ E))) (ι : EuclideanSpace ℝ (Fin (finrank ℝ E)) →ₗᵢ[ℝ] E) (v : Ω → ℝ)
    (x : Ω → LatticeSpace (finrank ℝ E)), IsHaarRandom μ ∧ Measurable v ∧ Measurable x ∧
      (∀ ω, 0 < v ω ∧ Y ω = place ι (v ω) (x ω)) ∧ P.map (fun ω => (v ω, x ω)) = (P.map v).prod μ

end QL.Haar

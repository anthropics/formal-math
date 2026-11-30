/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Operator.Dictionary
import QL.Analysis.Operator.Definite
import QL.Analysis.Matrix.Functions
import QL.LinAlg.Positive.Interlacing

/-! # Orthonormal bases of eigenvectors; the spectral theorem -/

public section

namespace QL.Operator

open Module InnerProductSpace Euclid

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A B X : Op V} {c : ℝ}

variable {ι : Type} [Fintype ι] {b : OrthonormalBasis ι ℝ V} {d e : ι → ℝ}

/-- The vectors `b i` are eigenvectors of `A`, for the eigenvalues `d i`. -/
@[expose] def IsEigenbasis (A : Op V) (b : OrthonormalBasis ι ℝ V) (d : ι → ℝ) : Prop := ∀ i, A (b i) = d i • b i

namespace IsEigenbasis

theorem smul_one (b : OrthonormalBasis ι ℝ V) (c : ℝ) : IsEigenbasis (c • 1) b fun _ => c := fun _ => rfl

variable (h : IsEigenbasis A b d)
include h

variable [FiniteDimensional ℝ V]

/-- The eigenvectors are the columns of an orthogonal matrix. -/
theorem spectral [DecidableEq ι] (o : OrthonormalBasis ι ℝ V) :
    Spectral (matOf o A) (o.toBasis.toMatrix b) d :=
  (IsFrame.of_left (o.toMatrix_orthonormalBasis_conjTranspose_mul_self b)).spectral_iff.2 fun i =>
    (LinearMap.toMatrix_mulVec_repr o.toBasis o.toBasis A.toLinearMap (b i)).trans
      (congrArg _ ((congrArg _ (h i)).trans (map_smul ..)))

open Classical

theorem le_iff (h' : IsEigenbasis B b e) : A ≤ B ↔ ∀ i, d i ≤ e i :=
  (matOf_le_iff b).symm.trans ((h.spectral b).le_iff (h'.spectral b))

theorem le_smul_one_iff : A ≤ c • (1 : Op V) ↔ ∀ i, d i ≤ c := h.le_iff (smul_one b c)

theorem norm_le_iff (hc : 0 ≤ c) : ‖A‖ ≤ c ↔ ∀ i, |d i| ≤ c := norm_matOf b A ▸ (h.spectral b).norm_le_iff hc

end IsEigenbasis

/-! ## The spectral theorem -/

variable [FiniteDimensional ℝ V]

open Classical in
/-- The eigenvalues `λ₁ ≥ … ≥ λₙ` of a symmetric operator, numbered from 0. -/
@[expose] noncomputable def eig (X : Op V) (i : Fin (finrank ℝ V)) : ℝ :=
  if h : X.IsSymmetric then h.eigenvalues rfl i else 0

/-- The spectral theorem. -/
theorem isEigenbasis_eig (hX : X.IsSymmetric) : IsEigenbasis X (hX.eigenvectorBasis rfl) (eig X) := fun i => by
  rw [eig, dite_eq_left hX]
  exact hX.apply_eigenvectorBasis rfl i

end QL.Operator

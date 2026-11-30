/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Operator
public import QLStatement.Base.Lattice.Basic
public import QLStatement.Base.Lattice.Columns
public import QLStatement.Base.Math.Measure
public import QLStatement.Base.Tasks.Linear
public import PaperDetails.Common.Tensors

/-! TRUSTED. Notions that lemmas on lattices and Gaussians name: tensor products, lattices of columns. -/

public section

namespace QL

open MeasureTheory
open scoped RealInnerProductSpace

variable {F G H : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Euclid

/-- The bilinear map `t` multiplies inner products, as `⊗` does. -/
@[expose] def IsTensor (t : F →ₗ[ℝ] G →ₗ[ℝ] H) : Prop := ∀ x y x' y', ⟪t x y, t x' y'⟫ = ⟪x, x'⟫ * ⟪y, y'⟫

/-- `v ⊗ x = v xᵀ` -/
@[expose] noncomputable def tmul {ι : Type} : F →ₗ[ℝ] EuclideanSpace ℝ ι →ₗ[ℝ] Tens F ι :=
  .mk₂ ℝ (fun v x => WithLp.toLp 2 fun i => x i • v) (fun _ _ _ => by ext; simp)
    (fun c _ _ => PiLp.ext fun _ => smul_comm _ c _)
    (fun _ _ _ => by ext; simp [add_smul]) fun _ _ _ => by ext; simp [mul_smul]

/-- The lattice `Λ ⊗ Π` of papers 2 and 3. -/
noncomputable abbrev latTensor {ι : Type} (Λ : Submodule ℤ F) (P : Submodule ℤ (EuclideanSpace ℝ ι)) :
    Submodule ℤ (Tens F ι) :=
  tensorBy tmul Λ P

/-- The lattice `A ℤ^k`. -/
@[expose] noncomputable def latM {m k : Type} [Fintype m] (A : Matrix m k ℝ) : Submodule ℤ (EuclideanSpace ℝ m) :=
  spannedLattice fun j => WithLp.toLp 2 (A.col j)

/-- The sublattice `H ℤ^n` of `ℤ^n`. -/
noncomputable abbrev latI {m k : Type} [Fintype m] (H : Matrix m k ℤ) : Submodule ℤ (EuclideanSpace ℝ m) :=
  latM (realM H)

end Euclid

end QL

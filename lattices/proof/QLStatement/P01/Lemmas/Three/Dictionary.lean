/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.RealSubfield
public import QLStatement.Base.Number.Modules

/-! TRUSTED. No machine here. The lattice over `𝓞_N` of a module lattice (paper 1, Definition 15.6). -/

public section

namespace QL

open scoped InnerProductSpace

variable {k : ℕ} {ι : Type} [Fintype ι] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The number `c_N = 2^((1 - 1/N) / 2)` of (15.1). -/
@[expose] noncomputable def cDict (k : ℕ) : ℝ := 2 ^ ((1 - 1 / (2 : ℝ) ^ k) / 2)

/-- `M` is the lattice over `𝓞_N` of the module lattice `(Λ, ζ)` of ring degree `n`, in the coordinates `φ` (Definition
15.6). The last field says that the metric is `N ⟨·,·⟩` on the eigenspaces of `ζ + ζ⁻¹`: the Euclidean norm determines
the metric. -/
structure IsLatticeOver (n : ℕ) (Λ : Submodule ℤ F) (ζ : F ≃ₗᵢ[ℝ] F) (M : HermitianLattice (EN k) ι)
    (φ : (ι → EN k) →+ F) : Prop where
  level : k = halfLog n
  full : M.Full
  map_eq : M.carrierModule.toAddSubgroup.map φ = Λ.toAddSubgroup
  theta_smul : 2 ≤ n → ∀ x, φ (theta k 1 • x) = ζ (φ x) + ζ.symm (φ x)
  inner_eq : ∀ x y, ⟪φ x, φ y⟫_ℝ = M.metric.inner x y

end QL

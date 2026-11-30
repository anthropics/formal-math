/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Coordinates

/-! TRUSTED; no machine here. The lattice that a Gram matrix and the matrix of `ζ` describe (paper 1, after Definition
9.3). -/

public section

namespace QL

open Matrix

variable {r : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

namespace Given

/-- `(Λ, ζ)` is given by `q` in the basis `b`. -/
structure Realizes (q : Given r) (b : Fin r → F) (Λ : Submodule ℤ F) (ζ : F ≃ₗᵢ[ℝ] F) : Prop extends IsGram q.G b where
  lat_eq : latOf b ⊤ = Λ
  zeta : ∀ x, rationalPoint b (q.Z *ᵥ x) = ζ (rationalPoint b x)

end Given

end QL

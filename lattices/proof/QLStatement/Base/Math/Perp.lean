/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! TRUSTED; no machine here. The complement of a submodule of `R^ι` for the dot product. -/

public section

/-- `S^⊥` -/
@[expose] def Submodule.perp {R ι : Type*} [CommRing R] [Fintype ι] (S : Submodule R (ι → R)) : Submodule R (ι → R) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin R R) S

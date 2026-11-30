/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Paper 1: the input of Lemma A.1 -/

@[expose] public section

namespace QL

/-- The input of Lemma A.1: the Gram matrix `G` of a basis of a lattice and a full-rank set, whose coordinates in this
basis are the rows of `V`. -/
structure FullRank : Type where
  n : ℕ
  G : Matrix (Fin n) (Fin n) ℚ
  V : Matrix (Fin n) (Fin n) ℤ
  pos : G.PosDef
  full : V.det ≠ 0

end QL

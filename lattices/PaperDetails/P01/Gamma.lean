/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs

/-! # Paper 1: the group `Γ` that acts on the class state -/

@[expose] public section

namespace QL.Sieve

/-- Definition 2.4: the elements of the group `Γ`, matrices modulo `2^k`, `k = κ - 1`. The product is
`x + y + 2 x G y`. -/
@[ext] structure Gamma {r : ℕ} (G : Matrix (Fin r) (Fin r) ℤ) (k : ℕ) : Type where
  /-- the matrix -/
  mat : Matrix (Fin r) (Fin r) (ZMod (2 ^ k))
deriving @[expose] DecidableEq

end QL.Sieve

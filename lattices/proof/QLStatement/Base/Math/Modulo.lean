/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Data.ZMod.ValMinAbs

/-! TRUSTED; no machine here. Vectors of residues as bit strings. -/

public section

namespace QL

variable {n N : ℕ}

/-- A vector of residues as a bit string, `w` binary digits for each entry, the lowest first. -/
@[expose] def vecBits (w : ℕ) (y : Fin n → ZMod N) : Fin (n * w) → Bool := fun i => (y i.divNat).val.testBit i.modNat

/-- The `n` integers in `[0, 2^w)` that a bit string spells, reduced modulo `N`. -/
@[expose] def vecOfBits (n w N : ℕ) (x : Fin (n * w) → Bool) : Fin n → ZMod N :=
  fun i => (Nat.ofBits fun t : Fin w => x (finProdFinEquiv (i, t)) : ℕ)

end QL

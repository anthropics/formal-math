/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Mathlib.Data.List.FinRange
public import Mathlib.LinearAlgebra.Matrix.Defs
public import PaperDetails.Common.Strings

/-! TRUSTED; no machine here. Integers and rows of integers as strings of bits. -/

public section

namespace QL.MLWE

/-- The lowest `64 κ` bits of an integer in two's complement. -/
@[expose] def intBits (κ : ℕ) (z : ℤ) : List Bool :=
  (List.range (64 * κ)).map (z % 2 ^ (64 * κ)).toNat.testBit

/-- The bits of a list of rows. -/
@[expose] def rowsBits {c : ℕ} (κ : ℕ) (rows : List (Fin c → ℤ)) : List Bool :=
  rows.flatMap fun v => (List.finRange c).flatMap fun j => intBits κ (v j)

/-- The `i`-th block of `64 κ` bits, in two's complement. -/
@[expose] def intAt (κ : ℕ) (l : List Bool) (i : ℕ) : ℤ :=
  (natOfBits ((l.drop (64 * κ * i)).take (64 * κ)) : ℤ).bmod (2 ^ (64 * κ))

/-- The `r × c` matrix whose entries begin at block `o`. -/
@[expose] def matAt (κ : ℕ) (l : List Bool) (o r c : ℕ) : Matrix (Fin r) (Fin c) ℤ :=
  .of fun i j => intAt κ l (o + (c * i + j))

end QL.MLWE

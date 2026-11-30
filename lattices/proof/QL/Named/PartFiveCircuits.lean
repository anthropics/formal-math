/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Sampler
import QL.Named.Gates
import QL.Named.Library.Errors
import QL.P01.Eight.End

/-! # Paper 1, Part 5: the circuits, which the named programs share -/

namespace QL.Lagrange

/-- The program for the algorithm of [PT18], with the exponents of its words and of its expected time. -/
def squareFinder : Tape.Source × ℕ × ℕ from exists_program

/-- Proof of Proposition 39.3. -/
instance program : Program where
  prog := squareFinder.1.oracle
  e := squareFinder.2.1
  C := squareFinder.2.2
  runs := by named exists_program

end QL.Lagrange

namespace QL.Sharp

extract exists_circuits

/-- The codes that construct and execute the circuits, with their bounds. `shareCommon'` is the identity; compiled code
stores equal subtrees once, so that each program that holds these codes is measured quickly. -/
def circuits :=
  let F := Lagrange.squareFinder
  ShareCommon.shareCommon' (exists_circuits.xdata F.2.1 F.2.2 F.1.width F.1.code)

/-- AUXILIARY, for the end theorems of Part 5. -/
theorem circuits_spec : ∃ 𝒞, Circuits.Good.By 𝒞 circuits := exists_circuits.xby _ _ _ _ rfl rfl rfl

end QL.Sharp

#named

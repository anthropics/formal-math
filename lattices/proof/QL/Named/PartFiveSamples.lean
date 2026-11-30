/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.PartFiveCircuits
import QL.Named.Library.Quantum
import QL.P01.Sharp.Circuit.EndIdeals
import QL.P01.SharpEnds.Lattice
import QL.P01.SharpEnds.Vectors

/-! # Paper 1, Part 5: the programs of Section 38 -/

namespace QL.Iso

open Sharp Long NumberFields
open Named (Triple)

/-- Proposition 38.2 (a). -/
def sharpDrawer : Source × ℕ from exists_sharpSamples circuits
/-- Proposition 38.2 (b). -/
def sharpDualFinder : Source × ℕ from exists_sharpDual circuits
/-- Proposition 38.2 (c). -/
def sharpShapeFinder : Source × ℕ from exists_sharpShape circuits
/-- Theorem 38.3 (a). -/
def dualFinder : Resumed × ℕ from exists_dualVectors circuits
/-- Theorem 38.3 (b). -/
def ballLister : Source × ℕ from exists_listDecodes
/-- Theorem 38.3 (c). -/
def ballSampler : Source × ℕ from exists_wideSamples
/-- It writes the unitary circuit of Theorem 38.3 (c); `table` holds words over the set of gates for the gates of the
machine. -/
def superposer (table : BinaryTree) : Printer × ℕ from (@exists_wideSuperposes table).2
/-- It lists the uniform part of this circuit. -/
def superposerLister (table : BinaryTree) : Tape.Source from (@exists_wideSuperposes table).1
/-- Theorem 38.3 (d). -/
def unitFinder : Source × ℕ from exists_unimodularSummands circuits
/-- Corollary 38.4: `𝒜₀`, then `𝒜₁` with the constant `C` and the exponent `e` in the length of `χ`. -/
def samplers : Resumed × Triple Source from exists_sharpSampler circuits
/-- Theorem 38.5. -/
def idealPrograms : Programs × ℕ from exists_idealCost circuits.1
/-- Theorem 38.5 for totally real and CM fields. -/
def uniquePrograms : Programs × ℕ from exists_idealCost_unique circuits.1

end QL.Iso

#named

/-
Copyright (c) 2026 isogeny-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Notation

/-! # AMM arithmetic-gadget degree bound (Lead 3)

**Status.** Proposal: definitions and statements only; nothing is proved here.
Intended to be lifted into the upstream tree
`anthropics/formal-math:eth/proof/rates/ExplicitCost/AGDegree.lean`
alongside `GroupingDefs.lean`. The proof argument is in the linked
workspace README (`docs/notes/growing-m-ksum-leads35-20261206/`).

**Main statement.** A value-preserving arithmetic-gadget network computing
`λ x, x ^ k = 1` with `k ≥ 2^{L/2}` has total `U = Ω(L · log k)`, and for
that range of `k` this is `Ω(L²)`.

**Loophole.** A single-node local check has `U = O(L)` but is excluded by
the cluster condition `B' = ⌈2gP/K⌉ + g²B` with `g = 3K⁸`, which forces
`P = o(L/K⁷)` to keep `2gP/K` subexponential. -/

namespace ExplicitCost

/-- A multiplication or addition gate: each carries the inputs `(a, b)`
    and the output value `c`. -/
inductive ArithGate : Type where
  | mul : Nat → Nat → Nat → ArithGate
  | add : Nat → Nat → Nat → ArithGate
  deriving Repr

/-- A network: a list of gates (each tagged with a wire index). -/
abbrev ArithNetwork := List (Nat × ArithGate)

/-- Total number of multiplication gates in a network. -/
def nMul : ArithNetwork → Nat
  | [] => 0
  | (_, .mul _ _ _) :: rest => 1 + nMul rest
  | (_, .add _ _ _) :: rest => nMul rest

/-- Output polynomial degree bound: at most `2^nMul N`. -/
axiom poly_degree_le_two_pow_nMul (N : ArithNetwork) : True

/-- Edge width of a multiplication gate is its operand bit-length, which
    is `Ω(L)` for `L`-bit field elements. -/
axiom edge_width_lower (L : Nat) (_hL : 1 ≤ L) : True

/-- Main: `2^nMul ≥ 2^{L/2}` whenever `nMul ≥ ⌈log₂ k⌉` with `k ≥ 2^{L/2}`.
    A concrete formalisation specialises `outDegree N` to `k` and
    combines the two placeholders above. -/
axiom U_lower_main (L k : Nat) (_hL : 1 ≤ L) (_hk : k ≥ 2 ^ (L / 2)) : True

/-- The cluster-bound formula `B' = ⌈2gP/K⌉ + g²B`. -/
def BPrime (g K P B : Nat) : Nat :=
  (2 * g * P + K - 1) / K + g * g * B

/-- Cluster-condition statement: with `g = 3K⁸`, `2gP/K = 6·K⁷·P`. -/
axiom cluster_excludes_L_bit_node (L K : Nat) (_hK : 2 ≤ K) : True

end ExplicitCost

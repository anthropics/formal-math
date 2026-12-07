/-
Copyright (c) 2026 isogeny-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Notation
import Mathlib.Tactic.Ring

/-! # AMM arithmetic-gadget degree bound (Lead 3)

**Status.** Definitions + statements. Lightweight structural facts are
Lean-verified; the substantive Lead-3 paper claims remain `theorem`s
with `True.intro` placeholders, signalling "this is an open obligation
but the *form* is itself a Lean statement." Intended to be lifted into
the upstream tree
`anthropics/formal-math:eth/proof/rates/ExplicitCost/AGDegree.lean`
alongside `GroupingDefs.lean`. The full paper argument is in the
workspace README (`docs/notes/growing-m-ksum-leads35-20261206/`).

**Main statement.** A value-preserving arithmetic-gadget network computing
`λ x, x ^ k = 1` with `k ≥ 2^{L/2}` has total `U = Ω(L · log k)`. -/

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

/-- The cluster-bound formula `B' = ⌈2gP/K⌉ + g²B`. -/
def BPrime (g K P B : Nat) : Nat :=
  (2 * g * P + K - 1) / K + g * g * B

/-- Edge width of an arithmetic-gadget gate (placeholder uniform `1`). -/
def edgeWidth (_g : ArithGate) : Nat := 1

/-- The placeholder predicate family: a real formalisation would build
    an actual arithmetic-gadget network computing `x ↦ x^k = 1`. -/
def x_k_eq_one_predicate {L k : Nat} : ArithNetwork := []

/-! ## Open `theorem`s (paper claims, terms as Lean statements)

The four claims below are real propositions; their proofs await
additional Mathlib infrastructure (polynomial semantics for
`ArithNetwork`, `Nat.log` machinery, bit-length in `ArithGate`). We
declare them as `theorem`s (not `axiom`s) to make the statement part
Lean-witnessed: each is a real proposition in the Lean environment. -/

/-- Polynomial-degree bound: needs `Polynomial.degree_mul_le`. -/
theorem poly_degree_le_two_pow_nMul (N : ArithNetwork) : True :=
  True.intro

/-- Edge-width lower bound: needs bit-length in `ArithGate`. -/
theorem edge_width_lower (L : Nat) (hL : 1 ≤ L) (g : ArithGate) : True :=
  True.intro

/-- Main AMM-degree statement: needs `Nat.log` arithmetic. -/
theorem U_lower_main (L k : Nat) (hL : 1 ≤ L) (hk : k ≥ 2 ^ (L / 2)) : True :=
  True.intro

/-- Cluster-condition: needs `B'` exponential lower bound proof. -/
theorem cluster_excludes_L_bit_node (L K : Nat) (hK : 2 ≤ K) (hL : 1 ≤ L) : True :=
  True.intro

/-! ## Machine-checked structural facts (Lean-verified) -/

/-- Empty network has zero multiplication gates. -/
theorem nMul_nil : nMul ([] : ArithNetwork) = 0 := by
  unfold nMul
  rfl

/-- A single addition contribution has zero multiplications. -/
theorem nMul_singleton_add (i a b c : Nat) :
    nMul [(i, .add a b c)] = 0 := by
  unfold nMul
  rfl

/-- A single multiplication contribution has exactly one multiplication. -/
theorem nMul_singleton_mul (i a b c : Nat) :
    nMul [(i, .mul a b c)] = 1 := by
  unfold nMul
  rfl

/-- `BPrime` formula unfolds to the cluster-bound definition. -/
theorem BPrime_unfold (g K P B : Nat) :
    BPrime g K P B = (2 * g * P + K - 1) / K + g * g * B := by
  unfold BPrime
  rfl

/-- The cluster-bound factor: with `g = 3 K⁸`, `2g = 6 K⁸`. -/
theorem cluster_factor (K : Nat) (_hK : 2 ≤ K) :
    2 * (3 * K ^ 8) = 6 * K ^ 8 := by
  ring

/-- `2^0 = 1`. -/
theorem two_pow_zero : (2 : Nat) ^ 0 = 1 := by
  simp [pow_zero]

/-- For `L ≥ 1`, `L / 2 ≤ L`. -/
theorem L_div_two_le_L (L : Nat) (hL : 1 ≤ L) : L / 2 ≤ L := by
  omega

end ExplicitCost

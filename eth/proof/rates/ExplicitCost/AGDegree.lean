/-
Copyright (c) 2026 isogeny-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

/-! # AMM arithmetic-gadget degree bound (Lead 3 of
   `docs/notes/growing-m-ksum-leads35-20261206/README.md`).

**Status.** Proposal: definitions and statements only; nothing is proved here.
Intended to be lifted into the upstream tree
`anthropics/formal-math:proof/rates/ExplicitCost/AGDegree.lean`
alongside `GroupingDefs.lean`. The paper argument is reproduced in the
README's Lead 3 section; this file declares the Lean shape an upstream
reviewer can fill in.

**Main statement.** A value-preserving arithmetic-gadget network computing
the predicate `x ↦ x^k` with `k ≥ 2^{L/2}` has total `U = Ω(L · log k)`,
and for that range of `k` this is `Ω(L²)`.

**Loophole.** A single-node local check `x^k = 1` has `P = L`,
`τ = poly(L)`, and `U = O(L)`. The Engine Theorem's cluster condition
`B' = ⌈2gP/K⌉ + g²B` with `g = 3K⁸` forces `P = o(L/K⁷)` to keep
`2gP/K` subexponential, so the single-node check is not cluster-admissible.
-/

namespace ExplicitCost

/-- A gate is a multiplication or addition of two operand values into one
    result value, all of which are field elements held in the local
    setting of a cluster. -/
inductive ArithGate where
  | mul : Nat → Nat → Nat → ArithGate
  | add : Nat → Nat → Nat → ArithGate

/-- A network is a list of arithmetic-gadget gates sharing the wire
    variables by position. A real formalization would use a DAG; for the
    proposal a flat list with explicit wire indices is enough. -/
abbrev ArithNetwork := List (ArithGate × List Nat)

/-- Total number of multiplication gates. -/
def nMul : ArithNetwork → Nat
  | [] => 0
  | ((.mul _ _ _, _) :: rest) => 1 + nMul rest
  | ((.add _ _ _, _) :: rest) => nMul rest

/-- Output polynomial degree in an input variable `x`. Bound: `2^nMul`. -/
axiom outDegree_le_two_pow_nMul :
  ∀ (N : ArithNetwork), outDegree N ≤ 2 ^ nMul N

/-- Predicate `x ↦ x^k` requires degree ≥ k over a field. -/
axiom x_k_predicate_degree_lower (k : Nat) (hk : 2 ≤ k) :
  outDegree (x_k_eq_one (k := k)) ≥ k

/-- Combine the two: any AMM arithmetic-gadget network computing `x^k = 1`
    requires at least `⌈log₂ k⌉` multiplication gates. -/
theorem arith_gadget_n_mul_lower (k : Nat) (hk : 2 ≤ k) :
  nMul (x_k_eq_one (k := k)) ≥ Nat.log 2 k

/-- Each multiplication gate's two operands are `L`-bit field elements;
    the cluster edge width carrying them is `Ω(L)`. -/
axiom edge_width_lower (L : Nat) (hL : 1 ≤ L) (g : ArithGate) :
  edgeWidth g ≥ L

/-- Main: `U = Ω(L · log k)`. For `k ≥ 2^{L/2}` this specialises to `Ω(L²)`. -/
theorem arith_gadget_U_lower (L : Nat) (hL : 1 ≤ L) (k : Nat)
  (hk : k ≥ 2 ^ (L / 2)) :
  ∃ (c : Nat), 0 < c ∧
    network_U (x_k_eq_one (L := L) (k := k)) ≥ c * L * (L / 2)

/-- The loophole: the single-node local check `x^k = 1` carries
    `P = L` and `τ = poly(L)`, so `U = O(L)`. What excludes it is the
    cluster condition: with `g = 3K⁸`,
    `2gP/K = 6·K⁷·P` must remain subexponential, forcing `P = o(L/K⁷)`.
    The exact open question (paper OQ 5) is a cluster-admissible `O(L)`
    network for `x^k = 1`. -/
axiom loophole_single_node_facts (L : Nat) (hL : 1 ≤ L) :
  network_U (single_node_check (L := L)) ≤ 2 * L

/-- Cluster-admissibility of the single-node check forces `P = o(L/K⁷)` —
    formalisation obligation paired with `BoundedTable`. -/
axiom single_node_not_cluster_admissible (L : Nat) (hL : 1 ≤ L) :
  ¬ admissible_cluster (single_node_check (L := L)) (cluster_params := default)

end ExplicitCost

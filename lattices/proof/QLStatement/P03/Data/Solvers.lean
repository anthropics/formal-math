/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Data.Sizes
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! TRUSTED. Paper 3: unitary implementations of solvers; the parameters of Theorem 21.2 and Corollary 21.3. -/

public section

namespace QL.P03

open QL.Common Real

variable {G : Type} [Gates G] [Gates.Matrices G] [Enc G]

/-- `V` is a unitary implementation of a solver for the inputs of size at most `b`. -/
@[expose]
def ImplementsSolver {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] (V : QuantumCircuit G) (A : Search I O)
    (b : ℕ) :
    Prop :=
  V.Unitary ∧ SolvesUpTo V A b

section
variable {ι : Type} [Enc ι] {I I' : ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type} [∀ i, Enc (I i)]
  [∀ i x, Enc (O i x)] [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)] (dom : ι → Prop) (P : ∀ i, Search (I i) (O i))
  (P' : ∀ i, Search (I' i) (O' i))

variable (G) in
/-- P03 Definition 21.1 for the classical program `M`, whatever its oracles answer. It takes time quasi-linear in
`φ(b) (1 + b'')`, where `φ(b) = (b + 2)^d` and `b'' = V.size` is the size of `𝒱'`. The bound for the memory adds
nothing: on the machine the memory of a run is at most its time (`Crypto.Prog.space_le_cost`). -/
@[expose] def NearLinearWith {Ω : Type} [DecidableEq Ω] (ar : Crypto.Arity Ω Empty) (M : Crypto.Prog Ω Empty) (d : ℕ) :
    Prop :=
  ∀ i b (V : QuantumCircuit G), dom i → bitSize i ≤ b → ImplementsSolver V (P' i) ((b + 2) ^ d) →
    let N : ℕ := (b + 2) ^ d * (V.size + 1) * (V.size.log2 + 2) ^ d
    TimeWithOracles ar M (i, unary b, V) N fun U : QuantumCircuit G =>
      ImplementsSolver U (P i) b ∧ U.gates.length ≤ (b + 2) ^ d * (1 + V.gates.length)

variable (G) in
/-- P03 Definition 21.1 for a deterministic program; programs with coins add nothing (`CoinsIdle`). -/
@[expose]
def NearLinearReduction (M : Crypto.Prog Empty Empty) (d : ℕ) : Prop := NearLinearWith G dom P P' .empty M d

end

/-- The parameters `(n', f')` of Theorem 21.2. -/
@[expose] def InStep (c : ℝ) (n₀ : ℕ) (i : ℕ × ℕ) : Prop := n₀ ≤ i.1 ∧ c * logb 2 i.1 ≤ i.2 ∧ i.2 ≤ (i.1 + 1) / 2

/-- The parameters `(n, f')` of Corollary 21.3. -/
@[expose] def InBetter (K c : ℝ) (n₀ : ℕ) (i : ℕ × ℕ) : Prop := n₀ ≤ i.1 ∧ c * logb 2 i.1 ≤ i.2 ∧ i.2 ≤ K * i.1

end QL.P03

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Alone
public import QLStatement.P01.Performs
public import QLStatement.P01.PartOne

/-! TRUSTED. Paper 1, proof of Corollary 9.9: when the quantum program holds qubits. -/

public section

namespace QL.ModuleLattices

open Crypto Sampler

attribute [local instance] Settings.facts Settings.apps Settings.means Settings.elimination

variable [Supplier]

/-- On every branch that occurs, `P` shows an execution of `t` in which qubits are held by the runs of the circuits
`run` and of given programs only, one run after the other. -/
@[expose] def HeldInRuns (P : Prog Empty Empty) (κ : ℕ) (input : List Crypto.Word) {α : Type} (t : Alg Supplier.S α)
    (run : ∀ q, Set (InputTrial (Supplier.S.Answer q))) (book : Book) : Prop :=
  ∃ (m : ℕ) (n : Supplier.S.Query → ℕ) (read : ∀ q, BitVec (n q) → Supplier.S.Answer q) (P' : _), Voices P' P ∧
    ∀ O (r : BitVec m) es, Occurs .empty ⊤ [κ] input P' O r es →
      ∃ o, t.Shown (orProgram (.alone run read fun _ => book.1 1)
          fun B l o => B l o ∧ ∀ e ∈ l.head?, ∃ n, e.1 = .act (.fresh 0 n))
        (annotate {es | ∃ r : BitVec m, Occurs .empty ⊤ [κ] input P' O r es} es) (some o)

/-- Proof of 9.9, last sentence, on the machine. A run belongs to a single call of the sampling oracle
(`stopFind_asks`). -/
@[expose] def HoldsInRuns [Settings] (P : Prog Empty Empty) : Prop := ∃ books : Books,
  ∀ (Λ : ModuleLattice) κ input, 1 ≤ κ → Gives κ input Λ.data →
    HeldInRuns P κ input (stopped (Λ.query.find Approx.approxN) (2 * Settings.stopping.bound Λ.query))
      Settings.stopping.run (books [κ] (enc (Λ.n, Λ.k)))

end QL.ModuleLattices

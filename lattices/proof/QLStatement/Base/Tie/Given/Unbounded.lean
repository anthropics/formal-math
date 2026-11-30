/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Applied

/-! TRUSTED. Quantum programs that are given a circuit, make rounds `j = 0, 1, 2, …` without a bound, and need not
halt. -/

public section

namespace QL

open Common Crypto

/-- The executions in `B 0, B 1, …` in turn, until one of them returns something. -/
@[expose] def Behavior.inTurn {E β : Type} (B : ℕ → Behavior E (Option β)) : Behavior E β :=
  Behavior.Rounds (fun j l o => ∃ o', B j l o' ∧ o = o'.map (·.elim (.inl (j + 1)) .inr)) 0

variable {α β G : Type} [Gates G] [Gates.Matrices G] [Enc G] [Enc α] [Enc β]

/-- The program finds `x` and `D` and is told `κ` and `|D|` as in `PolyQuantumProgram.Applies`; it is told neither `N`
nor `u`. With probability at least `p` it has halted within `N (|D| + 1)` times a polynomial in `κ`, `u` and `lg |D|`
steps, with a `good` output. Nothing is said of the other runs. -/
@[expose] def Common.PolyQuantumProgram.FindsIn (P : PolyQuantumProgram) (e : ℕ) (x : α) (D : QuantumCircuit G)
    (N u : ℕ) (good : β → Prop) (p : ℝ) : Prop :=
  ∀ κ input, Gives κ input x →
    p ≤ outputWeight P.prog [κ, D.size] (N * ((D.size + 1) * P.time κ (u + (D.size + 1).log2)))
    (input ++ listing (5 + e) (sizeWords D.size + e) D.lines) fun r : BitVec (P.width κ u) => ∃ y, good y ∧ Says r y

variable (β) in
/-- `PolyQuantumProgram.Applies` in rounds. In the round `j` the program carries out what `P₀` executes when it is given
`x` and `j`, filled up with zeros to `κ + j + 1` words (they have room: `Gives.paired`), with a table of words for this
round, errors that add up to at most `ε j` and at most `Q j` copies of `D` and of its inverse. The first output of `P₀`
that is no failure is the output, as soon as enough bits are read. This says something only if `P₀` has a behavior in
every round; a statement adds that (`Follows`). -/
@[expose] def Common.PolyQuantumProgram.AppliesInTurn (P : PolyQuantumProgram) (e : ℕ) (Z : Glue G)
    (P₀ : PolyOracleProgram) (x : α) (D : QuantumCircuit G) (Q : ℕ → ℕ) (ε : ℕ → ℝ) : Prop :=
  ∀ κ input, Gives κ input x → ∃ δ : ℕ → ℝ, 0 ≤ δ ∧ ∃ W : ∀ j, WordTable G (δ j),
    let κ' (j : ℕ) := κ + (j + 1)
    ∀ B : ∀ j, Behavior (Sight (oracleAndCoin (P₀.width (κ' j) 0))) (Option β),
      (∀ j, QL.Executes _ ⊤ [κ' j, 0] ((wordsOf (x, unary j)).rightpad (κ' j) 0) P₀.prog (B j) (m := P₀.width (κ' j) 0)
        (orFailure Says)) → ∀ w,
      QL.Executes .empty ⊤ [κ, D.size] (input ++ listing (5 + e) (sizeWords D.size + e) D.lines) P.prog
        (.inTurn fun j => ((W j).carrying Z D (Q j) (ε j) (B j)).framed) (m := w) fun r y => bitSize y < w → Says r y

end QL

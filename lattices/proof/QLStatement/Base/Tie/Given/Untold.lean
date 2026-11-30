/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Scripts
public import QLStatement.Base.Tie.Run.Untold

/-! TRUSTED. Algorithms that run or call a circuit, in time polynomial in a number `u` that they are not told. -/

public section

namespace QL.Common

open Crypto

variable {G α β γ I : Type} {O : I → Type} [Gates G] [Gates.Matrices G] [Enc α] [Enc β] [Enc γ] [Enc I] [∀ x, Enc (O x)]

/-! ## On the quantum machine -/

/-- A quantum program without oracle, and the exponent of its time. It is given the string of its input, as in
`QuantumTime`, and told the number of words of the input only. -/
structure QRunner : Type 1 where
  prog : Prog Empty Empty
  C : ℕ

namespace QRunner

variable (P : QRunner)

/-- Given `x`, in time polynomial in `u` and the length of `x`, the output is `good` with probability at least `p`. -/
@[expose] def Finds (u : ℕ) (x : α) (good : γ → Prop) (p : ℝ) : Prop :=
  QuantumTime P.prog x ((bitSize x + u + 2) ^ P.C : ℕ) good p

/-- Given `a` and an instance of `A`, the program solves `A` with probability at least `p`. -/
@[expose] def Solves (u : ℕ) (a : β) (A : Search I O) (p : ℝ) : Prop :=
  ∀ x, A.IsInstance x → P.Finds u (a, x) (A.IsSolution x) p

/-- Given `x`, the program behaves as `B`; at least one bit of output is read, so that failure is seen. -/
@[expose] def Behaves (x : α) (B : Behavior (Sight .empty) (Option γ)) : Prop :=
  ∃ m ≥ 1, QL.Executes .empty ⊤ [(wordsOf x).length] (wordsOf x) P.prog B (m := m) (orFailure Says)

/-- As `PolyQuantumProgram.FollowsOver`: the program executes a script of `A`, a call being a run of its circuit and the
gates of `C` being replaced by words. -/
@[expose] def FollowsOver (ε : ℝ) (C : QuantumCircuit G) (u : ℕ) (x : α) (A : Printed (Option γ)) : Prop :=
  ∃ s, A.spelt C (ε / 2 ^ (bitSize x + u)) C.socket s ∧
    ∃ (m : s.S.Query → ℕ) (read : ∀ q, BitVec (m q) → s.S.Answer q), P.Behaves x (s.text.Shown (.trials s.circuit read))

end QRunner

/-! ## Coherent calls -/

namespace BitwiseOracleProgram

variable (P : BitwiseOracleProgram) (u : ℝ) (x : α) (w : ℕ) (C : QuantumCircuit G) (G' : Type) [Gates G']
  [Gates.Matrices G'] [Enc G']

/-- Whatever the oracle and the coins answer, the list of the queries (the latest first) is in `E`. -/
@[expose] def Asks (E : List I → Prop) : Prop := ∀ T, P.Allows u x w T →
  ∀ 𝒪, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * w)) P.prog [(wordsOf x).length] T (wordsOf x) 𝒪 0,
    QueriesIn E r.side.base.log

/-- As `PolyOracleProgram.Coherent`: the templates over `G'` contain at most `Q` calls and have size at most `N` in all.
The time is that of `Allows`, queries and output have `w` words, and `Φ` holds of the law of the output, where the
output `none` is the failure. -/
structure Coherent (Q N : ℕ) (Φ : PMF (Option γ) → Prop) : Prop where
  runs : P.Runs u x w (C.spec G') fun μ : PMF (Option (Option γ)) => Φ (μ.map Option.join)
  asks : P.Asks u x w fun l : List (Template G') =>
    (∀ T ∈ l, T.WellFormed C.inputQubits C.outputQubits) ∧ (l.map Template.calls).sum ≤ Q ∧
      (l.map Template.size).sum ≤ N

/-- As `PolyOracleProgram.Follows`; the failure is written as the output `none`. -/
@[expose] def Follows (A : Printed (Option γ)) : Prop := ∃ s out, A C.socket s ∧
  BehavesOn (ar := oracleAndCoin (64 * w)) ⊤ P.prog x (s.text.Shown (templateDisplay G' C s.circuit out _))

end BitwiseOracleProgram

end QL.Common

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import CryptoDefs.Notions
public import Mathlib.Analysis.Matrix.PosDef

/-! Paper 3, the text after Theorem A: algorithms that make rounds until one of them has an output. -/

@[expose] public section

namespace QL.P03

open QL.Common Crypto Letter

/-- The law of the first output among the independent rounds `0, …, J - 1`, where the round `j` has the law `μ j`
(`none`: no output). -/
noncomputable def firstOutput {Y : Type} (μ : ℕ → PMF (Option Y)) : ℕ → PMF (Option Y)
  | 0 => .pure none
  | J + 1 => (firstOutput μ J).bind fun o => o.elim (μ J) fun y => .pure (some y)

variable {𝒢 : GateSet} {X Y : Type} [Enc X] [Enc Y]

/-- The quantum program is given `(x, D)`, not `J`. With probability at least `p` it has halted within `2^J (|D| + 1)`
times a polynomial in `|x|`, `J` and `log |D|` steps, with a `good` output. The other runs need not halt. -/
def StopsInLinearTime (P : Prog Empty Empty) (e J : ℕ) (x : X) (D : QuantumCircuit 𝒢.Gate) (good : Y → Prop) (p : ℝ) :
    Prop :=
  ∃ m, ∃ T ≤ 2 ^ J * (D.size + 1) * (bitSize x + J + (D.size + 1).log2 + 2) ^ e,
    p ≤ outputWeight P [(wordsOf (x, D)).length] T (wordsOf (x, D)) fun r : BitVec m => ∃ y, good y ∧ Says r y

/-- At no time has this program halted with a probability above `p`. -/
def HaltsAtMost (P : Prog Empty Empty) (x : X) (D : QuantumCircuit 𝒢.Gate) (p : ℝ) : Prop :=
  ∀ T, outputWeight P [(wordsOf (x, D)).length] T (wordsOf (x, D)) (fun _ : BitVec 0 => True) ≤ p

/-- The classical program is given `x`, neither `D` nor `J`. It sends circuits over `𝒢` with copies of `D` and of its
inverse, bit by bit, to an oracle that runs them. With probability at least `p` it has halted within
`T = (|x| + J + 2)^e` steps with a `good` output, and its circuits contain at most `Q` copies and have size at most
`2^J T` in all, a copy being one step. The other runs need not halt. -/
def StopsWithCalls (R : OracleProgram) (Q : ℝ) (e J : ℕ) (x : X) (D : QuantumCircuit 𝒢.Gate) (good : Y → Prop) (p : ℝ) :
    Prop :=
  let T := (bitSize x + J + 2) ^ e
  (D.spec 𝒢.Gate).Total ∧ ∀ K : AnswerLaw 64, AnswersByLetters K (D.spec 𝒢.Gate) →
    .ofReal p ≤ K.law.prob (m := T) R [(wordsOf x).length] T (wordsOf x) fun r => (∃ y, good y ∧ Says r.out y) ∧
      ∃ l : List (Template 𝒢.Gate), queriesMade r.side.base.log = l.map bitsOf ∧
        (∀ S ∈ l, S.WellFormed D.inputQubits D.outputQubits) ∧
        (l.map Template.calls).sum ≤ ⌊Q⌋₊ ∧ (l.map Template.size).sum ≤ 2 ^ J * T

/-- With no such oracle and at no time has this program halted with a probability above `p`. -/
def HaltsWithCallsAtMost (R : OracleProgram) (x : X) (D : QuantumCircuit 𝒢.Gate) (p : ℝ) : Prop :=
  ∀ K : AnswerLaw 64, AnswersByLetters K (D.spec 𝒢.Gate) → ∀ T,
    K.law.prob (m := 0) R [(wordsOf x).length] T (wordsOf x) ⊤ ≤ .ofReal p

/-- For every such oracle and at every time: with probability one, if the program has halted with the output `y`, the
prices `p` of the circuits that it has sent add up to at most `Q y`. Runs without an output are not bounded. -/
def SpendsByOutput (R : OracleProgram) (x : X) (D : QuantumCircuit 𝒢.Gate) (p : Template 𝒢.Gate → ℕ) (Q : Y → ℕ) :
    Prop :=
  ∀ K : AnswerLaw 64, AnswersByLetters K (D.spec 𝒢.Gate) → ∀ T,
    K.law.prob (m := T) R [(wordsOf x).length] T (wordsOf x) (fun r => ∃ y, Says r.out y ∧
      ¬∃ l : List (Template 𝒢.Gate), queriesMade r.side.base.log = l.map bitsOf ∧ (l.map p).sum ≤ Q y) = 0

end QL.P03

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P03

/-! Paper 3: the two forms of a quantum algorithm, tied by the law of the output. The program on the machine writes the
failure as the output `none`; in Part 2 the program that writes circuits is not told `u`. -/

@[expose] public section

namespace QL.P03

open QL.Common Crypto Matrix MeasureTheory Real Filter

section
variable {𝒢 : GateSet} {X : Type} [Enc X]

/-! ## Part 1: time linear in the size of the circuit -/

/-- As `FindsInTime` on the input `(x, D)`, within `N (|D| + 1)` times a polynomial in `|x|` and `log |D|` steps. The
program is not told `N`; the logarithm pays for the numbers of qubits and for the words that replace the gates of
`D`. -/
def FindsInLinearTime {Y : Type} [Enc Y] (P : Prog Empty Empty) (e N : ℕ) (x : X) (D : QuantumCircuit 𝒢.Gate)
    (good : Y → Prop) (p : ℝ) : Prop :=
  QuantumTime P (x, D) (N * (D.size + 1) * (bitSize x + (D.size + 1).log2 + 2) ^ e : ℕ) good p

/-- One quantum algorithm in two forms; `μ` is the law of its output (`none`: no output). The classical program `R`, in
time polynomial in `|x|`, is not given `D`. It has circuits over `𝒢` run that contain at most `Q` copies of `D` and of
its inverse in all and have size at most `N (|x| + 2)^e`, a copy being one step; its output has the law `μ`. On the
machine, `P` writes an output or `none`, with the law `μ` up to `2^(-|x|)`: the bound below holds for every set and for
its complement. -/
def ReturnsInLinearTime {Y : Type} [Enc Y] (P : Prog Empty Empty) (R : PolyOracleProgram) (Q e N : ℕ) (x : X)
    (D : QuantumCircuit 𝒢.Gate) (μ : PMF (Option Y)) : Prop :=
  R.Coherent 0 x D Q (N * (bitSize x + 2) ^ e) (· = μ) 𝒢.Gate ∧
    ∀ good, FindsInLinearTime P e N x D good (μ.prob {o | good o} - 2⁻¹ ^ bitSize x)

end

/-! ## Part 2 -/

/-- A classical program with a coin and an oracle that runs circuits, and the degrees of two polynomials. -/
structure CircuitWriter : Type 1 where
  prog : OracleProgram
  (timeDegree sizeDegree : ℕ)

/-- Coherent calls. The program is given `x`, neither `V` nor `u`. It writes circuits with at most `Q` copies of `V`
and of its inverse in all (templates), and an oracle, which exists, returns their outcomes. The polynomial `N` bounds
their size, where a copy, a test of its work register for `|0⟩` and an exchange of two such registers count as one
step, and the number of words (of 64 bits) of queries, answers and output. The time is polynomial in `u`, `N` and
`|x|`, and the law of the output (`none`: failure) satisfies `Φ`. -/
def CircuitWriter.Calls {𝒢 : GateSet} {X Y : Type} [Enc X] [Enc Y] (R : CircuitWriter) (u : ℕ) (x : X)
    (V : QuantumCircuit 𝒢.Gate) (Q : ℝ) (Φ : PMF (Option Y) → Prop) : Prop :=
  let N := (bitSize x + u + 2) ^ R.sizeDegree
  let told := [(wordsOf x).length]
  (V.spec 𝒢.Gate).Total ∧ ∀ T : ℕ, (u : ℝ) ^ R.timeDegree * (bitSize x + N + 2) ^ R.timeDegree ≤ T →
    HaltsWith (oracleAndCoin (64 * N)) R.prog told T (wordsOf x) ∧
    (∀ 𝒪, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * N)) R.prog told T (wordsOf x) 𝒪 0,
      QueriesIn (fun l : List (Template 𝒢.Gate) => (∀ S ∈ l, S.WellFormed V.inputQubits V.outputQubits) ∧
        (l.map Template.calls).sum ≤ ⌊Q⌋₊ ∧ (l.map Template.size).sum ≤ N) r.side.base.log) ∧
    ∀ K : AnswerLaw (64 * N), Obeys K (V.spec 𝒢.Gate) → ∃ μ : PMF (Option (Option Y)), Φ (μ.map Option.join) ∧
      ∀ y, K.law.prob (m := 64 * N) R.prog told T (wordsOf x) (Says ·.out y) = μ (some y)

/-- A quantum algorithm in two forms: `R` is not given the circuit and writes circuits with copies of it, as in the
paper; `P` is a program on the machine that is given the circuit, and `e` is the degree of its time. -/
structure TiedForms : Type 1 where
  R : CircuitWriter
  P : Prog Empty Empty
  e : ℕ

section
variable {𝒢 : GateSet} {X Y I : Type} {O : I → Type} [Enc X] [Enc Y] [Enc I] [∀ x, Enc (O x)] (A : TiedForms) (u : ℕ)

/-- On the input `(x, V)`, `P` writes an output or `none`, with the law `μ` up to `2^(-|x|)`: the bound below holds for
every set and for its complement. -/
def TiedForms.Imitates (x : X) (V : QuantumCircuit 𝒢.Gate) (μ : PMF (Option Y)) : Prop :=
  ∀ good, FindsInTime A.P A.e u (x, V) good (μ.prob {o | good o} - 2⁻¹ ^ bitSize x)

/-- With at most `Q` coherent calls to `V`, the output of `R` has the law `μ`, and `P` imitates it. -/
def TiedForms.Returns (x : X) (V : QuantumCircuit 𝒢.Gate) (Q : ℝ) (μ : PMF (Option Y)) : Prop :=
  A.R.Calls u (withWidths x V) V Q (· = μ) ∧ A.Imitates u x V μ

/-- Both forms solve `S` in rank `n` with probability `1 - 2^(-n)`. -/
def TiedForms.Solves (given : X) (V : QuantumCircuit 𝒢.Gate) (Q : ℝ) (S : Search I O) (n : ℕ) : Prop :=
  ∀ x, S.IsInstance x → ∃ μ, A.Returns u (given, x) V Q μ ∧ 1 - 2⁻¹ ^ n ≤ S.wins x μ ∧
    FindsInTime (Y := Option (O x)) A.P A.e u ((given, x), V) (∃ y ∈ ·, S.IsSolution x y) (1 - 2⁻¹ ^ n)

/-- Both forms are `1/2`-solvers for `LWE_(k,m,q,α)` for every number `p ≥ log (C m/α)` of binary digits: `W x` is the
law of the output of `R` on the samples `x`, and `P` returns `s` at least with the probability that `W' x` gives it. -/
def TiedForms.SolvesLWE (given : X) (V : QuantumCircuit 𝒢.Gate) (Q : ℝ) (C k m q : ℕ) (α : ℝ) : Prop :=
  ∀ (p : ℕ) [NeZero q], logb 2 (C * m / α) ≤ p →
  ∃ W W' : RandomFunction (Samples (ZMod q) (ZMod (2 ^ p)) m k) fun _ => Fin k → ZMod q,
    (∀ x, A.Returns u (given, x) V Q (W x) ∧
      ∀ s, FindsInTime A.P A.e u ((given, x), V) (· = some s) ((W' x).prob {some s})) ∧
    1 / 2 ≤ W.finds (uniformLaw _) (lweTorusAt m q p α) ∧ 1 / 2 ≤ W'.finds (uniformLaw _) (lweTorusAt m q p α)

end

end QL.P03

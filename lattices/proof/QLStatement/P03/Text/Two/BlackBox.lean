/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Text.Two.Unitary
public import QLStatement.Base.Model.Trim
public import QLStatement.P03.Data.Sizes

/-! TRUSTED. Paper 3, first remark after Definition 21.1: the circuits that Fact 2.2 makes of a reduction `R` that uses
the given solver only through calls. -/

public section

namespace QL.P03

open QL.Common Alg

/-- The queries are seen; the answers have size at most `bd`. -/
@[expose] def queries (bd : BinaryTree → ℕ) : Display (Ask BinaryTree fun _ => BinaryTree) BinaryTree where
  call
    | .inl _, l, _ => l = []
    | .inr q, l, y => l = [] ∧ y = none ∨ l = [q] ∧ ∀ v, y = some (some v) → leafCount v ≤ bd q
  note _ l _ := l = []

/-- `t` is the run of `R` on `x`, state by state, and its queries have size at most `s`. With the same oracle `𝒪`, which
`K` writes in words, the queries, the answers and the output of `t` are in `E` with at least the probability with which
`R` halts on the input `x` with queries, answers and output in `E`; so the joint laws are equal if `R` halts and asks
only queries. -/
@[expose] def Replicates {α : Type} [Enc α] (R : PolyOracleProgram) (x : α) (bd : BinaryTree → ℕ) (s : ℕ)
    (t : Alg (Ask BinaryTree fun _ => BinaryTree) (Option BinaryTree)) : Prop :=
  let W := R.width (wordsOf x).length 0
  R.RunAs 0 x t ∧ (∀ l y, t.Shown (queries bd) l (some y) → ∀ q ∈ l, bitSize q ≤ s) ∧
  ∀ 𝒪 : RandomFunction BinaryTree fun _ => BinaryTree, ∃ K : BitVec W → PMF (BitVec W),
    (∀ q y, IsQuery q y → K q = (𝒪 y).map (writeAns W)) ∧ ∀ E : List (BitVec W × BitVec W) → Option BinaryTree → Prop,
      (R.prob 0 (wordsOf x) (fun _ => K) fun r => QueriesIn (I := BinaryTree) ⊤ r.side.base.log ∧
        E r.side.base.log (reading (bitList r.out))).toReal ≤
      (onWords (writeAns W) t).chance (.fresh (S := Ask BinaryTree fun _ => BinaryTree) (besideBits 𝒪))
        {o | ∃ z ∈ o, E z.2 z.1}

variable {G : Type} [Gates G] [Gates.Matrices G] [Enc G]

section
variable {ι : Type} [Enc ι] {I : ι → Type} [∀ i, Enc (I i)] (inst : ∀ i, I i → Prop) (R : PolyOracleProgram)
  (d e : ℕ) (i : ι) (b : ℕ) (V U : QuantumCircuit G)

/-- The registers of `V` are cut to queries of size `s` and their solutions, and idle qubits are omitted. -/
@[expose] def cutTo (s : ℕ) : QuantumCircuit G := (V.resize s ((2 * b + 1 + s + 2) ^ e)).trim

/-- `U` is the unitary implementation of the classical program `R`, whose queries `V` answers. -/
@[expose] def ByOracle : Prop := ∃ s, ∃ t : I i → _, let bd := solBd (R.width (2 * b + 1) 0)
  U.Made (implementation (fun x => .asking bd (t x)) fun x => inst i x ∧ bitSize x ≤ b) (cutTo e b V s) ∧
    ∀ x, inst i x → bitSize x ≤ b → Replicates R (i, x) bd s (t x)

/-- `D` is the unitary implementation of the program `R` with coherent calls of `V`, and its output has the law of the
output of `R`; its template serves for every circuit with as many input and output qubits. `U` writes the input of `R`
and applies `D`. -/
@[expose] def ByCalls : Prop := ∃ S Z, ∃ D : QuantumCircuit G,
  let V' := cutTo e b V ((2 * b + 1 + 2) ^ d)
  let input (x : I i) := enc ((i, x), unary V'.inputQubits, unary V'.outputQubits)
  let κ := b + V'.inputQubits + V'.outputQubits + 1
  D.inputQubits = 64 * κ ∧ D.outputQubits = R.width κ 0 ∧ Copied S V' D Z ∧ S.Implements V' D.law ∧
    (Imitates V' S R κ 0 fun y => ∃ x, inst i x ∧ bitSize x ≤ b ∧ enc y = input x) ∧
    (∀ W : QuantumCircuit G, W.WellFormed → W.inputQubits = V'.inputQubits → W.outputQubits = V'.outputQubits →
      Imitates W S R κ 0 fun y =>
      ∃ (γ : Type) (_ : Enc γ), ∃ Q Φ, R.Coherent (γ := γ) 0 y W Q ((64 * κ + 2) ^ d) Φ G) ∧
    (∀ x, inst i x → bitSize x ≤ b → ∀ (γ : Type) [Enc γ] (μ : PMF (Option γ)) Q,
      R.Coherent 0 (input x) V' Q ((64 * κ + 2) ^ d) (· = μ) G →
        ∀ y, spells (D.law fun k => (bitsOf (input x)).getD k false) y = μ (some y)) ∧
    U.Made (implementation (fun x => .asking (fun _ => D.outputQubits) (query (O := fun _ => BinaryTree) (input x)))
      fun x => inst i x ∧ bitSize x ≤ b) D

end

end QL.P03

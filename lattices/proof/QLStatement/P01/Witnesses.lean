/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Cases
public import QLStatement.P01.Performs
public import QLStatement.P01.Text.Apply.Five
public import QLStatement.P01.Text.Two.Coefficients

/-! TRUSTED. The programs that witness the statements of `PaperDefs/P01/Cases` execute the printed algorithms of
paper 1, down to the circuits of Part 1 (the oracle is `Supplier.paper`) or of Part 5. Nothing is assumed. The witnesses
of `RotationTheorem`, `UnitVectorsTheorem` and `SummandsTheorem` have no clause here: they are, by `SameText`, programs
of which Parts 1 and 5 say this (`QL/Named/MinimalRotation`, `MinimalUnits`). -/

public section

namespace QL.Minimal

open Crypto Matrix ModuleLattices

/-- The solver `program` is the text of `P`, which has no oracle: both arise from one text by dropping all calls of
oracles. In particular `program` does not call the coin. -/
@[expose] def SameText (program : QuantumProgram) (P : Prog Empty Empty) : Prop :=
  ∃ R : Prog (Adjoin Empty) Empty, program = renameCalls (fun _ => none) R ∧ P = silence R

/-- Told `n = 2^a` and the numbers `shape`, `P` executes twice the algorithm of Corollary 9.11 for `t a n`, in which a
number has `n` words; the queries are answered by the algorithm of Corollary 9.9, and after «failure» nothing is
written. It reads and writes `L` words, for some `L ≥ Q (2 n + 2)²`; `L` and the book of plans depend on `n`. -/
@[expose] def QueriesTwiceTold [Settings] (P : Prog Empty Empty) (shape : List ℕ) (Q : ℕ)
    (t : ℕ → ℕ → List Bool → Alg filtSig (List Bool)) : Prop :=
  ∀ a, PerformsTold P (2 ^ a :: shape) (Q * (2 * 2 ^ a + 2) ^ 2)
    (fun x => twice ((queried (π := fun _ => List Bool) (fun y => .ask (S := certSig) y) (1 + a) (t a (2 ^ a) x)).bind
      fun o => .pure (o.elim [] Prod.fst))) Finding

/-- The same for algorithms `t p` that contain that of Theorem C (a), by ONE program for the parameter sets `p` in
`sets`, which is told `n` and `told p`; the `Choices` and the method are fixed before `p`, `n` and the input. -/
@[expose] def ListsTwice (program : QuantumProgram) {ι : Type} (sets : Set ι) (told : ι → List ℕ) (Q : ι → ℕ)
    (t : ∀ [MLWE.radiusTask.Method], ι → ℕ → ℕ → List Bool → Alg filtSig (List Bool)) : Prop :=
  ∃ (_ : Choices) (_ : MLWE.radiusTask.Method) (P : Prog Empty Empty), QuickRadius ∧ SameText program P ∧
    ∀ p ∈ sets, QueriesTwiceTold P (told p) (Q p) (t p)

namespace MLKEMLike

variable (program : QuantumProgram)

/-- Beside `KeyRecoveryInFamiliesTheorem`: Theorem C (a) and the small member of its list (Section 12.5). -/
@[expose] def ExecutesKeyText : Prop :=
  ListsTwice program {p | p ∈ parameterSets} ([·.rank]) (fun p => (p.rank + 1) ^ 2) fun p =>
    let (γ₀, η) := keyRadius p.rank
    withoutFirstRow (keyText p.rank p.η₁ γ₀ η)

/-- Beside `MessageRecoveryInFamiliesTheorem`: the same for the ciphertext. -/
@[expose] def ExecutesMessageText : Prop :=
  ListsTwice program {p | p ∈ parameterSets} ([·.rank]) (fun p => (p.rank + 1) ^ 2) fun p =>
    let (ωsq, γ₀, η, R) := messageParameters p.rank
    messageText p.rank p.η₁ (p.η₂ + R) p.dv ωsq γ₀ η

end MLKEMLike

/-- Beside `MLDSALike.KeyRecoveryInFamiliesTheorem`: Theorem C (a) on the rounded samples, with `γ₀ = 26/25` and
`η = 1/100`, and the member of its list within the bounds of the family (Section 12.5). -/
@[expose] def MLDSALike.ExecutesKeyText (program : QuantumProgram) : Prop :=
  ListsTwice program {p | p ∈ parameterSets} ([·.rows]) (fun p => 1 + p.rows * p.columns + p.rows + p.columns)
    fun p => withoutFirstRow (keyText p.rows p.columns p.η (widthRatioSq p.η) (26 / 25) (1 / 100))

/-- Beside `ModuleLWETheorem`: the algorithm of `ModuleLattices.ModuleKeyText` for `C = 5^rank`, by one program for all
ranks, which is told `n` and the shape of the matrix. -/
@[expose] def ExecutesSecretText (program : QuantumProgram) : Prop :=
  ListsTwice program {rank | 1 ≤ rank} (fun rank => [rank, rank]) (fun rank => rank ^ 2 + 3 * rank + 2) fun rank =>
    withoutFirstRow (MLWE.keyText rank rank (5 ^ rank))

/-- Beside `ModuleLWEGeneral.AllRanksTheorem`: the algorithm of Theorem 9.1, as in `ModuleLattices.End.Search`. -/
@[expose] def ExecutesSearchText (program : QuantumProgram) : Prop :=
  ∃ (_ : Choices) (_ : MLWE.radiusTask.Method) (P : Prog Empty Empty), QuickRadius ∧ SameText program P ∧ SearchText P

/-- Beside `ModuleSISTheorem`: told `n = 2^a` and the shape of the matrix, `program` executes twice the algorithm of
Theorem D (a), in which a number of the input has `n` words. It reads and writes `L` words, for some
`L ≥ (columns + 1)² (n + 2)²`. -/
@[expose] def ExecutesKernelText (program : QuantumProgram) : Prop :=
  ∃ (_ : Choices) (δ : Decoder) (_ : SIS.widthsTask.Method) (P : Prog Empty Empty),
    QuickWidths ∧ SameText program P ∧ ∀ rows ≥ 1, ∀ columns > rows, ∀ a,
      PerformsTold P [2 ^ a, rows, columns] ((columns + 1) ^ 2 * (2 ^ a + 2) ^ 2)
        (fun x => twice (SIS.sisText a (2 ^ a) rows columns x)) (TryingDrawing δ)

/-- Beside `UnitVectorsFromGramTheorem`: the algorithm of Theorem 31.1 for `ε = 1/3`, as in `Iso.Decomposes`; the
columns of `U` are written as rows. -/
@[expose] def ExecutesGramText [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] [Lagrange.Program]
    (program : QuantumProgram) (outputDegree : ℕ) : Prop :=
  ∃ (P : Prog Empty Empty) (books : Books), SameText program P ∧
    ∀ rank ≥ 1, ∀ entryWords ≥ 1, ∀ x : GramMatrix rank entryWords,
      Five.Follows P [rank, entryWords] (write entryWords x.G) (Five.calls.decompose ⟨rank, x.G.map (↑), 1 / 3⟩)
        (writtenAs (gramMatrixBits rank entryWords ^ outputDegree) fun U => U.1ᵀ) (books [rank, entryWords] .nil).1

end QL.Minimal

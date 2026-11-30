/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import QLStatement.Base.Lattice.Problems
public import PaperDetails.P01.Letters
public import QLStatement.Base.Machine.Bits
public import PaperDetails.Common.Oracle
public import PaperDetails.Common.QPT

/-! TRUSTED. Beyond `PaperDefs/Common/Programs`, whose format they share: polynomial-time algorithms without oracle, and
stateful oracles. -/

public section

namespace QL.Common

open Crypto

variable {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ] {W : ℕ}

/-- `PolyOracleProgram.Runs` for a classical probabilistic algorithm without oracle. -/
@[expose] def PolyOracleProgram.Returns (P : PolyOracleProgram) (u : ℕ) (x : α) (Φ : PMF (Option γ) → Prop) : Prop :=
  P.Runs (I := Empty) (O := fun _ => Unit) u x nofun nofun 0 Φ

/-- DETERMINISTIC, without oracle: `P` returns `y`. -/
@[expose] def PolyOracleProgram.Maps (P : PolyOracleProgram) (u : ℕ) (x : α) (y : γ) : Prop :=
  P.NoCoin u x ∧ P.Returns u x (· = .pure (some y))

/-- The same as `PolyOracleProgram.Returns` for a quantum algorithm; the bound for the steps also bounds the qubits. -/
@[expose] def PolyQuantumProgram.Returns (P : PolyQuantumProgram) (u : ℕ) (x : α) (Φ : PMF (Option γ) → Prop) : Prop :=
  ∀ κ input, Gives κ input x → QubitsOn P.prog [κ, u] input (P.time κ u) ∧ HaltsOn P.prog [κ, u] input (P.time κ u) ∧
    ∃ μ, Φ μ ∧ ∀ y, outputWeight P.prog [κ, u] (P.time κ u) input (fun r : BitVec (P.width κ u) => Says r y) =
      (μ (some y)).toReal

section

variable {β : Type} [Enc β]

/-- `P` solves `A` with probability at least `p`. -/
@[expose] def PolyOracleProgram.Solves (P : PolyOracleProgram) (u : ℕ) (a : β) (A : Search I O) (p : ℝ) : Prop :=
  ∀ x, A.IsInstance x → P.Returns u (a, x) fun μ => p ≤ A.wins x μ

end

/-! ## Stateful oracles that are, in each of their states, a member of a given set of stateless oracles -/

/-- The state of the oracle is the list `l` of its earlier queries and answers; in each state it answers as a member of
`𝒮`, as far as answers fit into `W` bits. -/
@[expose]
def ObeysIn (K : AnswerLaw W) (𝒮 : Set (RandomFunction I O)) : Prop :=
  ∀ l, ∃ 𝒪 ∈ 𝒮, ∀ t : Transcript (oracleAndCoin W), t.base.log = l →
  ∀ q x, IsQuery q x → ∀ y : O x, (bitsOf y).length ≤ W → (K t q).toOuterMeasure {a | Holds a y} = 𝒪 x (some y)

/-- Told `u` and given `x`, the law of the output of `P` within its time bound satisfies `Φ`, for every stateful oracle
whose states are members of `𝒮`. A run that has not halted has no output; halting on every branch is
`PolyOracleProgram.Halts`. If `𝒮` is empty, nothing is said. -/
@[expose] def PolyOracleProgram.RunsIn (P : PolyOracleProgram) (u : ℕ) (x : α) (𝒮 : Set (RandomFunction I O))
    (Φ : PMF (Option γ) → Prop) : Prop :=
  P.Outputs u x (ObeysIn · 𝒮) Φ

/-- The same for the stateful oracles that see nothing but their earlier queries and answers. -/
@[expose] def PolyOracleProgram.RunsLog (P : PolyOracleProgram) (u : ℕ) (x : α) (𝒮 : Set (RandomFunction I O))
    (Φ : PMF (Option γ) → Prop) : Prop :=
  P.Outputs u x (fun K => ObeysIn K 𝒮 ∧ ∀ t t', t.base.log = t'.base.log → K t = K t') Φ

end QL.Common

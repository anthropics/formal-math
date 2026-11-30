/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.ProgramCode
public import QLStatement.P01.Text.Five.Second
public import QLStatement.P01.Circuits.Lists

/-! TRUSTED. Paper 1: the uniform circuits of Theorem 36.3, Corollary 36.5 and Theorem 37.14, over a set `𝒢` of gates
as in Definition A.8. The program is not told how the coordinates are numbered. Nothing is assumed. -/

public section

namespace QL.Pair

open Crypto IntLat

variable [Means] [Sines] [∀ r ν, (smithTask r ν).Method] (𝒢 : GateSet) (P : Prog Empty Empty) (C : ℕ)

/-- Theorem 36.3; the output has `μ_Σ` entries. -/
@[expose] def GeneratorsCircuit : Prop :=
  ∀ (I : Ix) (r β : ℕ) (p : GenPar), p.Within r β →
    let R (x : GenData I r β p (·.Valid)) := (x.1.query p).generatorsTrial β
    UniformList 𝒢 P C r β p (Adjoint.sz r p.D p.μ p.Rsq * (β + 2) ^ C) ((β + 2) ^ C) (Adjoint.muSum p.D p.μ p.Rsq) R ∧
      ∀ x, ∃ K, (R x).HasLaw K ∧ (x.1.query p).Returns K

/-- The list in the register that begins at the qubit `a`: `n` entries of `b` qubits. An entry is a one followed by the
bits of a matrix, or it is empty, which is read as the identity. -/
@[expose] noncomputable def entries {ι : Type} [DecidableEq ι] [Enumeration ι] [Enc ι] {w : ℕ} (a n b : ℕ)
    (z : BitVec w) :
    List (Matrix ι ι ℚ) :=
  (List.range n).map fun k => (Common.reading ((List.range b).map fun i => z.getLsbD (a + k * b + i))).getD 1

section
variable {𝒢} (𝒞 : Common.QuantumCircuit 𝒢.Gate) (n b : ℕ) {I : Ix} {r β : ℕ} {p : GenPar} {ok : GenQuery r I.T → Prop}

/-- The circuit `𝒞` is executed on the input `x`, and the list is read off its output register. -/
@[expose] noncomputable def executed (x : GenData I r β p ok) : Trial (List (Matrix I.T I.T ℚ)) :=
  (𝒞.measured (bitsOf x)).map (entries 𝒞.inputQubits n b)

variable (I r β p ok) in
/-- `𝒞` is the circuit that Construction 36.4 executes, for the inputs with `ok`; here `𝔮₀ = 2𝔯`. The program that `d`
describes computes the operations of `𝒞` from the parameters `q` in `T` steps each; `T` also bounds `r` and the lengths
of `d`, `q`, `n`, of the input register and of an entry of the output. -/
structure Generating (T : ℕ) (d : ProgramTable.Table × ℕ) (q : BinaryTree) : Prop where
  valid : ∀ q, ok q → q.ValidSplit
  listed : ∃ P₀, ProgramTable.DescribesAt d.1 nofun P₀ d.2 ∧ 𝒞.IsUniform P₀ q T
  short : leafCount (d, q, n) ≤ T ∧ r ≤ T ∧ 𝒞.inputQubits ≤ T ∧ b ≤ T
  cells : 0 < b ∧ n * b ≤ 𝒞.outputQubits
  wf : 𝒞.WellFormed
  returns : ∀ x : GenData I r β p ok,
    (bitsOf x).length ≤ 𝒞.inputQubits ∧ ∃ K, (executed 𝒞 n b x).HasLaw K ∧ (x.1.query p).Returns K

end

/-- Corollary 36.5, for every uniform circuit `𝒞`; the decomposition circuit begins with the operations of `𝒞`, and its
output has `r` entries. The size is bounded twice: with the qubits counted on both sides, and by the operations alone,
to which the number `n` of entries of the output of `𝒞` is added. -/
@[expose] def SplittingOver : Prop :=
  ∀ (I : Ix) (r β n b T : ℕ) (p : GenPar) (ok : GenQuery r I.T → Prop) (d : ProgramTable.Table × ℕ) (q : BinaryTree)
    (𝒞 : Common.QuantumCircuit 𝒢.Gate) (s : ℝ), Generating 𝒞 n b I r β p ok T d q → 𝒞.SpaceAtMost s →
    let R (x : GenData I r β p ok) := splittingTrial n (x.1.query p).L (executed 𝒞 n b x)
    UniformList 𝒢 P C r T (d, q, n, UnaryNumber.mk 𝒞.inputQubits, UnaryNumber.mk b) (𝒞.size * (T + 2) ^ C)
      (s * (T + 2) ^ C) r R
      {𝒟 ∈ 𝒞.extensions | 𝒟.steps.length ≤ (𝒞.steps.length + n + 1) * (T + 2) ^ C} ∧
    ∀ x, ∃ K, (R x).HasLaw K ∧ Splits x.1.S (x.1.query p).L (x.1.query p).N (endStr x.1.Ω) (K.map spans)

/-- Theorem 37.14; the output has `μ_Σ` entries. -/
@[expose] def SecondCircuit : Prop :=
  letI := Four.Sixteenth.printed
  ∀ (I : Ix) (r β k : ℕ) (p : GenPar), p.Within r β →
    let R (x : GenData I r β p (·.ValidTwo k)) := (x.1.query p).generators₂Trial β k
    UniformList 𝒢 P C r β (UnaryNumber.mk k, p) (Four.szK k r p.Rsq * (β + 2) ^ C) ((β + 2) ^ C)
        (Adjoint.muSum p.D p.μ p.Rsq) R ∧
      ∀ x, ∃ K, (R x).HasLaw K ∧ (x.1.query p).Returns K

end QL.Pair

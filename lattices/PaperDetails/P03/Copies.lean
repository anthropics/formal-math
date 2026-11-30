/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import CryptoDefs.Notions
public import Mathlib.Analysis.Matrix.PosDef

/-! Paper 3: a circuit that is a template, written out with copies of the given circuit. -/

@[expose] public section

namespace QL.P03

open QL.Common

variable {G : Type} [Gates G]

/-- A gate with the numbers `e` of its qubits. -/
def listed {n : ℕ} (e : Fin n → ℕ) (g : Placed n G) : G × List ℕ := (g.gate, .ofFn (e ∘ g.qubit))

/-- `inv g` is the inverse of the gate `g`. -/
def InverseGates [Gates.Matrices G] (inv : G → G) : Prop :=
  ∀ g, Gates.HasMatrix (inv g) (Gates.Matrices.mat g).conjTranspose

/-- NOT, CNOT and Toffoli gates on the qubits `l`; the target stands last. -/
def Flips [Gates.Matrices G] (z : List (G × List ℕ)) (l : List (List ℕ)) : Prop := z.map (·.2) = l ∧ ∀ p ∈ z,
  ∃ γ ∈ [Crypto.Gate.x, .cnot, .ccx], Gates.HasMatrix p.1 γ.mat

/-- The qubits of these gates for a test and for an exchange. The register `k` has the qubits `cell k p`, `p < n`, and
the ancillas `cell k (n + p)`, `p ≤ n`, which tell whether its first `p` qubits hold zero. -/
def flipsOf {w r : ℕ} (n : ℕ) (cell : Fin r → ℕ → ℕ) : Template.Step w r G → List (List ℕ)
  | .zero k t =>
    let test := [cell k n] :: (List.range n).flatMap fun p =>
      [[cell k (n + p), cell k (n + p + 1)], [cell k (n + p), cell k p, cell k (n + p + 1)]]
    test ++ [cell k (n + n), t] :: test.reverse
  | .swap c k k' => (List.range n).flatMap fun p =>
      [[cell k' p, cell k p], [c, cell k p, cell k' p], [cell k' p, cell k p]]
  | _ => []

/-- The gates of `D` are the steps of `S`, written out: a gate stands as it is; a call is a copy of the gates of `V`,
or of their inverses `inv` in reverse order, on the qubits named in the call and, for the other qubits `q` of `V`, on
the qubits `reg k q` of the register `k`, which are further qubits, distinct for distinct `(k, q)` as far as gates of
`V` act on them; a test for `|0⟩` or an exchange `s` is replaced by the gates `Z s`, which are those of `flipsOf`; the
qubit `q` of `V` has the place `place q` in each register. -/
def CopiedAt [Gates.Matrices G] (S : Template G) (V D : QuantumCircuit G)
    (Z : Template.Step S.qubits S.registerCount G → List (G × List ℕ)) (inv : G → G)
    (reg : Fin S.registerCount → ℕ → ℕ) : Prop :=
  (∀ k q, S.qubits ≤ reg k q) ∧
    Set.InjOn reg.uncurry {x | V.inputQubits + V.outputQubits ≤ x.2 ∧ ∃ g ∈ V.gates, ∃ j, (g.qubit j : ℕ) = x.2} ∧
    (D.gates.map (listed Fin.val) = S.steps.flatMap fun
      | .gate g => [listed Fin.val g]
      | .call b ins outs k =>
        let copy := V.gates.map (listed fun q => ((ins ++ outs).map (·.1)).getD q (reg k q))
        bif b then copy.reverse.map (Prod.map inv id) else copy
      | s => Z s) ∧
    ∃ (n : ℕ) (cell : Fin S.registerCount → ℕ → ℕ) (place : ℕ → ℕ), (∀ k p, S.qubits ≤ cell k p) ∧
      Set.InjOn cell.uncurry {x | x.2 ≤ n + n} ∧ (∀ g ∈ V.gates, ∀ j, V.inputQubits + V.outputQubits ≤ g.qubit j →
        place (g.qubit j) < n ∧ ∀ k, reg k (g.qubit j) = cell k (place (g.qubit j))) ∧
      ∀ s ∈ S.steps, Flips (Z s) (flipsOf n cell s)

/-- `D` is `S`, written out with copies of `V` and of its inverse. -/
def Copied [Gates.Matrices G] (S : Template G) (V D : QuantumCircuit G)
    (Z : Template.Step S.qubits S.registerCount G → List (G × List ℕ)) : Prop :=
  ∃ inv reg, InverseGates inv ∧ CopiedAt S V D Z inv reg

end QL.P03

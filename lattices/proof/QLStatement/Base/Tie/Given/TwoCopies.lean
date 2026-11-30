/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Templates
public import PaperDetails.P03.Copies

/-! TRUSTED. Circuits that are written out with copies of two given circuits. -/

public section

namespace QL

open Matrix

variable {G : Type} [Gates G]

namespace Common

/-- The place of the qubit `q` of `C` in a circuit with `A` input and `O` output qubits: the first input and output
qubits, and the further qubits from the number `d` on. -/
@[expose] def QuantumCircuit.placeAmong (C : QuantumCircuit G) (A O d q : ℕ) : ℕ :=
  if q < C.inputQubits then q else if q < C.inputQubits + C.outputQubits then A + (q - C.inputQubits)
    else A + O + (d + (q - (C.inputQubits + C.outputQubits)))

/-- The gates of `C` on these places. -/
@[expose] def QuantumCircuit.spread (C : QuantumCircuit G) {A O W : ℕ} (d : ℕ)
    (fits : C.inputQubits ≤ A ∧ C.outputQubits ≤ O ∧ d + C.otherQubits ≤ W) :
    List (Placed (A + O + W) G) :=
  C.gates.map fun g => ⟨g.gate, fun j => ⟨C.placeAmong A O d (g.qubit j), by grind [placeAmong]⟩,
    fun _ _ e => g.distinct (by grind [placeAmong])⟩

/-- The first (`k = false`) or the second circuit; a register has the further qubits of both. -/
@[expose, reducible] def QuantumCircuit.beside (C D : QuantumCircuit G) (k : Bool) : QuantumCircuit G :=
  ⟨C.inputQubits + D.inputQubits, C.outputQubits + D.outputQubits, C.otherQubits + D.otherQubits,
    List.map .inl <| bif k then D.spread C.otherQubits (by omega) else C.spread 0 (by omega)⟩

end Common

namespace P03

open Common

variable (G) in
/-- Steps on `w` qubits and `r` registers; a call with the mark `true` applies the second circuit. -/
structure Marked : Type where
  (w r : ℕ)
  steps : List (Template.Step w r G × Bool)

namespace Marked

variable (S : Marked G)

/-- The calls are made on `a` input and `o` output qubits, as in `Template.WellFormed`. -/
@[expose] def WF (a o : ℕ) : Prop := Template.WellFormed ⟨S.w, S.r, [(1, S.steps.map (·.1))]⟩ a o

/-- The number of calls of the first (`k = false`) or the second circuit and of its inverse. -/
@[expose] def calls (k : Bool) : ℕ := S.steps.countP fun | (.call .., mark) => mark == k | _ => false

variable [Gates.Matrices G] (C D : QuantumCircuit G)

/-- As `Copied`: the gates of `U` are the steps of `S`, written out with copies of `C` and `D`. The register `k` has
the qubits `cell k p`, `p < n`, and ancillas. -/
@[expose] def Copied (U : QuantumCircuit G) : Prop :=
  ∃ (inv : G → G) (cell : Fin S.r → ℕ → ℕ) (Z : Template.Step S.w S.r G → List (G × List ℕ)),
    let n := C.otherQubits + D.otherQubits
    InverseGates inv ∧ (∀ k p, S.w ≤ cell k p) ∧ Set.InjOn cell.uncurry {x | x.2 ≤ n + n} ∧
    (∀ s ∈ S.steps, Flips (Z s.1) (flipsOf n cell s.1)) ∧
    U.gates.map (listed Fin.val) = S.steps.flatMap fun
      | (.gate g, _) => [listed Fin.val g]
      | (.call b ins outs k, mark) =>
        let copy := (C.beside D mark).gates.map
          (listed fun q =>
            ((ins ++ outs).map (·.1)).getD
              q (cell k (q - (C.inputQubits + D.inputQubits + (C.outputQubits + D.outputQubits)))))
        bif b then copy.reverse.map (Prod.map inv id) else copy
      | (s, _) => Z s

/-- As `Template.Carries`: with copies of `C` and `D` the steps are the circuit `𝓢`. -/
@[expose] def Carries {a o : ℕ} (𝓢 : Socket a o) : Prop :=
  ∃ place : (Fin a → Bool) → (Fin o → Bool) × 𝓢.W → BitVec S.w × (Fin S.r → BitVec (C.otherQubits + D.otherQubits)),
    (∀ x p, ∀ i < a + o, (place x p).1.getLsbD i = (List.ofFn x ++ .ofFn p.1).getD i false) ∧
    (∀ x, let y := place x (fun _ => false, 𝓢.zero); y.2 = 0 ∧ ∀ i ≥ a, y.1.getLsbD i = false) ∧
    Compiles (.inOrder (fun s ψ => s.1.matrix (C.beside D s.2) *ᵥ ψ) (·.1)) S.steps 𝓢.circuit
      (fun p => some (place p.1 p.2)) fun p => some (place p.1 p.2)

end Marked

end P03

end QL

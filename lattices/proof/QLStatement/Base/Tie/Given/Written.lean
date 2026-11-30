/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Control

/-! TRUSTED. A circuit that an algorithm builds from a given circuit is written down once, gate by gate, and what was
written is applied in all later calls. -/

public section

namespace QL

open Common

/-- The set of gates over which circuits are written down. A statement names it: the gate set of the templates, or the
gates of the machine. -/
class Alphabet : Type 1 where
  G : Type
  [gates : Gates G]
  [mat : Gates.Matrices G]
  [code : Enc G]

attribute [instance_reducible, instance] Alphabet.gates Alphabet.mat Alphabet.code

/-- The gates `G`. -/
@[expose, reducible] def Alphabet.of (G : Type) [Gates G] [Gates.Matrices G] [Enc G] : Alphabet := ⟨G⟩

variable [Alphabet] {α : Type}

/-- The circuit of the construction `B` that is written down in `v`. This record consists of the numbers of input and
output qubits and of a template, which is a circuit of `B` whatever circuit stands in its calls. The steps of the
template are applied one by one, with copies of `𝓢` in the calls; `ok` is what the paper says of them. -/
@[expose] def Construction.writtenIn (B : Construction) (v : BinaryTree) (ok : Template Alphabet.G → Prop := ⊤) :
    Construction := fun a o 𝓢 a' o' 𝓤 =>
  ∃ (n r : ℕ) (blocks : _), let T : Template Alphabet.G := ⟨a' + o' + n, r, blocks⟩
    v = enc (UnaryNumber.mk a', UnaryNumber.mk o', T) ∧ ok T ∧ T.WellFormed a o ∧ T.Reads a' ∧
      𝓤 = Template.socket 𝓢 T.steps ∧
    ∀ C : QuantumCircuit Alphabet.G, C.WellFormed → C.inputQubits = a → C.outputQubits = o → ∃ 𝓓 : Socket a' o',
      B C.socket 𝓓 ∧ T.Carries C 𝓓

/-- A circuit of the construction `B` is written down in the printed line `line`; then `P` is applied to it. -/
@[expose] def Printed.afterWriting (P : Printed α) (line : List ℕ) (B : Construction)
    (ok : Template Alphabet.G → Prop := ⊤) : Printed α := fun _ _ 𝓢 s =>
  ∃ v : BinaryTree, ((P.after (B.writtenIn v ok)).within fun t => (Alg.step line v).bind fun _ => t) 𝓢 s

end QL

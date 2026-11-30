/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Model.Quantum

/-! TRUSTED. Measurements are put among the steps of a template. -/

public section

namespace QL.Common.Template

variable {G : Type} [Gates G] {t w r : ℕ}

/-- The same step among more qubits. -/
@[expose] def Step.wide (le : t ≤ w) : Step t r G → Step w r G
  | .gate g => .gate (g.move (Fin.castLE_injective le))
  | .call b ins outs k => .call b (ins.map (Fin.castLE le)) (outs.map (Fin.castLE le)) k
  | .zero k q => .zero k (q.castLE le)
  | .swap c k k' => .swap (c.castLE le) k k'

/-- The second list consists of the steps of the first one, in their order, of measurements, and of words of gates that
act as a CNOT gate whose target is a further qubit. -/
inductive Inserted [Gates.Matrices G] (le : t ≤ w) : List (Step t r G) → List (Step w r G ⊕ Fin w) → Prop
  | nil : Inserted le [] []
  | step {s l L} : Inserted le l L → Inserted le (s :: l) (.inl (s.wide le) :: L)
  | copy {word : List (Placed w G)} {l L} (g : Placed w) : g.gate = .cnot → (∀ q ∈ target g, t ≤ q) →
      circuitOperator word = g.operator → Inserted le l L → Inserted le l (word.map (.inl <| .gate (G := G) ·) ++ L)
  | read {q l L} : Inserted le l L → Inserted le l (.inr q :: L)

end QL.Common.Template

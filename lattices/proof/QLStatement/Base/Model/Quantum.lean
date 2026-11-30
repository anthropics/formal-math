/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Measured
public import QLStatement.Base.Model.Oracle
public import PaperDetails.Common.Calls
public import PaperDetails.Common.Implementations
public import PaperDetails.Common.Closeness
public import PaperDefs.Common.Circuits
public import PaperDetails.Common.CoherentCalls

/-! TRUSTED. Beyond `PaperDefs/Common/Circuits` and `PaperDetails/Common/CoherentCalls`: unitary implementations (P02
Section 19.1; P03 Section 2.1). The gates are those of the machine unless another set is named. Advice is a unit vector
or, in the notions whose names end in `WithState`, a density operator; on pure states the two agree
(`QuantumCircuit.pure_advice`). -/

public section

namespace QL.Common

open Crypto Matrix
open scoped ComplexOrder

variable {G G' : Type} [Gates G] [Gates G']

namespace Template

variable (T : Template G')

/-- The first `a` qubits are only used as controls. -/
@[expose] def Reads (a : ℕ) : Prop := ∀ s ∈ T.steps, match s with
  | .gate g => ∀ q ∈ target g, a ≤ q
  | .call _ _ outs _ => ∀ q ∈ outs, a ≤ q
  | .zero _ t => a ≤ t
  | .swap .. => True

variable [Gates.Matrices G] [Gates.Matrices G']

/-- The probability that the qubits after the first ones hold `y` at the end, when the first ones hold `x` at the
beginning; there is no advice. -/
@[expose] noncomputable def probOn (C : QuantumCircuit G) (x y : List Bool) : ℝ :=
  ∑ p with ∀ k < y.length, p.1.getLsbD (x.length + k) = y.getD k false,
    ‖T.finalFrom C C.blank (word T.qubits x) p‖ ^ 2

/-- With copies of `C` (their number is `T.calls`), the template is a unitary implementation as in
`QuantumCircuit.Implements`. This says something about copies only if `T` is computed without `C`. -/
structure Implements (C : QuantumCircuit G) {a o : ℕ} (μ : (Fin a → Bool) → PMF (Fin o → Bool)) : Prop where
  fits : a + o ≤ T.qubits
  wf : T.WellFormed C.inputQubits C.outputQubits
  reads : T.Reads a
  law : ∀ x y, T.probOn C (.ofFn x) (.ofFn y) = (μ x y).toReal

end Template

end QL.Common

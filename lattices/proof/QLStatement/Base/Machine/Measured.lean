/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Moved
public import PaperDefs.Common.Circuits

/-! TRUSTED. Beyond `PaperDefs/Common/Circuits` (circuits with measurements on density operators): steps on other
qubits, the probability of a result. -/

public section

namespace QL.Density

open Crypto
open scoped ComplexOrder

variable {w a : ℕ} {G : Type} [Gates G]

/-- The step on other qubits. -/
@[expose] def Step.along {m : ℕ} (e : Fin m ↪ Fin w) : Step m G → Step w G
  | .gate g => .gate (g.move e.injective)
  | .inverse g => .inverse (g.move e.injective)
  | .measure i => .measure (e i)

open Classical in
/-- The probability that the result is `good`; it is that under `law` if `σ` is a state (`Routine.prob_eq_pr`). -/
@[expose] noncomputable def Routine.prob [Gates.Matrices G] (R : Routine a G) (σ : QState a) (good : List Bool → Prop) :
    ℝ :=
  ∑ x : Fin R.out.length → Bool,
    if good (.ofFn x) then (read R.out x (R.circuit.act ((copies σ R.copyCount).extend R.zeroQubits))).trace.re else 0

end QL.Density

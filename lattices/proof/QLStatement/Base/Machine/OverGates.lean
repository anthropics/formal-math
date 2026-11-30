/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Bits
public import QLStatement.Base.Registers.Hiding
public import PaperDefs.Common.Circuits

/-! TRUSTED. Statements over every admitted set of gates, for programs that are functions of data on the set. -/

public section

namespace QL.GateSet

/-- Every `admitted` set of gates has some data, fixed before all inputs, with `P`: in the uses `P 𝒢 t` is a statement
on programs that are built from `t`, so that it says «there are programs». The set `𝒢₀` is admitted, and `P` holds of it
with the data `t₀`: there the programs and their constants are closed terms. The instances are in `QL/Named/Gates`. -/
@[expose] def OverAll.{u} {τ : Type u} (admitted : GateSet → Prop) (𝒢₀ : GateSet) (t₀ : τ) (P : GateSet → τ → Prop) :
    Prop :=
  (∀ 𝒢, admitted 𝒢 → ∃ t, P 𝒢 t) ∧ admitted 𝒢₀ ∧ P 𝒢₀ t₀

end QL.GateSet

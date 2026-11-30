/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Stages

/-! TRUSTED; no machine here. The unitary form of a circuit that takes further input. -/

public section

namespace QL

/-- As `Purifies`, for all inputs `x` at once: the input and the register `K x` both control the unitary circuit. So
what a qubit holds at a stage `only` is not chosen input by input. -/
@[expose] def PurifiesOn {X W : Type} {K Y : X → Type} [Fintype W] [DecidableEq W] (V : ∀ x, K x → Staged W W) (z : W)
    (o : ∀ x, K x → W → Y x) (R : ∀ x, K x → Trial (Y x)) : Prop :=
  Purifies (K := Σ x, K x) (Y := Σ x, Y x) (fun k => V k.1 k.2) z (fun k w => ⟨k.1, o k.1 k.2 w⟩)
    fun k => (R k.1 k.2).map (⟨k.1, ·⟩)

end QL

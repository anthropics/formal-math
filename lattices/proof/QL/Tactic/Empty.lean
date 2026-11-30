/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Lean.Meta.Tactic.Simp.Simproc
public import Mathlib.Basic.IsEmpty.Basic

/-! # A search of `simp` that cannot help

For a lemma with a hypothesis `[IsEmpty α]` that no instance gives, `simp` tries to prove the hypothesis. On the way it
asks for an instance of `Nonempty α`, which could only refute it; this search passes through all algebraic classes. -/

public meta section

namespace QL

open Lean Meta

/-- A hypothesis `IsEmpty α` of a lemma is simplified without `not_isEmpty_of_nonempty`. -/
simproc ↓ emptyHypothesis (IsEmpty _) := fun e => do
  let context ← Simp.getContext
  let refutation := Origin.decl ``not_isEmpty_of_nonempty
  if context.dischargeDepth == 0 || context.simpTheorems.isErased refutation then return .continue
  let others := context.simpTheorems.map (·.eraseCore refutation)
  .done <$> Simp.withSimpTheorems others (Simp.simp e)

end QL

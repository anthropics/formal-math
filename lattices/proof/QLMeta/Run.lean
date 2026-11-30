/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Lean.Elab.Tactic.ElabTerm

/-! # Running tactics from programs -/

public meta section

namespace QL

open Lean Meta Elab Tactic

/-- Closes the goal `g` by `tac`, or fails. -/
def closeBy (g : MVarId) (tac : Syntax) : TermElabM Unit := do
  unless (← Tactic.run g (withoutRecover (evalTactic tac))).isEmpty do failure

/-- A proof of `t` by `tac`. -/
def proveBy (t : Expr) (tac : Syntax) : TermElabM Expr := do
  let g ← mkFreshExprSyntheticOpaqueMVar t
  closeBy g.mvarId! tac
  instantiateMVars g

/-- Runs a tactic that has to close the goal; on failure nothing is changed. -/
def closes (t : TacticM Unit) : TacticM Bool := do
  return (← observing? (withoutRecover t *> done)).isSome

/-! ## Attempts -/

/-- The state of a search is saved and restored with the state below it. -/
instance {ω σ s : Type} {m : Type → Type} [Monad m] [MonadLiftT (ST ω) m] [MonadBacktrack s m] :
    MonadBacktrack (s × σ) (StateRefT' ω σ m) where
  saveState := return (← (saveState : m s), ← get)
  restoreState s := do (restoreState s.1 : m Unit); set s.2

/-- The first attempt that succeeds, each from the present state; else the error of the first one. -/
def firstAttempt {α s ε : Type} {m : Type → Type} [Monad m] [MonadBacktrack s m] [MonadExcept ε m] (first : m α)
    (others : List (m α)) : m α := do
  let saved ← saveState
  tryCatch first fun e => others.foldr (fun x rest => restoreState saved *> tryCatch x fun _ => rest) (throw e)

/-- The result of `x`, unless it fails or exceeds a limit. -/
def attempt? {α : Type} {m : Type → Type} [Monad m] [MonadRuntimeException m] (x : m α) : m (Option α) :=
  tryCatchRuntimeEx (some <$> x) fun _ => pure none

/-! ## Budgets -/

/-- Runs `x`, which only shortens a proof that is found already, on a budget of its own. -/
def uncharged {α : Type} (x : MetaM α) : MetaM α := do
  let before ← IO.getNumHeartbeats
  try withCurrHeartbeats x finally IO.setNumHeartbeats before

/-- The result of `x`, if it is found within the given heartbeats. -/
def withinHeartbeats {α : Type} (heartbeats : Nat) (x : TacticM α) : TacticM (Option α) :=
  attempt? <| withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := heartbeats }) x

/-- Whether `x` succeeds within the given heartbeats; else nothing is changed. -/
def briefly (heartbeats : Nat) (x : TacticM Unit) : TacticM Bool := do
  let saved ← saveState
  if (← withinHeartbeats heartbeats (Term.withoutErrToSorry x)).isSome then return true
  saved.restore
  return false

end QL

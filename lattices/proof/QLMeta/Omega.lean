/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoMeta.IndexBound
public meta import CryptoMeta.IndexBound
public meta import QLMeta.Run
public meta import Lean.Elab.Tactic.Omega.Frontend
public meta import Lean.Elab.Tactic.BuiltinTactic

/-! # The tactic `omega` with proofs that are checked by evaluation

`omega` decides the goal as before and finds the hypotheses that matter. The auxiliary theorem that it declares is then
proved by a certificate of `Crypto.Farkas` where there is one; such a proof is about as long as its statement. -/

public meta section

namespace QL

open Lean Meta Elab Tactic

/-- A proof by a certificate of the closed statement `T`, which ends in `False`. -/
def refuteByCertificate (T : Expr) : MetaM (Option Expr) := withLCtx {} {} <| forallTelescope T fun xs body => do
  (← withoutExporting (Crypto.Farkas.prove? body #[] none)).mapM (mkLambdaFVars xs ·)

elab_rules : tactic
  | `(tactic| omega%$tk) => do
    -- comparing a long sum with each hypothesis up to instances is slow, so that this is tried last
    let assumption := withReducibleAndInstances (evalAssumption tk)
    let first := if (← instantiateMVars (← getMainTarget)).hasExprMVar then assumption else
      withReducible (evalAssumption tk)
    first <|> try
      recordExtraModUse (isMeta := false) `Init.Omega
      if let some g ← withMainContext (← getMainGoal).falseOrByContra then g.withContext do
        let type ← g.getType
        let found ← mkFreshExprSyntheticOpaqueMVar type
        Omega.omega (← getLocalHyps).toList found.mvarId!
        let r ← Closure.mkValueTypeClosure type (← instantiateMVars found) (zetaDelta := true)
        let short ← uncharged <| Option.join <$> attempt? (refuteByCertificate r.type)
        let name ← uncharged <| mkAuxLemma r.levelParams.toList r.type (short.getD r.value)
        g.assign (mkAppN (mkConst name r.levelArgs.toList) r.exprArgs)
      replaceMainGoal []
    catch e => assumption <|> throw e

end QL

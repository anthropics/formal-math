/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Tactic.Reach
public import QLMeta.Run

/-! # Side conditions -/

/-- Closes what is left of a side condition of `poly`. -/
syntax "poly_discharge" : tactic

macro_rules | `(tactic| poly_discharge) => `(tactic| first | with_reducible rfl | omega | infer_instance | simp)

public meta section

namespace QL.PolyTac

open Lean Meta Elab Tactic Terms

/-- How deep the conditions that a situation holds are unfolded. -/
def spreadDepth : Nat := 3

/-- How many lemmas in a row the search for a side condition applies. -/
def sideDepth : Nat := 6

/-- The heartbeats of an attempt that may fail: a tenth of the default for a declaration. -/
def briefHeartbeats : Nat := 20000000

/-- The proofs with their statements, conjunctions and structures being taken apart. -/
partial def spread (pf : Expr) (fuel := spreadDepth) : MetaM (Array (Expr × Expr)) := do
  let ty ← tidy (← inferType pf)
  if ty.isConstOf ``True then return #[]
  let ty' ← whnfR ty
  if fuel != 0 && (← isBundle ty') then
    return #[(pf, ty)] ++ (← (← readable (headName ty') pf).flatMapM (spread · (fuel - 1)))
  if fuel != 0 && ours (headName ty') then
    if let some e ← unfoldDefinition? ty' then if e.isForall || e.isAppOf ``And then
      return #[(pf, ty)] ++ (← spread (← mkExpectedTypeHint pf e) (fuel - 1))
  if fuel != 0 && ty.isAppOf ``Membership.mem then
    for n in [``List.mem_of_mem_tail, ``List.mem_of_mem_take, ``List.mem_of_mem_drop] do
      if let some h ← observing? (withReducible (mkAppM n #[pf])) then return #[(pf, ty)] ++ (← spread h (fuel - 1))
    for n in [``List.mem_range, ``List.mem_range'_1, ``Finset.mem_range, ``Finset.mem_Icc, ``Finset.mem_Ico,
        ``Finset.mem_Ioc, ``Finset.mem_Iic, ``List.mem_filter, ``Finset.mem_filter, ``List.mem_reverse] do
      if (← getEnv).contains n then
        let r ← openedConst n
        if ← same r.concl.appFn!.appArg! ty then
          let h := mkApp4 (.const ``Iff.mp []) r.concl.appFn!.appArg! r.concl.appArg! r.proof pf
          return #[(pf, ty)] ++ (← spread (← instantiateMVars h) (fuel - 1))
  return #[(pf, ty)]

/-- Backward search for a side condition. -/
partial def search (hs : Array (Expr × Expr)) (g : MVarId) (fuel : Nat) : TacticM Unit := g.withContext do
  if ← g.isAssigned then return
  let (_, g) ← g.intros
  g.withContext do
  let ty ← tidy (← g.getType)
  let g ← g.replaceTargetDefEq ty
  if ty.isConstOf ``True then return ← g.assign (.const ``True.intro [])
  if ty.getAppFn.isMVar then failure
  for (h, t) in hs do if !t.isForall then if ← same t ty then return ← g.assign h
  if ← withReducibleAndInstances g.assumptionCore then return
  if fuel == 0 then failure
  let use (e : Expr) : TacticM Bool := return (← observing? do
    let gs ← applyRule g e
    for g' in gs do if ← g'.withContext do isProp (← g'.getType) then search hs g' (fuel - 1)
    unless ← gs.allM (·.isAssigned) do failure).isSome
  if ty.isAppOf ``And then if ← use (.const ``And.intro []) then return else failure
  for (h, t) in hs do if t.isForall && t.getForallBody.getAppFn == ty.getAppFn then if ← use h then return
  for n in ← withReducible ((sideExt.getState (← getEnv)).getMatch ty) do
    if ← use (← mkConstWithFreshMVarLevels n) then return
  if ty.hasExprMVar then failure
  let mut g := g
  for (h, t) in hs do
    if [``LE.le, ``LT.lt, ``Eq, ``Ne].any fun n => t.isAppOf n && (t.getArg! 0).isConstOf ``Nat then
      g := (← (← g.assert `h t h).intro1).2
  closeBy g (← `(tactic| poly_discharge))

/-- Closes a side condition if it can. -/
def side (g : MVarId) : PolyM Bool := g.withContext do
  if (← get).hard.contains g then return false
  modify fun s => { s with hard := s.hard.insert g }
  let fs := (← known).filter fun f => f.head != ``Poly
  briefly briefHeartbeats do
    let (xs, g) ← g.intros
    g.withContext do
      let mut hs := fs.map fun f => (f.pf, f.ty)
      if let some x := xs[0]? then hs := hs ++ (← (← heldAt fs (.fvar x)).flatMapM (spread ·))
      for x in xs do if ← isProof (.fvar x) then hs := hs ++ (← spread (.fvar x))
      let mut g ← g.replaceTargetDefEq (← tidy (← g.getType))
      if ← briefly briefHeartbeats (search hs g 0) then return
      for (h, t) in hs.reverse do
        if let some (_, l, _) := t.eq? then if l.isProj then
          if let some r ← observing? do g.rewrite (← g.getType) h then g ← g.replaceTargetEq r.eNew r.eqProof
      search hs g sideDepth

end QL.PolyTac

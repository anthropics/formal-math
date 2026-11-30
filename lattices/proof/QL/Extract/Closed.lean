/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Extract.Command

/-! # The check `#named`

Named programs and constants are closed data: unfolding the definitions, proofs and types apart, reaches no axiom (above
all `Classical.choice`) and no opaque constant outside Lean's own libraries. A search that ends by a proof (`Nat.find`)
passes. -/

namespace QL.Named

open Lean Elab Command Meta

/-- Names and terms found to be data; those refused, with the chain of names that leads to the reason. -/
structure Seen where
  names : NameSet := {}
  terms : Std.HashSet Expr := {}
  refused : NameMap (List Name) := {}

/-- The walk throws the chain of names that leads to a refusal. -/
abbrev WalkM := ExceptT (List Name) (StateRefT Seen MetaM)

/-- Whether `c` is declared in one of Lean's own libraries. -/
def ofLean (env : Environment) (c : Name) : Bool :=
  (env.getModuleIdxFor? c).any fun i => [`Init, `Std, `Lean].contains env.header.modules[i.toNat]!.module.getRoot

/-- A proof, a type or a family of types, or `Erased.mk a`, which consists of a predicate and a proof. -/
def erased (e : Expr) : MetaM Bool := pure (e.isAppOfArity `Erased.mk 2) <||> isProof e <||> isTypeFormer e

mutual

/-- Walks through the parts of `e` that have a value at run time. -/
partial def enter (e : Expr) : WalkM Unit := do
  if e.isSort || e.isLit || e.isFVar || (← get).terms.contains e then return
  unless ← erased e do
    match e with
    | .const n _ => visit n
    | .mdata _ b | .proj _ _ b => enter b
    | .app .. => enter e.getAppFn; e.getAppArgs.forM enter
    | .letE n t v b _ => enter v; withLetDecl n t v fun x => enter (b.instantiate1 x)
    | .lam .. => lambdaTelescope e fun _ b => enter b
    | _ => pure ()
  modify fun s => { s with terms := s.terms.insert e }

/-- Accepts a definition whose value is closed data. -/
partial def visit (n : Name) : WalkM Unit := do
  if (← get).names.contains n then return
  if let some chain := (← get).refused.find? n then throwThe (List Name) chain
  let refuse (chain : List Name) : WalkM Unit := do
    modify fun s => { s with refused := s.refused.insert n (chain ++ [n]) }
    throwThe (List Name) (chain ++ [n])
  match (← getEnv).find? n with
  | some (.defnInfo d) =>
    unless ← d.value.getUsedConstants.allM fun c => tryCatchThe (List Name) (visit c *> pure true) fun _ =>
      pure false do
      tryCatchThe (List Name) (withLCtx {} {} (enter d.value)) refuse
  | some (.thmInfo _) => refuse []
  | some (.axiomInfo _) | none => refuse []
  | some (.opaqueInfo _) => unless ofLean (← getEnv) n do refuse []
  | _ => pure ()
  modify fun s => { s with names := s.names.insert n }

end

/-- The reason for which a name is not closed data. -/
def judge (n : Name) : StateRefT Seen MetaM (Option MessageData) := do
  if ← erased (← mkConstWithLevelParams n) then return m!"{n} is a proof or a type"
  if let .error chain ← (visit n).run then return m!"{n} reaches {chain}"
  return none

/-- Whether the values of the type `T` are finite objects, or functions to such: numbers, texts, programs. -/
partial def finite (T : Expr) (seen : List Name := []) : MetaM Bool :=
  forallTelescopeReducing T (whnfType := true) fun _ T => do
    if T.getAppFn.isFVar || T.isSort && !T.isProp then return true
    if T.isAppOfArity ``Quot 2 then return ← finite (T.getArg! 0) seen
    let .const c us := T.getAppFn | return false
    let some (.inductInfo i) := (← getEnv).find? c | return false
    if c == ``Real then return false
    if seen.contains c then return ← T.getAppArgs.allM fun a => notM (isType a) <||> finite a seen
    i.ctors.allM fun k => do
      let K ← instantiateForall (← inferType (mkConst k us)) T.getAppArgs[:i.numParams]
      forallTelescope K fun xs _ => xs.allM fun x => isProof x <||> do finite (← inferType x) (c :: seen)

/-- Whether the values of the type `T` contain programs. -/
partial def hasProg (T : Expr) (seen : List Name := []) : MetaM Bool :=
  forallTelescopeReducing T (whnfType := true) fun _ T => do
    let .const c us := T.getAppFn | return false
    let some (.inductInfo i) := (← getEnv).find? c | return false
    if c == ``Crypto.Prog then return true
    if seen.contains c then return ← T.getAppArgs.anyM fun a => isType a <&&> hasProg a seen
    i.ctors.anyM fun k => do
      let K ← instantiateForall (← inferType (mkConst k us)) T.getAppArgs[:i.numParams]
      forallTelescope K fun xs _ => xs.anyM fun x => do hasProg (← inferType x) (c :: seen)

/-- The functions that the statement `T` applies to extracted data. -/
def onData (T : Expr) : MetaM NameSet := do
  let env ← getEnv
  let out ← IO.mkRef {}
  (← zetaReduce T).forEach fun e => do
    let .app f a := e | return
    let .const c _ := f.getAppFn | return
    if a.getUsedConstants.any fun k => isData k || leads env isData k then out.modify (·.insert c)
  out.get

/-- Whether `T` is a type of numbers, or of functions from numbers to numbers. -/
def numeric (T : Expr) : MetaM Bool :=
  forallTelescope T fun xs T => pure (keptType T) <&&> xs.allM fun x => return keptType (← inferType x)

/-- What a theorem, a structure or a predicate says. -/
def statements : ConstantInfo → MetaM (List Expr)
  | .inductInfo i => i.ctors.mapM fun k => return (← getConstInfo k).type
  | .defnInfo d => pure [d.value]
  | info => pure [info.type]

/-- The definitions of data in this file, and the functions of `QL` with finite values that its statements mention,
except the noncomputable ones that give no program, are not applied to extracted data and are not numeric. -/
def subjects : MetaM NameSet := do
  let env ← getEnv
  let mut out : NameSet := {}
  for (n, info) in env.constants.map₂.toList do
    unless (← findDeclarationRanges? n).isSome do continue
    unless ← erased (← mkConstWithLevelParams n) do
      out := out.insert n
      continue
    for T in ← statements info do
      let applied ← onData T
      for c in T.getUsedConstants do
        let some (.defnInfo d) := env.find? c | continue
        if below env `QL c && !(← erased (← mkConstWithLevelParams c)) && (← finite d.type) &&
            (!isNoncomputable env c || applied.contains c || (← hasProg d.type) || (← numeric d.type)) then
          out := out.insert c
  return out

/-- `#named A… control C…`, at the end of a file: its `subjects` and the `A` are closed data, read off complete proofs;
the `C` are refused. It lists
the definitions outside Lean's own libraries whose compiled code is not their value, and the opaque constants met. -/
elab "#named" ps:(ppSpace ident)* cs:group(" control " ident*)? : command => unlimited do
  let cs ← (cs.elim #[] (·.raw[1].getArgs)).mapM fun c => realizeGlobalConstNoOverloadWithInfo c
  let ps ← ps.mapM fun p => realizeGlobalConstNoOverloadWithInfo p
  let inTest := (filePrefix (← getEnv)).isAnonymous
  let all := ps ++ (← subjects).toArray.filter fun c => !(inTest && cs.contains c)
  let walk : StateRefT Seen MetaM Unit := do
    for p in all do if let some r ← judge p then logError r
    for c in cs do if (← judge c).isNone then logError m!"the control {c} was accepted"
  let (_, s) ← walk.run {}
  let env ← getEnv
  for n in s.names do
    if isData n && (env.find? (n.getPrefix ++ `xby)).any fun i => (i.value? (allowOpaque := true)).any (·.hasSorry) then
      logError m!"the data of {n.getPrefix} are read off an incomplete proof"
  let replaced := s.names.toList.filter fun n => !ofLean env n &&
    ((Compiler.getImplementedBy? env n).isSome || isExtern env n || (Compiler.CSimp.ext.getState env).map.contains n)
  let closed := s.names.toList.filter fun n => env.find? n matches some (.opaqueInfo _)
  logInfo m!"{all.qsort Name.lt} pass ({s.names.size} names); replaced in compiled code: \
    {replaced.toArray.qsort Name.lt}; opaque in Lean's libraries: {closed.toArray.qsort Name.lt}"

end QL.Named

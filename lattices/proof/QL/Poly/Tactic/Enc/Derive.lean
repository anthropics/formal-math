/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Tactic.Enc.Injective
public import QL.Poly.Tactic.Derive
public import Lean.Elab.Deriving.Util

/-! # Encodings and their rules are generated

`deriving Enc` and `derive_enc T` encode a structure as the tuple of its data; `@[fields]` on an instance
`⟨fun x => enc (t₁, …, tₙ)⟩` generates `T.poly_f`, `T.polyU_f`, `T.poly_of`, `T.leafCount_eq` and `Enc.Injective T`. -/

public meta section

namespace QL.EncDerive

open Lean Meta Elab Terms PolyTac

/-- The name of the part of `x` that `t` shows. -/
def partName (x t : Expr) : MetaM (Option String) := do
  if t.isFVar && t != x then return some (← t.fvarId!.getUserName).eraseMacroScopes.toString
  let some s := t.find? fun s => s.isApp && s.appArg! == x || s.isProj && s.projExpr! == x | return none
  match s with
  | .proj S k _ => return some (getStructureFields (← getEnv) S)[k]!.toString
  | _ => return s.getAppFn.constName?.map (·.getString!)

/-- The rules for an encoding as a tuple. -/
def tupleRules (base : Name) (us : List Name) (ps : Array Expr) (T inst : Expr) : MetaM Unit :=
  withLocalDeclD `x T fun x => do
  let some e ← unfoldEnc (mkEnc T inst x) | throwError "fields: cannot see the encoding"
  let lhs := mkLeafCount T inst x
  addRule (base ++ `leafCount_eq) us (ps.push x) (← mkEq lhs (← sizes e)) (← mkEqRefl lhs) (← `(attr| size))
  withLocalDecl `Γ .implicit (.const ``Ctx []) fun Γ => do
  families Γ (ps.push x) fun qs fam => do
    let poly (l : Expr) : MetaM Expr := do
      computed Γ fam (← if l.isAppOf ``Enc.enc then pure l else mkAppM ``Enc.enc #[l])
    let whole ← poly (mkEnc T inst x)
    let ls := (← leaves e).toArray.filter (·.1.hasFVar)
    let mut seen : NameSet := {}
    let mut hyps : Array (Name × (Array Expr → MetaM Expr)) := #[]
    for (l, way) in ls do
      let t := l.appArg!
      let u? ← counted? t
      let s := (← partName x (u?.elim t (·.1))).getD "part"
      let mut n := base.str ((if u?.isSome then "polyU_" else "poly_") ++ s)
      if seen.contains n then n := n.appendIndexAfter seen.size
      seen := seen.insert n
      hyps := hyps.push (Name.mkSimple ("h" ++ s), fun _ => poly l)
      withLocalDeclD `h whole fun h => do
        let pf ← follow way Γ (← fam e) h
        let attr ← if x.occurs l then some <$> `(attr| poly) else pure none
        match u? with
        | none => addRule n us (#[Γ] ++ qs.push h) (← poly l) pf attr
        | some (k, a?) =>
          let pf ← a?.elim (pure pf) fun a => do
            let nil ← mkEq (← mkAppM ``Enc.enc #[a]) (.const ``BinaryTree.nil [])
            mkAppOptM ``Poly.un_of_replicate #[Γ, none, none, a, ← fam k,
              ← mkExpectedTypeHint (← mkEqRefl (.const ``BinaryTree.nil [])) nil, pf]
          addRule n us (#[Γ] ++ qs.push h) (mkApp2 (.const ``PolyU []) Γ (← fam k)) pf attr
    withLocalDeclsD hyps fun hs => do
      let proof ← assemble Γ fam (fun _ way => (ls.findIdx? (·.2 == way)).map (hs[·]!)) e
      addThm (base ++ `poly_of) us (#[Γ] ++ qs ++ hs) whole proof

/-- The rules for the encoding `decl`. -/
def rules (decl : Name) : MetaM Unit := withoutExporting do
  let c ← getConstInfo decl
  let us := c.levelParams
  forallTelescope c.type fun ps ty => do
  let T := ty.appArg!
  let inst := mkAppN (.const decl (us.map .param)) ps
  let some ind := T.getAppFn.constName? | throwError "fields: the type must be a constant"
  let env ← getEnv
  let base := if isPrivateName decl then mkPrivateName env (privateToUserName ind) else ind
  let ctors (T : Expr) : List Name := if let some (.inductInfo v) := env.find? (headName T) then v.ctors else []
  let bs ← ps.mapM fun p => return (p.fvarId!, if (← isClass? (← inferType p)).isSome then .instImplicit else .implicit)
  withNewBinderInfos bs do
    if (ctors T).length ≤ 1 then tupleRules base us ps T inst else
      withCases T inst (ctors T) fun cs => do
        cs.forM (ctorRules base us ps T inst)
        sizeRule base us ps T inst cs
        discard <| observing? do splitRule base us ps T inst cs; recRule base us ps T cs
    injInstance base us ps do
      let shown ← whnfD T
      proveInj T shown inst (ctors shown)

initialize registerBuiltinAttribute {
  name := `fields
  descr := "generate the rules for an encoding as a tuple"
  applicationTime := .afterCompilation
  add := fun decl _ _ => (rules decl).run' }

/-- The tuple of the terms `ts`. -/
def tupleStx (ts : Array Term) : TermElabM Term :=
  if ts.isEmpty then `(()) else ts.pop.foldrM (fun a b => `(($a, $b))) ts.back!

/-- The tuple of the data of the structure `n`, with the encodings that it uses. -/
def tupleCode (n : Name) (x : Expr) : TermElabM (Array Expr × Term) := do
  let fs ← (getStructureFields (← getEnv) n).filterM fun f => do
    let p ← mkProjection x f
    return !(← isProof p) && (← isClass? (← inferType p)).isNone
  let es ← fs.mapM fun f => do synthInstance (mkApp (.const ``Enc []) (← inferType (← mkProjection x f)))
  return (es, ← `(fun x => enc $(← tupleStx (← fs.mapM fun f => `(x.$(mkIdent f))))))

/-- The number of the constructor, in unary, and the tuple of its arguments. -/
def taggedCode (ind : InductiveVal) (ps : Array Expr) : TermElabM (Array Expr × Term) := do
  let mut es := #[]
  let mut alts := #[]
  for c in ind.ctors, k in [0:ind.ctors.length] do
    let ty ← instantiateForall (← getConstInfo c).type ps
    let found ← forallTelescope ty fun args _ =>
      args.mapM fun a => do synthInstance (mkApp (.const ``Enc []) (← inferType a))
    let xs ← found.mapM fun _ => mkIdent <$> mkFreshUserName `a
    let holes ← ps.mapM fun _ => `(_)
    es := es ++ found
    alts := alts.push (← `(Parser.Term.matchAltExpr|
      | @$(mkCIdent c) $holes* $xs* => BinaryTree.cons (BinaryTree.ofUnary $(quote k)) (enc $(← tupleStx xs))))
  return (es, ← `(fun $alts:matchAlt*))

open Command Deriving in
/-- A structure is encoded as the tuple of its data, another type constructor by constructor. -/
def deriveEnc (n : Name) : CommandElabM Unit := do
  let ind ← getConstInfoInduct n
  let cmd ← liftTermElabM <| forallTelescope ind.type fun ps _ => do
    let T := mkAppN (.const n (ind.levelParams.map .param)) ps
    let names ← ps.mapM (·.fvarId!.getUserName)
    let mut cands := #[]
    for p in ps, a in names do
      for c in [``Enc, ``Enumeration] do
        if (← getEnv).contains c then
          if let some d ← forallTelescopeReducing (← inferType p) fun ys t => do
              unless t.isSort && t.sortLevel! == 1 do return none
              let ys' ← ys.mapM fun _ => mkIdent <$> mkFreshUserName `y
              let stx ← `(@$(mkCIdent c) ($(mkIdent a) $ys'*))
              let stx ← if ys.isEmpty then pure stx else `(∀ $ys'*, $stx)
              return some (← mkForallFVars ys (mkApp (.const c []) (mkAppN p ys)), stx) then
            cands := cands.push d
    withLocalDecls (cands.map fun d => (`inst, .instImplicit, fun _ => pure d.1)) fun js =>
      withLocalDeclD `x T fun x => do
      let (es, code) ← if ind.ctors.length == 1 then tupleCode n x else taggedCode ind ps
      let used := (js.zip cands).filterMap fun (j, d) => if es.any (·.containsFVar j.fvarId!) then some d.2 else none
      let bs : TSyntaxArray ``Parser.Term.bracketedBinder :=
        (← mkImplicitBinders names).map (⟨·⟩) ++ (← used.mapM fun d => `(bracketedBinder| [$d]))
      let ty ← mkInductiveApp ind names
      let env ← getEnv
      let id := mkIdent (`_root_ ++ privateToUserName n ++ `instEnc)
      let vis ← if isPrivateName n then some <$> `(Parser.Command.visibility| private) else pure none
      if es.any (·.getUsedConstants.any (isNoncomputable env)) then
        `(@[fields] $[$vis:visibility]? noncomputable instance $id:ident $bs:bracketedBinder* : Enc $ty := ⟨$code⟩)
      else `(@[fields] $[$vis:visibility]? instance $id:ident $bs:bracketedBinder* : Enc $ty := ⟨$code⟩)
  elabCommand cmd

initialize registerDerivingHandler ``Enc fun ns => do
  unless ← ns.allM fun n => return !(← getConstInfoInduct n).isRec do return false
  ns.forM deriveEnc; return true

/-- The encoding of the type `n` that is declared already. -/
def declared? (n : Name) : MetaM (Option Name) := do
  let env ← getEnv
  return (instanceExtension.getState env).instanceNames.toList.findSome? fun (c, _) => do
    let ty := (← env.find? c).type.getForallBody
    if ty.isAppOfArity ``Enc 1 && ty.appArg!.isAppOf n then some c else none

/-- `derive_enc T U`: `deriving Enc` for types that are declared elsewhere; the rules alone if they are encoded. -/
elab "derive_enc " ids:ident+ : command => do
  for i in ids do
    let n ← Command.liftCoreM (realizeGlobalConstNoOverloadWithInfo i)
    match ← Command.liftTermElabM (declared? n) with
    | some c => Command.liftTermElabM (rules c)
    | none => deriveEnc n

end QL.EncDerive

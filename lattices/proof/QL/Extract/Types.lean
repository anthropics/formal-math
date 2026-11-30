/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Lean
import PaperDetails.Common.Mixtures
import PaperDefs.Common.Programs
import PaperDetails.Common.Calls
import PaperDetails.Common.Closeness
import QLMeta.Terms
import QL.Witness.Attr
import QL.Witness.Basic
import PaperDetails.Common.PPT

/-! # Statements with their data put in

A type *carries data* if it is built from `DEx` by `∧`, `∃`, `∀`, definitions and structures of this library. For such a
type `A`: `dataType A`, a closed type, and `byType A d`, the statement `A` with the witnesses `d` put in. -/

namespace QL.Named

open Lean Meta Terms

/-- How a bound variable enters the data. -/
inductive Role
  /-- it carries data, which become an argument -/
  | data
  /-- it is a number, a tree, a program or a family of programs, and an argument itself -/
  | kept
  /-- the data may not depend on it -/
  | dropped
  deriving BEq, Inhabited

/-- What the translation has found so far. -/
structure Info where
  /-- the data type of the constants that have been looked at -/
  types : NameMap (Option Expr) := {}
  /-- for a translated theorem, its data as a function of the arguments of its `By` form -/
  used : NameMap Expr := {}
  /-- the theorems that could not be read, with the reason -/
  failed : NameMap MessageData := {}
  /-- the theorems for which nothing is declared: those that could not be read, and those that use them -/
  unread : NameSet := {}
  /-- how often such a theorem has been met in a proof -/
  gaps : Nat := 0
  /-- the theorems on which a rule rests -/
  rests : NameMap NameSet := {}
  /-- how often the value of a definition runs its arguments, and whether it has a loop -/
  profile : NameMap (Array Nat × Bool) := {}
  /-- the data of hypotheses that do not just give a value -/
  routines : FVarIdSet := {}
  /-- for the constants that have been met, the roles of their arguments -/
  roles : NameMap (Option (Array (Role × Bool))) := {}
  /-- the calls of rules that have been translated in this reading of a proof -/
  calls : Std.HashMap Expr (Expr × Expr) := {}
  /-- the rule whose proof is being read -/
  reading : Name := .anonymous
  /-- for a rule, the facts of its proof that are held -/
  held : NameMap NameSet := {}
  /-- the forms `xheld` of rules that do not exist -/
  unheld : NameSet := {}

/-- The monad of the translation. -/
abbrev M := StateRefT Info MetaM

/-- Whether `n` is the name of extracted data. -/
def isData (n : Name) : Bool := n.isStr && n.getString! == "xdata"

/-- Whether `n` is the name of a rule that has been made a subroutine. -/
def isCore (n : Name) : Bool := n.isStr && n.getString! == "xcore"

/-- Whether `n` is the name of a rule in the form that computes some arguments first. -/
def isHeld (n : Name) : Bool := n.isStr && n.getString!.startsWith "xheld"

/-- The name by which a file mentions the declaration `s` made for `c`. -/
def short (c s : Name) : Name := (if isPrivateName c then c.replacePrefix `_private `QL.priv else c) ++ s

/-- What a file of `QL/Named` declares begins with the name of the file, so that all files can be imported together. -/
def filePrefix (env : Environment) : Name :=
  if (`QL.Named).isPrefixOf env.mainModule then env.mainModule else .anonymous

/-- The name of the declaration `s` made for `c`: beside the `By` or `xby` that is there already, else a new one. -/
def aux {m : Type → Type} [Monad m] [MonadEnv m] (c s : Name) : m Name := do
  let env ← getEnv
  let lead := if s == `forget || s == `recall then `By else if s == `xdata || s == `xsame then `xby else s
  if let made :: _ := getAliases env (short c lead) false then return made.getPrefix ++ s
  return if (filePrefix env).isPrefixOf c then short c s else filePrefix env ++ short c s

/-- `A` without redexes and annotations at the head, and with the definitions `@[extract_unfold]` unfolded. -/
partial def norm (A : Expr) : CoreM Expr := do
  let B := A.headBeta.cleanupAnnotations
  if B != A then return ← norm B
  let .const c us := A.getAppFn | return A
  unless unfoldAttr.hasTag (← getEnv) c do return A
  let v ← instantiateValueLevelParams (← getConstInfo c) us
  if A.getAppNumArgs == v.getNumHeadLambdas then norm (v.beta A.getAppArgs) else return A

/-- Numbers, bits and trees: a variable of such a type is an argument of the data. -/
def keptType (t : Expr) : Bool := [``Nat, ``Int, ``Rat, ``Bool, ``BinaryTree].any t.isConstOf

attribute [extract_program] Cryptography.Code

/-- Whether `t` is one of the types `ps` of programs. -/
def programs (ps : NameSet) (t : Expr) : Bool := t.constName?.any ps.contains

/-- Types that are made of programs and numbers by functions, pairs and lists. -/
partial def plain (ps : NameSet) (t : Expr) : Bool :=
  if t.isArrow then plain ps t.bindingDomain! && plain ps t.bindingBody! else
    keptType t || programs ps t || t.isAppOf ``Fin && !t.hasFVar ||
      [``Prod, ``List].any t.isAppOf && t.getAppArgs.all (plain ps)

/-- A variable is an argument of the data if it is a number, a bit or a tree, or a program, a record or a family of
programs. -/
def keptVar (t : Expr) : CoreM Bool := do
  let ps := programExt.getState (← getEnv)
  return keptType t || (t.find? (programs ps)).isSome && plain ps t

/-- The universe of a type of data: functions of given programs are large. -/
def dataLevel (D : Expr) : CoreM Level :=
  return if (D.find? (programs (programExt.getState (← getEnv)))).isSome then 1 else 0

/-- The type of pairs of data. -/
def mkProd (a b : Expr) : CoreM Expr := return mkApp2 (mkConst ``Prod [← dataLevel a, ← dataLevel b]) a b

/-- The product of the types, if there are any. -/
def prodOf : List Expr → CoreM (Option Expr)
  | [] => pure none
  | [a] => pure a
  | a :: l => do (← prodOf l).mapM (mkProd a)

/-- The types of the fields of a structure, at the term `e`. -/
def fieldTypes (S : Name) (e : Expr) : MetaM (Array (Expr × Expr)) := do
  let n := (getStructureFields (← getEnv) S).size
  (Array.range n).mapM fun i => do let p := Expr.proj S i e; return (p, ← inferType p)

/-- For a predicate `J` that is marked `extract_sound`, with `J.sound : J xs → A`: the statement `A` for the proof
`e` of `J xs`. -/
def soundTo (J : Name) (xs : Array Expr) (e : Expr) : MetaM (Option Expr) := do
  unless soundAttr.hasTag (← getEnv) J do return none
  inferType (mkAppN (mkConst (J ++ `sound)) (xs.push e))

mutual

/-- The type of the data that a proof of `A` carries, if it carries any. -/
partial def dataType (A : Expr) : M (Option Expr) := do
  let A ← norm A
  match A with
  | .forallE n T b bi =>
    withLocalDecl n bi T fun x => do
      let some r ← dataType (b.instantiate1 x) | return none
      if let some d ← dataType T then return some (← mkArrow d r)
      if ← keptVar T then return some (← mkArrow T r) else return some r
  | .letE _ _ v b _ => dataType (b.instantiate1 v)
  | _ =>
    let .const c _ := A.getAppFn | return none
    let args := A.getAppArgs
    if c == ``And then return ← prodOf ([← dataType args[0]!, ← dataType args[1]!].filterMap id)
    if c == ``Exists then return ← withLocalDeclD `x args[0]! fun x => dataType (mkApp args[1]! x)
    if c == ``DEx then
      return ← prodOf (args[0]! :: (← withLocalDeclD `x args[0]! fun x => dataType (mkApp args[1]! x)).toList)
    constData c

/-- The type of the data of a definition or a structure of this library. -/
partial def constData (c : Name) : M (Option Expr) := do
  if let some r := (← get).types.find? c then return r
  unless ours c do return none
  modify fun s => { s with types := s.types.insert c none }
  let info ← getConstInfo c
  let r ← forallTelescopeReducing info.type fun xs s => do
    unless s.isSort do return none
    match info with
    | .defnInfo v => dataType (v.value.beta xs)
    | .inductInfo _ =>
      withLocalDeclD `e (mkAppN (mkConst c (info.levelParams.map mkLevelParam)) xs) fun e => do
        if let some A ← soundTo c xs e then return ← dataType A
        unless isStructure (← getEnv) c do return none
        return ← prodOf ((← (← fieldTypes c e).mapM fun (_, t) => dataType t).toList.filterMap id)
    | _ => return none
  if let some d := r then if d.hasFVar then throwError "the data of {c} depend on its arguments: {d}"
  modify fun s => { s with types := s.types.insert c r }
  return r

end

/-- How a variable of type `T` enters the data. -/
def role (T : Expr) : M Role := do
  if (← dataType T).isSome then return .data
  return if ← keptVar T.cleanupAnnotations then .kept else .dropped

/-- The first component of a pair. -/
def fst (d : Expr) : Expr := if d.isAppOfArity ``Prod.mk 4 then d.getArg! 2 else .proj ``Prod 0 d
/-- The second component of a pair. -/
def snd (d : Expr) : Expr := if d.isAppOfArity ``Prod.mk 4 then d.getArg! 3 else .proj ``Prod 1 d

/-- Part `i` of `n` of a tuple. -/
def part (d : Expr) (i n : Nat) : Expr := Id.run do
  let mut d := d
  for _ in [0:i] do d := snd d
  return if i + 1 < n then fst d else d

/-- The tuple of terms that are given with their types, and its type. -/
def tuple : List (Expr × Expr) → CoreM (Expr × Expr)
  | [] => pure default
  | [a] => pure a
  | (a, α) :: l => do
    let (b, β) ← tuple l
    return (mkApp4 (mkConst ``Prod.mk [← dataLevel α, ← dataLevel β]) α β a b, ← mkProd α β)

/-- Part `i` of `n` of a proof of a conjunction. -/
def andPart (p : Expr) (i n : Nat) : Expr := Id.run do
  let mut p := p
  for _ in [0:i] do p := .proj ``And 1 p
  return if i + 1 < n then .proj ``And 0 p else p

/-- The proof of a conjunction from proofs that are given with their statements, and its statement. -/
def andIntro : List (Expr × Expr) → Expr × Expr
  | [] => (mkConst ``True.intro, mkConst ``True)
  | [a] => a
  | (a, α) :: l => let (b, β) := andIntro l; (mkApp4 (mkConst ``And.intro) α β a b, mkAnd α β)

/-- Declares `d`, with its name without `filePrefix` as an alias; a failure of the compiler is reported later, as data
that are not computable. What the kernel rejects is not left behind as an axiom. -/
def add (d : Declaration) (compile := false) : MetaM Unit := do
  let before ← getEnv
  tryCatchRuntimeEx (addDecl d) fun e => do setEnv before; throw e
  let file := filePrefix (← getEnv)
  for n in d.getTopLevelNames do
    if !file.isAnonymous && file.isPrefixOf n then modifyEnv (addAlias · (n.replacePrefix file .anonymous) n)
  if compile then try compileDecl d (logErrors := false) catch _ => pure ()

/-- Declares the definition `n` with the value `v`. -/
def addDef (n : Name) (us : List Name) (v : Expr) (compile := false) : MetaM Unit := do
  let t ← instantiateMVars (← inferType v)
  add (.defnDecl (← mkDefinitionValInferringUnsafe n us t v (.regular (getMaxHeight (← getEnv) v + 1)))) compile

/-- Declares the theorem `n : t` with the proof `v`. -/
def addTheorem (n : Name) (us : List Name) (t v : Expr) : MetaM Unit :=
  add (.thmDecl { name := n, levelParams := us, type := t, value := v })

/-- The statement that `P` holds of some data of the type `D`. -/
def someData (D P : Expr) : CoreM Expr := return mkApp2 (mkConst ``Exists [(← dataLevel D).succ]) D P

/-- A proof of `goal` from `p : someData D P`; `k` gets the data and the proof that `P` holds of them. -/
def obtain (D P p goal : Expr) (k : Expr → Expr → M Expr) : M Expr :=
  withLocalDeclD `d D fun d => withLocalDeclD `h (P.beta #[d]) fun h => do
    return mkApp5 (mkConst ``Exists.elim [(← dataLevel D).succ]) D P goal p (← mkLambdaFVars #[d, h] (← k d h))

mutual

/-- The statement `A` with the data `d`; `e` is the term of type `A` if `A` is not a proposition. -/
partial def byType (A d : Expr) (e : Expr := default) : M Expr := do
  let A ← norm A
  match A with
  | .forallE n T b bi =>
    withLocalDecl n bi T fun x => do
      let b := b.instantiate1 x
      match ← role T with
      | .dropped => mkForallFVars #[x] (← byType b d)
      | .kept => mkForallFVars #[x] (← byType b (mkApp d x).headBeta)
      | .data =>
        withLocalDeclD `d (← dataType T).get! fun dx => do
        withLocalDeclD `h (← byType T dx x) fun hx => do
          let r ← byType b (mkApp d dx).headBeta
          if ← isProp T then
            let r ← if x.occurs r then pure (r.replaceFVar x (← forget T dx hx)) else pure r
            return mkAnd A (← mkForallFVars #[dx, hx] r)
          else return mkAnd A (← mkForallFVars #[x, dx, hx] r)
  | .letE _ _ v b _ => byType (b.instantiate1 v) d e
  | _ =>
    let .const c us := A.getAppFn | return A
    let args := A.getAppArgs
    if c == ``And then
      match ← dataType args[0]!, ← dataType args[1]! with
      | some _, some _ => return mkAnd (← byType args[0]! (fst d)) (← byType args[1]! (snd d))
      | some _, none => return mkAnd (← byType args[0]! d) args[1]!
      | none, some _ => return mkAnd args[0]! (← byType args[1]! d)
      | none, none => return A
    if c == ``Exists then
      return ← withLocalDeclD `x args[0]! fun x => do
        return mkApp2 A.getAppFn args[0]! (← mkLambdaFVars #[x] (← byType (mkApp args[1]! x) d))
    if c == ``DEx then
      if (← withLocalDeclD `x args[0]! fun x => dataType (mkApp args[1]! x)).isNone then
        return (mkApp args[1]! d).headBeta
      return ← byType (mkApp args[1]! (fst d)) (snd d)
    if (← constData c).isNone then return A
    unless ← isProp A do if let some A' ← unfoldDefinition? A then return ← byType A' d e
    declareBy c
    let r := mkAppN (mkConst (← aux c `By) us) args
    return if ← isProp A then mkApp r d else mkApp2 r e d

/-- A proof of `A` from a proof `h` of `byType A d`. -/
partial def forget (A d h : Expr) : M Expr := do
  let A ← norm A
  let some _ ← dataType A | return h
  match A with
  | .forallE n T b bi =>
    match ← role T with
    | .data => return .proj ``And 0 h
    | r => withLocalDecl n bi T fun x => do
      mkLambdaFVars #[x] (← forget (b.instantiate1 x) (if r == .kept then (mkApp d x).headBeta else d) (mkApp h x))
  | .letE _ _ v b _ => forget (b.instantiate1 v) d h
  | _ =>
    let .const c us := A.getAppFn | return h
    let args := A.getAppArgs
    if c == ``And then
      let two := (← dataType args[0]!).isSome && (← dataType args[1]!).isSome
      return mkApp4 (mkConst ``And.intro) args[0]! args[1]!
        (← forget args[0]! (if two then fst d else d) (.proj ``And 0 h))
        (← forget args[1]! (if two then snd d else d) (.proj ``And 1 h))
    if c == ``Exists then
      return ← withLocalDeclD `x args[0]! fun x => do
        let t ← byType (mkApp args[1]! x) d
        withLocalDeclD `h t fun hx => do
          let f ← mkLambdaFVars #[x, hx] (← forget (mkApp args[1]! x) d hx)
          return mkApp5 (mkConst ``Exists.imp A.getAppFn.constLevels!) args[0]! (← mkLambdaFVars #[x] t) args[1]! f h
    if c == ``DEx then
      if (← withLocalDeclD `x args[0]! fun x => dataType (mkApp args[1]! x)).isNone then
        return mkApp4 (mkConst ``DEx.intro) args[0]! args[1]! d h
      return mkApp4 (mkConst ``DEx.intro) args[0]! args[1]! (fst d) (← forget (mkApp args[1]! (fst d)) (snd d) h)
    declareBy c
    return mkApp2 (mkAppN (mkConst (← aux c `forget) us) args) d h

/-- `byType A` as a predicate on data. -/
partial def byPred (A : Expr) : M Expr := do
  withLocalDeclD `d (← dataType A).get! fun d => return (← mkLambdaFVars #[d] (← byType A d)).eta

/-- The converse of `forget`: from a proof `h` of `A`, a proof that `byType A d` holds for some `d`. It fails if the data
stand behind a `∀` on whose variable they may not depend, or behind a hypothesis with data. -/
partial def recall (A h : Expr) : M Expr := do
  let A ← norm A
  let D := (← dataType A).get!
  let P ← byPred A
  let goal ← someData D P
  let intro := mkApp4 (mkConst ``Exists.intro goal.getAppFn.constLevels!) D P
  let inside (B p : Expr) (k : Expr → Expr → M Expr) : M Expr := do
    obtain (← dataType B).get! (← byPred B) (← recall B p) goal k
  match A with
  | .forallE n T b bi =>
    unless (← role T) == .kept do throwError "no data for all values at once"
    withLocalDecl n bi T fun x => do
      let each ← mkLambdaFVars #[x] (← recall (b.instantiate1 x) (mkApp h x))
      mkExpectedTypeHint (← mkAppM ``Classical.axiomOfChoice #[each]) goal
  | .letE _ _ v b _ => recall (b.instantiate1 v) h
  | _ =>
    let c := A.getAppFn.constName!
    let args := A.getAppArgs
    if c == ``And then
      let side (i : Nat) (k : Option Expr → Expr → Expr → M Expr) : M Expr := do
        if (← dataType args[i]!).isNone then return ← k none (.proj ``And i h) args[i]!
        inside args[i]! (.proj ``And i h) fun d p => do k d p (← inferType p)
      return ← side 0 fun d p s => side 1 fun d' p' s' => do
        let ds ← ([d, d'].filterMap id).mapM fun d => return (d, ← inferType d)
        return intro (← tuple ds).1 (andIntro [(p, s), (p', s')]).1
    if c == ``Exists || c == ``DEx then
      return ← withLocalDeclD `w args[0]! fun w => withLocalDeclD `h (mkApp args[1]! w).headBeta fun hw => do
        let B := mkApp args[1]! w
        let r ← if c == ``Exists then
            inside B hw fun d p => do
              let Q := (← byType A d).appArg!
              return intro d (mkApp4 (mkConst ``Exists.intro A.getAppFn.constLevels!) args[0]! Q w p)
          else if let some D' ← dataType B then
            inside B hw fun d p => return intro (← tuple [(w, args[0]!), (d, D')]).1 p
          else pure (intro w hw)
        return mkApp5 (mkConst (mkRecName c) A.getAppFn.constLevels!) args[0]! args[1]!
          (.lam `h A (goal.liftLooseBVars 0 1) .default) (← mkLambdaFVars #[w, hw] r) h
    declareBy c
    let n ← aux c `recall
    unless (← getEnv).contains n do throwError "the data of {c} cannot be recalled"
    return mkApp (mkAppN (mkConst n A.getAppFn.constLevels!) args) h

/-- Declares `c.recall` with the proof `k h` from `h : A`, if there is one; `A` is `c` at `xs`. -/
partial def declareRecall (c : Name) (xs : Array Expr) (A : Expr) (k : Expr → M Expr) : M Unit :=
  withLocalDeclD `h A fun h => do
    let some p ← (try some <$> k h catch _ => pure none) | return
    addTheorem (← aux c `recall) (← getConstInfo c).levelParams
      (← mkForallFVars (xs.push h) (← someData (← constData c).get! (← byPred A))) (← mkLambdaFVars (xs.push h) p)

/-- Declares `c.By`, and `c.forget` and `c.recall` for a proposition. -/
partial def declareBy (c : Name) : M Unit := do
  if (← getEnv).contains (← aux c `By) then return
  let info ← getConstInfo c
  let us := info.levelParams
  withLCtx {} {} <| forallTelescopeReducing info.type fun xs s => do
    let A := mkAppN (mkConst c (us.map mkLevelParam)) xs
    withLocalDeclD `d (← constData c).get! fun d => do
    let by_ := mkAppN (mkConst (← aux c `By) (us.map mkLevelParam)) xs
    if let .defnInfo v := info then
      let b := v.value.beta xs
      addDef (← aux c `By) us (← mkLambdaFVars (xs.push d) (← byType b d))
      withLocalDeclD `h (mkApp by_ d) fun h => do
        addTheorem (← aux c `forget) us (← mkForallFVars (xs ++ #[d, h]) A)
          (← mkLambdaFVars (xs ++ #[d, h]) (← forget b d h))
      declareRecall c xs A (recall b)
    else
      withLocalDeclD `e A fun e => do
        let fs ← if let some A' ← soundTo c xs e then pure #[(e, A')] else
          (← fieldTypes c e).filterM fun (_, t) => return (← dataType t).isSome
        let parts ← fs.mapIdxM fun i (p, t) => byType t (part d i fs.size) p
        if s.isProp then
          if parts.any e.occurs then throwError "a field of {c} with data depends on another field"
          addDef (← aux c `By) us (← mkLambdaFVars (xs.push d) (mkAndN (A :: parts.toList)))
          withLocalDeclD `h (mkApp by_ d) fun h => do
            addTheorem (← aux c `forget) us (← mkForallFVars (xs ++ #[d, h]) A)
              (← mkLambdaFVars (xs ++ #[d, h]) (.proj ``And 0 h))
          declareRecall c xs A fun h => do
            let parts := andIntro <| fs.toList.map fun (p, t) =>
              (if p == e then mkAppN (mkConst (c ++ `sound)) (xs.push e) else p, t)
            let (D, P) := ((← constData c).get!, ← byPred A)
            let r ← obtain D (← byPred parts.2) (← recall parts.2 parts.1) (← someData D P) fun d p => do
              return mkApp4 (mkConst ``Exists.intro [(← dataLevel D).succ]) D P d
                (andIntro [(e, A), (p, ← inferType p)]).1
            return r.replaceFVar e h
        else addDef (← aux c `By) us (← mkLambdaFVars (xs ++ #[e, d]) (mkAndN (mkConst ``True :: parts.toList)))

end

end QL.Named

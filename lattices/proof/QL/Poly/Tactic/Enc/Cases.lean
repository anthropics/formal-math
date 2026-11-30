/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Tactic.Enc.Basic

/-! # The rules for an encoding that goes by constructors -/

namespace QL

variable {Γ Δ : Ctx} {α β γ : Γ.ι → Type} [∀ i, Enc (β i)] [∀ i, Enc (γ i)] {x : ∀ i, α i}
  {F : ∀ i, α i → γ i} {φ : Δ.ι → Γ.ι}

/-- The object is `c a`, and the argument `a` is found at `v`. -/
public theorem Poly.ofCase {c : ∀ i, β i → α i} {v : Δ.ι → BinaryTree}
    (hf : Poly (Γ.ext β fun i a => x i = c i a) fun p => F p.1 (c p.1 p.2.1)) (hφ : Δ.Le Γ φ) (hv : PolyT Δ v)
    (h : ∀ j, ∃ a, x (φ j) = c (φ j) a ∧ enc a = v j) : Poly Δ fun j => F (φ j) (x (φ j)) :=
  hf.foundAt (f := fun i a => F i (c i a)) hφ hv fun j => (h j).imp fun _ e => ⟨e.1, e.2, congrArg _ e.1.symm⟩

/-- The object is `c`. -/
public theorem Poly.ofConst {c : ∀ i, α i} (hf : Poly (Γ.sub fun i => x i = c i) fun p => F p.1 (c p.1))
    (hφ : Δ.Le Γ φ) (h : ∀ j, x (φ j) = c (φ j)) : Poly Δ fun j => F (φ j) (x (φ j)) :=
  (hf.feedSub (b := fun i => F i (c i)) hφ h).congr fun j => congrArg _ (h j).symm

end QL

public meta section

namespace QL.EncDerive

open Lean Meta Terms PolyTac

/-- The encoding of a constructor with its arguments, down to the encodings of the arguments and the constants. -/
partial def spelt (e : Expr) : MetaM Expr := do
  if let some (a, b) ← node? e then return mkNode (← spelt a) (← spelt b)
  unless e.isAppOfArity ``Enc.enc 3 && !e.appArg!.isFVar do return e
  let v ← whnfD e.appArg!
  if v.isAppOf ``Prod.mk then spelt (mkApp e.appFn! v)
  else if [``Sum.inl, ``Sum.inr, ``Option.some].any v.isAppOf then spelt (← whnfD (mkApp e.appFn! v))
  else return if v.hasFVar then e else mkApp e.appFn! v

/-- Whether the subtree at `way` is a node, with its subtrees; `none` if that is not seen. -/
partial def shape? (xs : Array Expr) (e : Expr) (way : List Bool) : MetaM (Option (Option (Expr × Expr))) := do
  let e ← if e.isAppOf ``BinaryTree.cons || xs.any (e.containsFVar ·.fvarId!) then pure e else whnfD e
  match way with
  | [] => return if e.isAppOfArity ``BinaryTree.cons 2 then some (some (e.appFn!.appArg!, e.appArg!))
      else if e.isConstOf ``BinaryTree.nil then some none else none
  | b :: way =>
    unless e.isAppOfArity ``BinaryTree.cons 2 do return none
    shape? xs (if b then e.appArg! else e.appFn!.appArg!) way

/-- A constructor: its name, its arguments, and its encoding. -/
structure Case where
  name : Name
  args : Array Expr
  value : Expr
  tree : Expr
  deriving Inhabited

/-- Run `k` with the constructors of `T` at unknown arguments. -/
partial def withCases {α : Type} (T inst : Expr) (ns : List Name) (k : Array Case → MetaM α) (cs : Array Case := #[]) :
    MetaM α := do
  let n :: ns := ns | k cs
  let c := mkAppN (.const n T.getAppFn.constLevels!) T.getAppArgs
  forallTelescope (← instantiateForall (← inferType c.getAppFn) T.getAppArgs) fun args _ => do
    let value := mkAppN c args
    let some e ← unfoldEnc (mkEnc T inst value) | failure
    withCases T inst ns k (cs.push { name := n, args, value, tree := ← spelt (← contract e) })

/-- The depth down to which the codes of constructors are compared. -/
def tellingDepth : Nat := 12

/-- A place at which some of the constructors have a leaf and the others a node. -/
def telling (cs : List Case) : MetaM (List Bool) := do
  let mut ways : List (List Bool) := [[]]
  for _ in [0:tellingDepth] do
    let mut next := []
    for w in ways do
      let seen ← cs.mapM fun c => shape? c.args c.tree w
      if seen.all (·.isSome) then
        if seen.any (· == some none) && !seen.all (· == some none) then return w
        if seen.all (· != some none) then next := next ++ [w ++ [false], w ++ [true]]
    ways := next
  throwError "fields: the constructors are not told apart"

/-- `False` from the fact `h` that the subtree at `way` is a leaf (`leaf`) or a node, if it fails for `c`. -/
def refute? (c : Case) (way : List Bool) (leaf : Bool) (h : Expr) : MetaM (Option Expr) := do
  match ← shape? c.args c.tree way with
  | some (some (a, b)) => return if leaf then some (mkApp3 (.const ``BinaryTree.cons_ne_nil []) a b h) else none
  | some none => if leaf then return none else return some (mkApp h (← mkEqRefl (.const ``BinaryTree.nil [])))
  | none => return none

/-- The places of the arguments of `c`, and whether they stand in unary. -/
def places (c : Case) : MetaM (Array (List Bool × Bool)) := do
  let ls ← leaves c.tree
  c.args.mapM fun a => do
    for (l, w) in ls do
      if l == a || l.isAppOfArity ``Enc.enc 3 && l.appArg! == a then return (w, false)
      if l == mkApp (.const ``BinaryTree.ofUnary []) a || l.isApp && l.appArg! == inUnary a then return (w, true)
    throwError "fields: an argument is not seen"

/-- The arguments of `c` as a tuple, and `c` as a function of the tuple. -/
def asTuple (c : Case) : MetaM (Expr × Expr) := do
  let ps ← places c
  let t ← mkTuple ((c.args.zip ps).map fun (a, _, u) => if u then inUnary a else a)
  let A ← inferType t
  if reads c.args A then throwError "fields: dependent arguments"
  withLocalDeclD `a A fun z => do
    let vs := ((← members z ps.size).toArray.zip ps).map fun (v, _, u) =>
      if u then mkApp (.const ``UnaryNumber.n []) v else v
    return (t, ← mkLambdaFVars #[z] (c.value.replaceFVars c.args vs))

/-- Prove `∀ y, P y` from proofs `pf c` of `P c.value`. -/
def byCases (T : Expr) (cs : Array Case) (P : Expr) (pf : Case → MetaM Expr) : MetaM Expr := do
  withLocalDeclD `y T fun y => do
    let n := T.getAppFn.constName!
    let minors ← cs.mapM fun c => do mkLambdaFVars c.args (← mkExpectedTypeHint (← pf c) (P.beta #[c.value]))
    let rec_ := mkAppN (.const (mkCasesOnName n) (0 :: T.getAppFn.constLevels!)) (T.getAppArgs ++ #[P, y])
    mkLambdaFVars #[y] (mkAppN rec_ minors)

/-- The rule `T.polySplit`. -/
partial def splitRule (base : Name) (us : List Name) (ps : Array Expr) (T inst : Expr) (cs : Array Case) :
    MetaM Unit := do
  let tuples ← cs.mapM fun c => if c.args.isEmpty then pure none else some <$> asTuple c
  let code := mkEnc T inst
  withLocalDecl `Γ .implicit (.const ``Ctx []) fun Γ => withLocalDeclD `x T fun x => do
  withLocalDeclD `γ (.sort 1) fun γ => withLocalDeclD `inst (mkApp (.const ``Enc []) γ) fun iγ => do
  withLocalDeclD `F (← mkArrow T γ) fun F => families Γ (ps ++ #[γ, iγ, x, F]) fun qs fam => do
    let head ← [T, γ, inst, iγ, x, F].toArray.mapM fam
    let hyp (k : Nat) : MetaM (Name × Array Expr) := do
      let some (t, c) := tuples[k]! | return (``Poly.ofConst, #[← fam cs[k]!.value])
      let A ← inferType t
      return (``Poly.ofCase, #[← fam A, ← fam (← synthInstance (mkApp (.const ``Enc []) A)), ← fam c])
    let applied (k : Nat) (Δ φ : Expr) : MetaM Expr := do
      let (n, a) ← hyp k
      return if n == ``Poly.ofConst then
          mkAppN (.const n []) #[Γ, Δ, head[0]!, head[1]!, head[3]!, head[4]!, head[5]!, φ, a[0]!]
        else mkAppN (.const n []) #[Γ, Δ, head[0]!, a[0]!, head[1]!, a[1]!, head[3]!, head[4]!, head[5]!, φ, a[2]!]
    let id ← family Γ pure
    let hyps ← (Array.range cs.size).mapM fun k => do
      let r ← applied k Γ id
      let r := if tuples[k]!.isSome then mkApp r (mkApp (.const ``Ctx.inp []) Γ) else r
      let ty ← Core.betaReduce (← inferType r).bindingDomain!
      return (Name.mkSimple ("h" ++ cs[k]!.name.getString!), fun (_ : Array Expr) => pure ty)
    withLocalDeclD `h (mkAppN (.const ``Poly []) #[Γ, head[0]!, head[2]!, head[4]!]) fun h =>
      withLocalDeclsD hyps fun hs => do
      -- `Δ` lies over `Γ` by `φ`; `known` are the tests that were made
      let rec go (ks : List Nat) (Δ φ hφ hx : Expr) (known : List (List Bool × Bool × Expr)) : MetaM Expr := do
        let along (e : Expr) : MetaM Expr := family Δ fun j => do Core.betaReduce (mkApp (← fam e) (mkApp φ j))
        let read (way : List Bool) : MetaM Expr := do follow way Δ (← along (code x)) hx
        let isNil (way : List Bool) := mkEq (subtree way (code x)) (.const ``BinaryTree.nil [])
        if let [k] := ks then
          let ways := (← places cs[k]!).map (·.1)
          let tests ← known.toArray.mapM fun (way, leaf, _) => do
            let e ← isNil way
            return (`t, fun (_ : Array Expr) => pure (if leaf then e else mkNot e))
          let goal ← match tuples[k]! with
            | none => mkEq x cs[k]!.value
            | some (t, c) => withLocalDeclD `a (← inferType t) fun a => do
              let v := ways.pop.foldr (fun w r => mkNode (subtree w (code x)) r) (subtree ways.back! (code x))
              mkAppM ``Exists
                #[← mkLambdaFVars #[a] (mkAnd (← mkEq x (c.beta #[a])) (← mkEq (← mkAppM ``Enc.enc #[a]) v))]
          let P ← withLocalDeclsD tests fun ts => do mkLambdaFVars #[x] (← mkForallFVars ts goal)
          let all ← byCases T cs P fun c => forallTelescope (P.beta #[c.value]) fun ts g => do
            mkLambdaFVars ts <| ← do
              if c.name != cs[k]!.name then
                let some f ← (known.zip ts.toList).findSomeM? fun ((w, leaf, _), t) => refute? c w leaf t | failure
                mkFalseElim g f
              else match tuples[k]! with
                | none => mkEqRefl c.value
                | some (t, _) =>
                  let both ← mkAppM ``And.intro #[← mkEqRefl c.value, ← mkEqRefl (← mkAppM ``Enc.enc #[t])]
                  packing (← inferType t) g.appArg! t both
          let found ← family Δ fun j =>
            return mkAppN (mkApp (← along (mkApp all x)) j).headBeta (known.toArray.map (mkApp ·.2.2 j))
          let r ← applied k Δ φ
          if ways.isEmpty then return mkApp3 r hs[k]! hφ found
          let hv ← ways.pop.foldrM (fun w r => do mkAppM ``PolyT.cons #[← read w, r]) (← read ways.back!)
          return mkApp5 r (← inferType hv).appArg! hs[k]! hφ hv found
        let way ← telling (ks.map (cs[·]!))
        let side (leaf : Bool) : MetaM Expr := do
          let e ← isNil way
          let R ← along
            (if leaf then e else mkApp3 (.const ``Ne [1]) (.const ``BinaryTree []) e.appFn!.appArg! e.appArg!)
          let Δ' := mkApp2 (.const ``Ctx.sub []) Δ R
          withLocalDeclD `p (situations Δ') fun p => do
            let down (f : Expr) : MetaM Expr := mkLambdaFVars #[p] (f.beta #[beneath Δ' p])
            let ks ← ks.filterM fun k => return ((← shape? cs[k]!.args cs[k]!.tree way) == some none) == leaf
            go ks Δ' (← down φ) (← mkAppOptM ``Ctx.Le.sub #[Δ, Γ, R, φ, hφ])
              (← mkAppOptM ``Poly.weakenSub #[Δ, none, none, R, none, hx])
              ((way, leaf, ← mkLambdaFVars #[p] (condition Δ' p))
                :: (← known.mapM fun (w, l, f) => return (w, l, ← down f)))
        return mkAppN (.const ``Poly.ifNil []) #[Δ, ← along γ, ← along iγ, ← along (mkApp F x),
          ← along (subtree way (code x)), ← read way, ← side false, ← side true]
      let out ← fam (mkApp F x)
      let share := mkAppN (.const ``Poly.share []) #[Γ, head[1]!, head[3]!, out, head[0]!, head[2]!, head[4]!, h]
      let inner ← forallBoundedTelescope (← inferType share).bindingDomain! (some 1) fun hx _ => do
        let Δ := (← inferType hx[0]!).getArg! 0
        let φ ← family Δ (pure <| beneath Δ ·)
        let hφ ← mkAppOptM ``Ctx.Le.ext #[Γ, Γ, Δ.getArg! 1, Δ.getArg! 2, Δ.getArg! 3, id,
          ← mkAppOptM ``Ctx.Le.refl #[Γ]]
        mkLambdaFVars hx (← go (List.range cs.size) Δ φ hφ hx[0]! [])
      addRule (base ++ `polySplit) us (#[Γ] ++ qs ++ #[h] ++ hs)
        (mkAppN (.const ``Poly []) #[Γ, head[1]!, head[3]!, out])
        (mkApp share inner) none

/-- The rule `T.poly_rec`: a case distinction as `poly` sees it. -/
def recRule (base : Name) (us : List Name) (ps : Array Expr) (T : Expr) (cs : Array Case) : MetaM Unit := do
  withLocalDecl `Γ .implicit (.const ``Ctx []) fun Γ => withLocalDeclD `x T fun x => do
  withLocalDeclD `γ (.sort 1) fun γ => withLocalDeclD `inst (mkApp (.const ``Enc []) γ) fun iγ => do
  let minors ← cs.mapM fun c =>
    return (Name.mkSimple ("f" ++ c.name.getString!), fun (_ : Array Expr) => mkForallFVars c.args γ)
  withLocalDeclsD minors fun fs => families Γ (ps ++ #[γ, iγ, x] ++ fs) fun qs fam => do
    let rec_ := mkAppN (.const (mkRecName T.getAppFn.constName!) (1 :: T.getAppFn.constLevels!))
      (T.getAppArgs ++ #[← mkLambdaFVars #[x] γ] ++ fs)
    let r := mkAppN (.const (base ++ `polySplit) (us.map .param))
      (#[Γ] ++ (qs.extract 0 (ps.size + 3)).push (← fam rec_))
    forallTelescope (← inferType r) fun hs c => do
      let tys ← hs.mapM fun h => do
        let ty ← Meta.transform (← inferType h) (post := fun e => return .done (← if e.isAppOf rec_.getAppFn.constName!
          then whnfCore e else pure e.headBeta))
        return (← h.fvarId!.getUserName, fun (_ : Array Expr) => pure ty)
      withLocalDeclsD tys fun hs => do
        addRule (base ++ `poly_rec) us (#[Γ] ++ qs ++ hs) (← Core.betaReduce c) (mkAppN r hs) (← `(attr| poly))

/-- The rules for the constructor `c`. -/
def ctorRules (base : Name) (us : List Name) (ps : Array Expr) (T inst : Expr) (c : Case) : MetaM Unit := do
  let s := c.name.getString!
  let lhs := mkLeafCount T inst c.value
  addRule (base.str ("leafCount_" ++ s)) us (ps ++ c.args) (← mkEq lhs (← sizes c.tree)) (← mkEqRefl lhs)
    (← `(attr| size 10000))
  withLocalDecl `Γ .implicit (.const ``Ctx []) fun Γ => do
  families Γ (ps ++ c.args) fun qs fam => do
    let ls := ((← leaves c.tree).map (·.1)).filter (reads c.args) |>.eraseDups.toArray
    let hyps ← ls.mapM fun l => do
      let code ← asCode l
      let ty ← match unary? code.appArg! with
        | some n => pure (mkApp2 (.const ``PolyU []) Γ (← fam n))
        | none => computed Γ fam code
      return (`h, fun (_ : Array Expr) => pure ty)
    withLocalDeclsD hyps fun hs => do
      addRule (base.str ("poly_" ++ s)) us (#[Γ] ++ qs ++ hs) (← computed Γ fam (mkEnc T inst c.value))
        (← assemble Γ fam (fun e _ => (ls.idxOf? e).map (hs[·]!)) c.tree) (← `(attr| poly))

/-- The rule `T.leafCount_le`: the size of an object is bounded constructor by constructor. -/
def sizeRule (base : Name) (us : List Name) (ps : Array Expr) (T inst : Expr) (cs : Array Case) : MetaM Unit := do
  let len := mkLeafCount T inst
  withLocalDecls (cs.map fun _ => (`k, .implicit, fun _ => pure Nat.mkType)) fun ks => withLocalDeclD `x T fun x => do
    let hyps ← (cs.zip ks).mapM fun (c, k) => do
      let ty ← mkForallFVars c.args (← mkArrow (← mkEq x c.value) (← mkAppM ``LE.le #[len c.value, k]))
      return (`h, fun (_ : Array Expr) => pure ty)
    let largest (ks : Array Expr) := ks.pop.foldrM (fun a b => mkAppM ``Max.max #[a, b]) ks.back!
    let bound ← largest ks
    let P ← withLocalDeclsD hyps fun hs => do mkLambdaFVars #[x] (← mkForallFVars hs (← mkAppM ``LE.le #[len x, bound]))
    let all ← byCases T cs P fun c => forallTelescope (P.beta #[c.value]) fun hs _ => do
      let k := (cs.findIdx? (·.name == c.name)).get!
      let mut pf := mkApp (mkAppN hs[k]! c.args) (← mkEqRefl c.value)
      let mut b := ks[k]!
      if k + 1 < cs.size then
        let rest ← largest (ks.extract (k + 1))
        pf ← mkAppM ``Nat.le_trans #[pf, ← mkAppM ``Nat.le_max_left #[b, rest]]
        b ← mkAppM ``Max.max #[b, rest]
      for j in (List.range k).reverse do
        pf ← mkAppM ``Nat.le_trans #[pf, ← mkAppM ``Nat.le_max_right #[ks[j]!, b]]
        b ← mkAppM ``Max.max #[ks[j]!, b]
      mkLambdaFVars hs pf
    withNewBinderInfos #[(x.fvarId!, .implicit)] do
      addRule (base ++ `leafCount_le) us (ps ++ ks.push x) (P.beta #[x]) (mkApp all x) (← `(attr| size))

end QL.EncDerive

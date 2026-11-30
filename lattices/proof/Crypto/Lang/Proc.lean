/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Surface.Elab
public import Crypto.Lang.Surface.Context
public import Crypto.Lang.EachMap

/-! # Procedures with named variables, and the evaluation of their meaning -/

namespace Crypto.Lang

scoped macro_rules
  | `(⟦$S⟧ $r $w = $t) => `(law% ($S) $r $w = $t)
  | `(eval $O (⟦$S⟧ $r $w) = $t) => `(law% ($S) $r $w = $t at $O)

scoped macro_rules
  | `(⟦$S⟧ $r $w) => do
    unless [r, w].any fun x => (x.raw.getArgs.push x).any (·.isOfKind ``Lean.Parser.Term.structInst) do
      Lean.Macro.throwUnsupported
    `(law% ($S) $r $w)

variable {n : ℕ}

attribute [den] getElem_fun chunk split

attribute [den] BitVec.xor_eq_zero_iff BitVec.xor_allOnes BitVec.zero_sub Decidable.not_not

public theorem toNat_ofNat_word {k : ℕ} (h : k < 2 ^ 64) : (BitVec.ofNat wordBits k).toNat = k := Nat.mod_eq_of_lt h

public section

/-- A numeral as a word, read back as a natural. -/
simproc [den] toNatLiteral (BitVec.toNat (BitVec.ofNat wordBits _)) := fun e => do
  let_expr BitVec.toNat _ word := e | return .continue
  let_expr BitVec.ofNat _ k := word | return .continue
  let some n := k.nat? | return .continue
  unless n < 2 ^ 64 do return .continue
  let h ← Lean.Meta.mkDecideProof (← Lean.Meta.mkLt k (Lean.mkNatPow (Lean.mkNatLit 2) (Lean.mkNatLit 64)))
  return .done { expr := k, proof? := Lean.mkApp2 (Lean.mkConst ``toNat_ofNat_word) k h }

open Lean Meta in
/-- Applies `foldl_update`, `foldl_keep_fst` and `foldl_keep_snd`. -/
simproc_decl foldlSimp (Fin.foldl _ _ _) := fun e => do
  let_expr Fin.foldl _ n f x := e | return .continue
  let some pf ← lambdaBoundedTelescope f 2 fun ys body => do
      let #[y, i] := ys | return none
      match_expr body with
      | Function.update _ _ _ y' i' v =>
        let v ← kabstract v (mkApp y i)
        unless y' == y && i' == i && !v.containsFVar y.fvarId! do return none
        let α ← inferType (mkApp y i)
        return mkApp4 (mkConst ``foldl_update [← getDecLevel α]) α n (← mkLambdaFVars #[i] (.lam `a α v .default)) x
      | Prod.mk α β a b =>
        if b.isAppOfArity ``Prod.snd 3 && b.appArg! == y then
          return mkApp5 (mkConst ``foldl_keep_snd body.getAppFn.constLevels!) α β n (← mkLambdaFVars ys a) x
        if a.isAppOfArity ``Prod.fst 3 && a.appArg! == y then
          return mkApp5 (mkConst ``foldl_keep_fst body.getAppFn.constLevels!) α β n (← mkLambdaFVars ys b) x
        return none
      | _ => return none
    | return .continue
  return .visit { expr := ← Core.betaReduce (← inferType pf).appArg!, proof? := pf }

end

/-- `run_proc [f, laws]` unfolds `f` and evaluates its meaning with the laws of what it calls. -/
scoped macro "run_proc" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp (disch := index_bound) only [↓eachMap, den, foldlSimp, toNat_ofNat_word,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, $ls,*] $[$loc]? <;>
    try with_implicit rfl)

end Crypto.Lang

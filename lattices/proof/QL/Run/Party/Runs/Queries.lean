/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Sizes.Rules
public import QL.Run.Short.Sim.Plain
public import PaperDefs.Common.Programs
public import PaperDetails.Common.Calls
public import PaperDetails.Common.Closeness
public import QL.Poly.Given.Query

/-! # Queries and answers of one interface or of two -/

public section

namespace QL

open Cryptography

variable {Γ : Ctx} {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)] {α β : Γ.ι → Type}
  [∀ i, Enc (α i)] [∀ i, Enc (β i)]

@[poly] theorem Poly.sigEnc_fn {x : ∀ i, α i} (h : Poly Γ x) :
    Poly Γ fun i => InterfaceCode.q (S := functionInterface (α i) (β i)) (x i) := h

@[poly] theorem Poly.sigEnc_inl {q : ∀ i, (S i).Query} (h : Poly Γ fun i => InterfaceCode.q (q i)) :
    Poly Γ fun i => InterfaceCode.q (S := S i ⊞ S' i) (.inl (q i)) := by poly

@[poly] theorem Poly.sigEnc_inr {q : ∀ i, (S' i).Query} (h : Poly Γ fun i => InterfaceCode.q (q i)) :
    Poly Γ fun i => InterfaceCode.q (S := S i ⊞ S' i) (.inr (q i)) := by poly

@[poly] theorem Poly.exchange {q : ∀ i, (S i).Query} {a : ∀ i, (S i).Answer (q i)}
    (hq : Poly Γ fun i => InterfaceCode.q (q i)) (ha : Poly Γ a) :
    Poly Γ fun i => (⟨q i, a i⟩ : Σ q, (S i).Answer q) := PolyT.cons hq ha

instance (priority := low) {S : Interface} [InterfaceCode S] [InterfaceCode.Inj S] : Enc.Injective S.Query :=
  ⟨InterfaceCode.Inj.inj⟩

open Lean in
/-- The type of the answers to a query, or its encoding, written out. -/
meta partial def Cryptography.answerType (e : Expr) : Expr :=
  let q := e.appArg!.cleanupAnnotations
  let side (k : Expr → Nat → Expr) : Expr :=
    if q.isAppOfArity ``Sum.inl 3 then answerType (k q.appArg! 0)
    else if q.isAppOfArity ``Sum.inr 3 then answerType (k q.appArg! 1) else e
  if e.isAppOfArity ``Interface.Answer 2 then
    let S := e.getArg! 0
    if S.isAppOfArity ``functionInterface 2 then S.getArg! 1
    else if S.isAppOfArity ``Interface.add 2 then side fun x j => mkApp2 e.getAppFn (S.getArg! j) x else e
  else if e.isAppOfArity ``InterfaceCode.a 3 then
    let S := e.getArg! 0
    let I := e.getArg! 1
    if I.getAppNumArgs != 4 || !I.getAppFn.isConst then e
    else if S.isAppOfArity ``functionInterface 2 then (I.getArg! 3).beta #[q]
    else if S.isAppOfArity ``Interface.add 2 then side fun x j => mkApp3 e.getAppFn (S.getArg! j) (I.getArg! (j + 2)) x
      else e
  else e

open Lean Elab Tactic in
/-- The types of the answers are written out. -/
elab "answer_types" : tactic => do
  evalTactic (← `(tactic| try dsimp +instances only))
  liftMetaTactic1 fun g => do
    g.change (← Core.transform (← instantiateMVars (← g.getType)) (post := fun e =>
      return .done (if e.isApp then answerType e else e)))

/-- The answers to the queries to two interfaces are treated separately. -/
@[size] theorem Small.query_add {P : ∀ i, (S i ⊞ S' i).Query → Prop} {A : ∀ i, (S i ⊞ S' i).Query → Type}
    [∀ i q, Enc (A i q)] {Q : ∀ i q, A i q → Prop}
    (hl : Small (Γ.query S fun i q => P i (.inl q)) (fun p => A p.1 (.inl p.2.1)) fun p => Q p.1 (.inl p.2.1))
    (hr : Small (Γ.query S' fun i q => P i (.inr q)) (fun p => A p.1 (.inr p.2.1)) fun p => Q p.1 (.inr p.2.1)) :
    Small (Γ.query (fun i => S i ⊞ S' i) P) (fun p => A p.1 p.2.1) fun p => Q p.1 p.2.1 := reply_cases hl hr

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import PaperDetails.Common.Problem

/-! Texts of printed algorithms: a small language with calls of oracles and loops, and the outputs of a text. A text
names its printed lines (`Alg.step`); the names have no effect on outputs and calls. -/

@[expose] public section

namespace QL

/-- Algorithms with oracles `S`. `loop body s` runs `body` from the state `s` until it returns `.inr a`; `note v`
records `v` and has no other effect. -/
inductive Alg (S : Interface) : Type → Type 1
  | pure {α : Type} (a : α) : Alg S α
  | ask (q : S.Query) : Alg S (S.Answer q)
  | bind {α β : Type} (t : Alg S α) (k : α → Alg S β) : Alg S β
  | loop {σ α : Type} (body : σ → Alg S (σ ⊕ α)) (s : σ) : Alg S α
  | note (v : BinaryTree) : Alg S Unit

namespace Alg

variable {S S' : Interface} {α β σ : Type}

instance : Monad (Alg S) where
  pure := .pure
  bind := .bind

/-- The printed line `line` (say `[11, 13, 2]` for instruction 2 of Construction 11.13) gives the value `a`. -/
protected def step [Enc α] (line : List ℕ) (a : α) : Alg S α := (note (enc (line, a))).bind fun _ => pure a

/-- Every call `q` is replaced by an execution of `h q`. -/
def subst (h : ∀ q : S.Query, Alg S' (S.Answer q)) : {α : Type} → Alg S α → Alg S' α
  | _, pure a => pure a
  | _, ask q => h q
  | _, bind t k => bind (t.subst h) fun a => (k a).subst h
  | _, loop b s => loop (fun s => (b s).subst h) s
  | _, note v => note v

/-- The same algorithm, with further oracles that it does not call. -/
def inl (t : Alg S α) : Alg (S ⊞ S') α := t.subst fun q => ask (S := S ⊞ S') (.inl q)

@[inherit_doc inl] def inr (t : Alg S' α) : Alg (S ⊞ S') α := t.subst fun q => ask (S := S ⊞ S') (.inr q)

/-- One step: one round of a loop, which shows no event. -/
def tick : Alg S Unit := loop (fun _ : Unit => pure (.inr ())) ()

/-- Run `f x` for the members `x` of `l` in turn, passing on a state. -/
def forEach (l : List β) (s : σ) (f : β → σ → Alg S σ) : Alg S σ :=
  loop (fun p : List β × σ => p.1.casesOn (pure (.inr p.2)) fun x l => (f x p.2).bind fun s => pure (.inl (l, s)))
    (l, s)

/-- The same, left as soon as a round returns `.inr a`. -/
def forEachUntil (l : List β) (s : σ) (f : β → σ → Alg S (σ ⊕ α)) : Alg S (σ ⊕ α) :=
  loop (fun p : List β × σ => p.1.casesOn (pure (.inr (.inl p.2))) fun x l =>
    (f x p.2).bind fun r => pure (r.elim (fun s => .inl (l, s)) fun a => .inr (.inr a))) (l, s)

/-- Some execution with answers in `ans` returns `a`. -/
def Out (ans : AllowedAnswers S) : {α : Type} → Alg S α → α → Prop
  | _, pure a, b => b = a
  | _, note _, b => b = ()
  | _, ask q, a => ans q a
  | _, bind t k, b => ∃ a, t.Out ans a ∧ (k a).Out ans b
  | _, loop b s, a => ∃ s', Relation.ReflTransGen (fun s s' => (b s).Out ans (.inl s')) s s' ∧ (b s').Out ans (.inr a)

end Alg

end QL

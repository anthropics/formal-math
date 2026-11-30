/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Machine

/-! # Expressions in `hd`, `tl`, `cons` and tests for `nil`; the step of the tree machine as an expression

Every machine that simulates the tree machine evaluates these expressions. -/

public section

namespace QL

open QL.BinaryTree

/-- Expressions for a tree in terms of a given tree. -/
inductive TreeEx : Type
  | self | nil | hd (e : TreeEx) | tl (e : TreeEx) | cons (a b : TreeEx) | ifNil (c a b : TreeEx)
deriving @[expose] DecidableEq

namespace TreeEx

/-- The value. -/
@[expose] def eval (v : BinaryTree) : TreeEx → BinaryTree
  | self => v
  | nil => .nil
  | hd e => (e.eval v).hd
  | tl e => (e.eval v).tl
  | cons a b => a.eval v ⫶ b.eval v
  | ifNil c a b => if c.eval v = .nil then a.eval v else b.eval v

/-- A bound on the rows that the evaluation takes. -/
@[expose] def rows : TreeEx → ℕ
  | self | nil => 0
  | hd e | tl e => e.rows
  | cons a b => a.rows + b.rows + 1
  | ifNil c a b => c.rows + max a.rows b.rows

/-- The parts of an expression, each after its own parts. -/
@[expose] def parts : TreeEx → List TreeEx
  | self => [self]
  | nil => [nil]
  | hd e => e.parts ++ [hd e]
  | tl e => e.parts ++ [tl e]
  | cons a b => a.parts ++ b.parts ++ [cons a b]
  | ifNil c a b => c.parts ++ a.parts ++ b.parts ++ [ifNil c a b]

/-- A constant. -/
@[expose] def quote : BinaryTree → TreeEx
  | .nil => nil
  | a ⫶ b => cons (quote a) (quote b)

@[simp] theorem eval_quote (t v : BinaryTree) : (quote t).eval v = t := by induction t <;> simp [quote, eval, *]

/-- The expression `d` in the place of the given tree. -/
@[expose] def subst (d : TreeEx) : TreeEx → TreeEx
  | self => d
  | nil => nil
  | hd e => hd (subst d e)
  | tl e => tl (subst d e)
  | cons a b => cons (subst d a) (subst d b)
  | ifNil c a b => ifNil (subst d c) (subst d a) (subst d b)

@[simp] theorem eval_subst (v : BinaryTree) (d e : TreeEx) : (d.subst e).eval v = e.eval (d.eval v) := by
  induction e <;> simp [subst, eval, *]

/-- The program of the tree machine. -/
@[expose] def code : TreeEx → BinaryTree
  | self => .id
  | nil => .quote .nil
  | hd e => .comp e.code .fst
  | tl e => .comp e.code .snd
  | cons a b => .pair a.code b.code
  | ifNil c a b => .comp (.pair c.code .id) (.cond a.code b.code)

/-- A bound on the steps of the program. -/
@[expose] def steps : TreeEx → ℕ
  | self | nil => 1
  | hd e | tl e => e.steps + 2
  | cons a b => a.steps + b.steps + 3
  | ifNil c a b => c.steps + max a.steps b.steps + 6

theorem eval_code (v : BinaryTree) : ∀ e : TreeEx, Eval e.code v (e.eval v) e.steps
  | self => .id
  | nil => .quote
  | hd e => (e.eval_code v).comp .fst
  | tl e => (e.eval_code v).comp .snd
  | cons a b => (a.eval_code v).pair (b.eval_code v)
  | ifNil c a b => fun k => by
    have rest : Eval (if c.eval v = .nil then a.code else b.code) v ((ifNil c a b).eval v) (max a.steps b.steps) := by
      rw [eval]
      split
      exacts [(a.eval_code v).mono (le_max_left ..), (b.eval_code v).mono (le_max_right ..)]
    exact ((c.eval_code v).branch.trans (rest k)).mono (by rw [steps]; omega)

/-- Cases on the length of the right spine of `t`: the entries of `l` in turn, then `d`. -/
@[expose] def cases (t : TreeEx) (d : TreeEx) : List TreeEx → TreeEx
  | [] => d
  | a :: l => .ifNil t a (cases (.tl t) d l)

theorem eval_cases (v : BinaryTree) (t d : TreeEx) (l : List TreeEx) :
    (cases t d l).eval v = (l.getD (t.eval v).un d).eval v := by
  induction l generalizing t with
  | nil => simp [cases]
  | cons a l ih => cases h : t.eval v <;> simp [cases, eval, ih, h, un]

end TreeEx

open TreeEx in
/-- One step on a configuration `v ⫶ k`. -/
@[expose] def stepEx : TreeEx :=
  let v := hd self; let c := hd (tl self); let k := tl (tl self); let a := tl c
  ifNil (tl self) (cons v nil) <| cases (hd c) (cons v (tl self))
    [cons v k, cons a k, cons (hd v) k, cons (tl v) k,
      cons v (cons (hd a) (cons (cons (quote (ofUnary 5)) (cons (tl a) v)) k)),
      cons (tl a) (cons (hd a) (cons (cons (quote (ofUnary 6)) v) k)),
      cons (cons a v) k,
      cons v (cons (hd a) (cons (tl a) k)),
      cons (tl v) (cons (ifNil (hd v) (hd a) (tl a)) k),
      cons v (cons a (cons (cons (quote (ofUnary 8)) (cons c (quote .id))) k)),
      cons (tl v) (cons (hd v) k)]

theorem eval_stepEx (v k : BinaryTree) : stepEx.eval (v ⫶ k) = (step (v, k)).1 ⫶ (step (v, k)).2 := by
  cases k with
  | nil => simp [stepEx, TreeEx.eval, step]
  | cons c k =>
    simp only [stepEx, TreeEx.eval, TreeEx.eval_cases, step, next, op, hd_cons, tl_cons, reduceCtorEq, ite_false]
    split <;> try simp [*, TreeEx.eval, BinaryTree.cond]
    · split <;> simp [*]
    · rw [List.getElem?_eq_none (by simp only [imp_false, List.length] at *; omega)]; simp [TreeEx.eval]

theorem iterate_stepEx (j : ℕ) (v k : BinaryTree) :
    (stepEx.eval ·)^[j] (v ⫶ k) = (step^[j] (v, k)).1 ⫶ (step^[j] (v, k)).2 := by
  induction j generalizing v k with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, eval_stepEx, ih]; rfl

theorem rows_stepEx : stepEx.rows = 14 := by decide

end QL

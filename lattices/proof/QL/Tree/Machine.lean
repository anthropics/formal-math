/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Basic
public import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The tree machine

Values, programs and the stack of pending programs are binary trees. A configuration is a value and a stack; `next` runs
the instruction on top of the stack. `Eval c x y t`: the program `c` takes `x` to `y` in at most `t` steps. -/

public section

namespace QL

namespace BinaryTree

/-! The programs: an instruction number and its arguments. Numbers 5 and 6 occur on the stack only; those from 11 on are
the host's (`Tree/Host`). -/

/-- `x ↦ x` -/
@[expose] def id : BinaryTree := ofUnary 0 ⫶ nil
/-- `x ↦ t` -/
@[expose] def quote (t : BinaryTree) : BinaryTree := ofUnary 1 ⫶ t
/-- `x ↦ x.hd` -/
@[expose] def fst : BinaryTree := ofUnary 2 ⫶ nil
/-- `x ↦ x.tl` -/
@[expose] def snd : BinaryTree := ofUnary 3 ⫶ nil
/-- `x ↦ f x ⫶ g x` -/
@[expose] def pair (f g : BinaryTree) : BinaryTree := ofUnary 4 ⫶ f ⫶ g
/-- `f`, then `g` -/
@[expose] def comp (f g : BinaryTree) : BinaryTree := ofUnary 7 ⫶ f ⫶ g
/-- `nil ⫶ x ↦ f x`, `(a ⫶ b) ⫶ x ↦ g x` -/
@[expose] def cond (f g : BinaryTree) : BinaryTree := ofUnary 8 ⫶ f ⫶ g
/-- Run `f`; on `nil ⫶ y` go on from `y`, on `(a ⫶ b) ⫶ y` return `y`. -/
@[expose] def loop (f : BinaryTree) : BinaryTree := ofUnary 9 ⫶ f
/-- `f ⫶ x ↦ f x` -/
@[expose] def apply : BinaryTree := ofUnary 10 ⫶ nil
/-- The instruction number of a program. -/
@[expose] def op (c : BinaryTree) : ℕ := c.hd.un

@[simp] theorem op_ofUnary (n : ℕ) (t : BinaryTree) : (ofUnary n ⫶ t).op = n := un_ofUnary n

/-- The machine carries out the instruction itself. -/
abbrev Own (c : BinaryTree) : Prop := c.op ≤ 10

/-- The instruction is not the one that records (`noteC`), whose number is written with a mark. -/
abbrev Quiet (c : BinaryTree) : Prop := c.hd.hd = nil

/-- One step from the value `v`, the instruction `c` and the stack `k` below it. -/
@[expose] def next (v c k : BinaryTree) : BinaryTree × BinaryTree :=
  match c.op with
  | 0 => (v, k)
  | 1 => (c.tl, k)
  | 2 => (v.hd, k)
  | 3 => (v.tl, k)
  | 4 => (v, c.tl.hd ⫶ (ofUnary 5 ⫶ c.tl.tl ⫶ v) ⫶ k)
  | 5 => (c.tl.tl, c.tl.hd ⫶ (ofUnary 6 ⫶ v) ⫶ k)
  | 6 => (c.tl ⫶ v, k)
  | 7 => (v, c.tl.hd ⫶ c.tl.tl ⫶ k)
  | 8 => if v.hd = nil then (v.tl, c.tl.hd ⫶ k) else (v.tl, c.tl.tl ⫶ k)
  | 9 => (v, c.tl ⫶ cond c id ⫶ k)
  | 10 => (v.tl, v.hd ⫶ k)
  | _ => (v, c ⫶ k)

/-- One step on a configuration (value, stack); a halted configuration and one waiting for the host stay. -/
@[expose] def step : BinaryTree × BinaryTree → BinaryTree × BinaryTree
  | (v, nil) => (v, nil)
  | (v, c ⫶ k) => next v c k

end BinaryTree

open QL.BinaryTree

/-- At most `n` steps, none of them the host's and all by instructions with `ok`, lead from `(v, k)` to `(w, l)`. -/
inductive StepsIf (ok : BinaryTree → Prop) : ℕ → BinaryTree → BinaryTree → BinaryTree → BinaryTree → Prop
  | refl {n v k} : StepsIf ok n v k v k
  | step {n v c k w l} : c.Own → ok c → StepsIf ok n (next v c k).1 (next v c k).2 w l →
      StepsIf ok (n + 1) v (c ⫶ k) w l

/-- No step records. -/
abbrev Steps := StepsIf Quiet

/-- The instructions that record count as steps. -/
abbrev Loose := StepsIf fun _ => True

namespace StepsIf

variable {ok : BinaryTree → Prop} {n m : ℕ} {v k w l x p : BinaryTree}

theorem mono (h : StepsIf ok n v k w l) (hm : n ≤ m) : StepsIf ok m v k w l := by
  induction h generalizing m with
  | refl => exact .refl
  | step h e _ ih => obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < m by omega); exact .step h e (ih (by omega))

theorem trans (h : StepsIf ok n v k w l) (h' : StepsIf ok m w l x p) : StepsIf ok (m + n) v k x p := by
  induction h with
  | refl => exact h'.mono (by omega)
  | step h e _ ih => exact .step h e (ih h')

theorem loose (h : StepsIf ok n v k w l) : Loose n v k w l := by
  induction h with
  | refl => exact .refl
  | step h _ _ ih => exact .step h trivial ih

/-- A run that halts within `n` steps is found after exactly `n` steps. -/
theorem iterate (h : StepsIf ok n v k w nil) : BinaryTree.step^[n] (v, k) = (w, nil) := by
  generalize e : nil = l at h
  induction h with
  | refl => subst e; exact Function.iterate_fixed rfl _
  | step _ _ _ ih => exact ih e

/-- One step of an instruction whose number is seen. -/
theorem tag {j a} (h : Steps n (next v (ofUnary j ⫶ a) k).1 (next v (ofUnary j ⫶ a) k).2 w l)
    (hj : j ≤ 10 := by decide) : Steps (n + 1) v ((ofUnary j ⫶ a) ⫶ k) w l :=
  .step ((op_ofUnary j a).trans_le hj) (by cases j <;> rfl) h

end StepsIf

/-- At most `n` times the function `b` asks to go on, and then it returns. -/
inductive Loops (b : BinaryTree → BinaryTree) : ℕ → BinaryTree → BinaryTree → Prop
  | stop {n x y} : b x = (nil ⫶ nil) ⫶ y → Loops b n x y
  | go {n x x' y} : b x = nil ⫶ x' → Loops b n x' y → Loops b (n + 1) x y

/-- The program `c` takes `x` to `y` in at most `t` steps. -/
@[expose] def Eval (c x y : BinaryTree) (t : ℕ) : Prop := ∀ k, Steps t x (c ⫶ k) y k

namespace Eval

variable {c f g x y z : BinaryTree} {s t : ℕ}

theorem mono (h : Eval c x y s) (hs : s ≤ t) : Eval c x y t := fun k => (h k).mono hs
theorem iterate (h : Eval c x y t) : step^[t] (x, c ⫶ nil) = (y, nil) := (h nil).iterate
theorem id : Eval .id x x 1 := fun _ => .tag .refl
theorem quote : Eval (quote y) x y 1 := fun _ => .tag .refl
theorem fst : Eval fst x x.hd 1 := fun _ => .tag .refl
theorem snd : Eval snd x x.tl 1 := fun _ => .tag .refl
theorem pair (hf : Eval f x y s) (hg : Eval g x z t) : Eval (pair f g) x (y ⫶ z) (s + t + 3) := fun _ =>
  .tag (((hf _).trans (.tag ((hg _).trans (.tag (.refl (n := 0)))))).mono (by omega))
theorem comp (hf : Eval f x y s) (hg : Eval g y z t) : Eval (comp f g) x z (s + t + 1) := fun _ =>
  .tag (((hf _).trans (hg _)).mono (by omega))
theorem cond_nil (hf : Eval f x y s) : Eval (cond f g) (nil ⫶ x) y (s + 1) := fun _ => .tag (hf _)
theorem cond_cons {a b} (hg : Eval g x y s) : Eval (cond f g) ((a ⫶ b) ⫶ x) y (s + 1) := fun _ => .tag (hg _)
theorem apply (hf : Eval f x y s) : Eval apply (f ⫶ x) y (s + 1) := fun _ => .tag (hf _)

theorem andThen (h : Eval f x y s) (g k) : Steps (s + 1) x (.comp f g ⫶ k) y (g ⫶ k) := .tag (h _)

/-- A test, then one of two programs. -/
theorem branch {k} (test : Eval c x y s) :
    Steps (s + 6) x (.comp (.pair c .id) (.cond f g) ⫶ k) x ((if y = nil then f else g) ⫶ k) := by
  refine (((test.pair .id).andThen _ k).trans (m := 1) ?_).mono (by omega)
  cases y <;> exact .tag .refl

theorem loop_stop {a b} (h : Eval f x ((a ⫶ b) ⫶ y) s) : Eval (.loop f) x y (s + 3) := fun k =>
  (StepsIf.tag ((h _).trans (cond_cons id k))).mono (by omega)

theorem loop_go (h : Eval f x (nil ⫶ y) s) (h' : Eval (.loop f) y z t) : Eval (.loop f) x z (s + t + 2) := fun k =>
  (StepsIf.tag ((h _).trans (cond_nil h' k))).mono (by omega)

/-- A loop through the states `S 0, …, S n`. -/
theorem loop {S : ℕ → BinaryTree} {n a b} (h : ∀ j < n, Eval f (S j) (nil ⫶ S (j + 1)) s)
    (h' : Eval f (S n) ((a ⫶ b) ⫶ y) s) : Eval (loop f) (S 0) y ((n + 1) * (s + 3)) := by
  induction n generalizing S with
  | zero => exact h'.loop_stop.mono (by omega)
  | succ n ih =>
    exact ((h 0 n.succ_pos).loop_go (ih (S := fun j => S (j + 1)) (fun j hj => h _ (by omega)) h')).mono
      (by ring_nf; omega)

/-- A loop whose body computes `b` on all trees. -/
theorem loops {b n} (h : ∀ x, Eval f x (b x) s) (run : Loops b n x y) : Eval (.loop f) x y ((n + 1) * (s + 3)) := by
  induction run with
  | stop e => exact (e ▸ h _).loop_stop.mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  | go e _ ih => exact ((e ▸ h _).loop_go ih).mono (by ring_nf; omega)

end Eval

/-- The bits that the value spells after `fuel` steps of the program `c` on the bits `x`. -/
@[expose] def answer (c : BinaryTree) (fuel : ℕ) (x : List Bool) : List Bool := (step^[fuel] (bits x, c ⫶ nil)).1.unbits

theorem Eval.answer_eq {c y : BinaryTree} {x : List Bool} {t : ℕ} (h : Eval c (bits x) y t) :
    answer c t x = y.unbits := by
  rw [answer, h.iterate]

end QL

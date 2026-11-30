/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Stacks.Actions
public import Mathlib.Data.Fintype.Option
public import Crypto.Util.Omega

/-! # Routines that work letter by letter

All are instances of one loop (`each`). -/

namespace Crypto.Complexity.Stacks

open Function Commands

/-- A control with room for the routines: two letters and a bit beside the user's part. -/
public structure Work (G τ : Type) : Type where
  v : τ
  (t u : Option G)
  bit : Bool

public instance {G τ : Type} [Finite G] [Finite τ] : Finite (Work G τ) :=
  .of_injective (fun v => (v.v, v.t, v.u, v.bit)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ => by simp

/-- Commands on stacks with such a control. -/
public abbrev StackCmd (K G τ : Type) : Type := Cmd (StackOp K G (Work G τ)) (Work G τ)

variable {K G τ : Type} [DecidableEq K]

/-- Pop `a` into `t`. -/
public abbrev popT (a : K) : StackCmd K G τ := .act (.pop a fun v o => { v with t := o })

/-- Pop `a` into `u`. -/
public abbrev popU (a : K) : StackCmd K G τ := .act (.pop a fun v o => { v with u := o })

/-- Push `t` on `b`. -/
public abbrev pushT [Inhabited G] (b : K) : StackCmd K G τ := .act (.push b fun v => v.t.getD default)

/-- Pop `a` and run `c` on the letter in `t`, until it is not one that `go` accepts. -/
@[expose] public def each (a : K) (go : G → Bool) (c : StackCmd K G τ) : StackCmd K G τ :=
  popT a ;; .loop (·.t.any go) (c ;; popT a)

/-- The rule of `each` for a body without loops: it is enough to name the last state, `last l s`, where `l` is what
`go` accepts of the stack. -/
public theorem run_each {a : K} {go : G → Bool} {c : StackCmd K G τ} {rest : List G} (line : c.loopFree = true)
    (last : List G → StackState K G (Work G τ) → StackState K G (Work G τ)) (stop : rest.head?.any go = false)
    (nil : ∀ s, s.stk a = rest → (popT a).eval pushPop s = last [] s)
    (cons : ∀ g l s, s.stk a = g :: l ++ rest → let s' := c.eval pushPop ((popT a).eval pushPop s)
      s'.stk a = l ++ rest ∧ last l s' = last (g :: l) s)
    {l : List G} {s : StackState K G (Work G τ)} (all : ∀ g ∈ l, go g = true) (ha : s.stk a = l ++ rest) :
    Run pushPop (each a go c) s (last l s) l.length := by
  refine .line rfl ?_
  induction l generalizing s with
  | nil => exact .as (.done (by simpa [Cmd.eval, ha])) (nil s ha) le_rfl
  | cons g l ih =>
    have ⟨shorter, same⟩ := cons g l s ha
    exact .as (.again (by simp [Cmd.eval, ha, all]) (.loopFree (by simp [Cmd.loopFree, line]) _)
      (ih (fun g hg => all g (.tail _ hg)) shorter)) same (by simp)

/-- Two states are compared stack by stack. -/
scoped macro "stacks_ext" : tactic =>
  `(tactic| (simp only [Cmd.eval, StackOp.step, StackState.mk.injEq, funext_iff, update_apply] <;> grind))

variable [Inhabited G] {a b c : K} {s : StackState K G (Work G τ)}

/-- Empty `a`. -/
@[expose] public def drop (a : K) : StackCmd K G τ := each a (fun _ => true) .skip

omit [Inhabited G] in
/-- One turn for each letter dropped. -/
public theorem run_drop (a : K) (s : StackState K G (Work G τ)) :
    Run pushPop (drop a) s { s with v := { s.v with t := none }, stk := update s.stk a [] } (s.stk a).length :=
  run_each (rest := []) rfl (fun _ s => { s with v := { s.v with t := none }, stk := update s.stk a [] }) rfl
    (fun _ _ => by stacks_ext) (fun _ _ _ _ => by stacks_ext) (fun _ _ => rfl) (by simp)

/-- Pour `a` on `b`, up to a letter that `go` refuses; that one leaves `a` and stays in `t`. -/
@[expose] public def pour (go : G → Bool) (a b : K) : StackCmd K G τ := each a go (pushT b)

/-- The accepted letters `l` arrive reversed. -/
public theorem run_pour {go : G → Bool} {l rest : List G} (ab : a ≠ b) (ha : s.stk a = l ++ rest)
    (all : ∀ g ∈ l, go g = true) (stop : rest.head?.any go = false) :
    Run pushPop (pour go a b) s { s with
      v := { s.v with t := rest.head? }, stk := update (update s.stk a rest.tail) b (l.reverse ++ s.stk b) } l.length :=
  run_each rfl (fun l s => { s with
      v := { s.v with t := rest.head? }, stk := update (update s.stk a rest.tail) b (l.reverse ++ s.stk b) }) stop
    (fun _ _ => by stacks_ext) (fun _ _ _ _ => by stacks_ext) all ha

/-- Pour all of `a` on `b`. -/
public abbrev move (a b : K) : StackCmd K G τ := pour (fun _ => true) a b

/-- All letters arrive reversed. -/
public theorem run_move (ab : a ≠ b) (s : StackState K G (Work G τ)) : Run pushPop (move a b) s { s with
      v := { s.v with t := none }, stk := update (update s.stk a []) b ((s.stk a).reverse ++ s.stk b) }
    (s.stk a).length :=
  run_pour (rest := []) ab (by simp) (fun _ _ => rfl) rfl

/-- Lay a copy of `a` on `b`, by way of the empty stack `c`. -/
@[expose] public def copy (a b c : K) : StackCmd K G τ :=
  move a c ;; each c (fun _ => true) (pushT a ;; pushT b)

/-- The copy keeps the order. -/
public theorem run_copy (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hc : s.stk c = []) : Run pushPop (copy a b c) s
    { s with v := { s.v with t := none }, stk := update s.stk b (s.stk a ++ s.stk b) } (2 * (s.stk a).length) := by
  refine ((run_move ac s).seq (run_each (a := c) (rest := []) rfl (fun l s => { s with
      v := { s.v with t := none }
      stk := update (update (update s.stk c []) a (l.reverse ++ s.stk a)) b (l.reverse ++ s.stk b) }) rfl
    (fun _ _ => by stacks_ext) (fun _ _ _ _ => by stacks_ext) (l := (s.stk a).reverse) (fun _ _ => rfl)
    (by simp [hc]))).as (by stacks_ext) (by simp; omega)

/-- Compare `a` with `b`, emptying both: `bit` says whether they were equal. -/
@[expose] public def same [DecidableEq G] (a b : K) : StackCmd K G τ :=
  .act (.load fun v => { v with bit := true }) ;;
    each a (fun _ => true) (.act (.pop b fun v o => { v with bit := v.bit && decide (o = v.t) })) ;;
    .act (.pop b fun v o => { v with bit := v.bit && o.isNone }) ;; drop b

omit [Inhabited G] in
/-- The comparison is right. -/
public theorem run_same [DecidableEq G] (ab : a ≠ b) (s : StackState K G (Work G τ)) : Run pushPop (same a b) s { s with
      v := { s.v with t := none, bit := decide (s.stk a = s.stk b) }, stk := update (update s.stk a []) b [] }
    ((s.stk a).length + (s.stk b).length) := by
  have := run_each (a := a) (go := fun _ => true) (rest := [])
    (c := .act (.pop b fun v o => { v with bit := v.bit && decide (o = v.t) })) rfl (fun l s => { s with
      v := { s.v with t := none, bit := s.v.bit && decide (l <+: s.stk b) }
      stk := update (update s.stk a []) b ((s.stk b).drop l.length) }) rfl (fun _ _ => by stacks_ext)
    (fun _ _ s h => by cases e : s.stk b <;> simp [Cmd.eval, ab.symm, e, h, update_comm ab, Bool.and_assoc, eq_comm])
    (l := s.stk a) (s := { s with v := { s.v with bit := true } })
    (fun _ _ => rfl) (by simp)
  have whole : s.stk a = s.stk b ↔ s.stk a <+: s.stk b ∧ (s.stk b).length ≤ (s.stk a).length :=
    ⟨fun e => by simp [e], fun h => h.1.eq_of_length_le h.2⟩
  exact (Exec.line rfl (this.seq (.line rfl (run_drop b _)))).as
    (by simp [Cmd.eval, whole]; grind) (by simp [Cmd.eval])

end Crypto.Complexity.Stacks

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Commands.Runs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

/-! # A command as a flowchart

Each place of a command (`Cmd.Pos`) holds one box (`Cmd.box`). A machine that carries out boxes follows every run of
the command (`Exec.reach`). -/

namespace Crypto.Complexity.Commands

variable {A σ S : Type}

/-- A box of a flowchart with labels `X`: act and go on, or go where the control says. -/
public inductive Box (A σ X : Type) : Type where
  | act (a : A) (next : X)
  | goto (next : σ → X)

namespace Cmd

/-- The places in a command. -/
@[expose] public def Pos : Cmd A σ → Type
  | skip | act _ => Unit
  | seq c d => c.Pos ⊕ d.Pos
  | ite _ c d => Option (c.Pos ⊕ d.Pos)
  | loop _ c => Option c.Pos

/-- A command has finitely many places. -/
@[expose, instance_reducible] public def fintypePos : (c : Cmd A σ) → Fintype c.Pos
  | skip | act _ => inferInstanceAs (Fintype Unit)
  | seq c d => have := c.fintypePos; have := d.fintypePos; inferInstanceAs (Fintype (c.Pos ⊕ d.Pos))
  | ite _ c d => have := c.fintypePos; have := d.fintypePos; inferInstanceAs (Fintype (Option (c.Pos ⊕ d.Pos)))
  | loop _ c => have := c.fintypePos; inferInstanceAs (Fintype (Option c.Pos))

attribute [instance] fintypePos

/-- The first place. -/
@[expose] public def start : (c : Cmd A σ) → c.Pos
  | skip | act _ => ()
  | seq c _ => .inl c.start
  | ite .. | loop .. => none

/-- The box at a place, places being labeled by `ι` and the end by `exit`. -/
@[expose] public def box {X : Type} : (c : Cmd A σ) → (ι : c.Pos → X) → (exit : X) → c.Pos → Box A σ X
  | skip, _, exit, _ => .goto fun _ => exit
  | act a, _, exit, _ => .act a exit
  | seq c d, ι, _, .inl p => c.box (ι ∘ .inl) (ι (.inr d.start)) p
  | seq _ d, ι, exit, .inr p => d.box (ι ∘ .inr) exit p
  | ite t c d, ι, _, none => .goto fun v => if t v then ι (some (.inl c.start)) else ι (some (.inr d.start))
  | ite _ c _, ι, exit, some (.inl p) => c.box (ι ∘ some ∘ .inl) exit p
  | ite _ _ d, ι, exit, some (.inr p) => d.box (ι ∘ some ∘ .inr) exit p
  | loop t c, ι, exit, none => .goto fun v => if t v then ι (some c.start) else exit
  | loop _ c, ι, _, some p => c.box (ι ∘ some) (ι none) p

end Cmd

variable {X : Type}

/-- One step of a flowchart. -/
@[expose] public def Box.run (M : Layer A σ S) : Box A σ X → S → X × S
  | .act a x, s => (x, M.step a s)
  | .goto f, s => (f (M.ctl s), s)

/-- The steps `T` of a machine, closed under sequencing, follow a run through the flowchart. -/
public theorem Exec.reach {M : Layer A σ S} {P : S → Prop} {T : ℕ → X × S → X × S → Prop}
    (mono : ∀ {n n' a b}, T n a b → n ≤ n' → T n' a b) (trans : ∀ {n n' a b c}, T n a b → T n' b c → T (n + n') a c)
    {c : Cmd A σ} {s s' : S} {m : ℕ} (h : Exec M P c s s' m) (last : P s') {ι : c.Pos → X} {exit : X}
    (one : ∀ p s, P s → T 1 (ι p, s) ((c.box ι exit p).run M s)) :
    T (c.len * (m + 1)) (ι c.start, s) (exit, s') := by
  induction h generalizing exit with
  | skip => exact mono (one () _ last) (by simp [Cmd.len])
  | act h => exact mono (one () _ h) (by simp [Cmd.len])
  | seq _ h' ih ih' =>
    exact mono (trans (ih (h'.first last) fun p => one (.inl p)) (ih' last fun p => one (.inr p))) (steps_add ..)
  | @yes t c d _ _ m ht h ih =>
    have := one none _ (h.first last)
    simp only [Cmd.box, Box.run, ht, ite_true] at this
    exact mono (trans this (ih last fun p => one (some (.inl p)))) (Nat.add_comm .. ▸ (steps_le ..).1)
  | @no t c d _ _ m ht h ih =>
    have := one none _ (h.first last)
    simp only [Cmd.box, Box.run, ht, Bool.false_eq_true, ite_false] at this
    exact mono (trans this (ih last fun p => one (some (.inr p)))) (Nat.add_comm .. ▸ (steps_le ..).2)
  | done ht =>
    have := one none _ last
    simp only [Cmd.box, Box.run, ht, Bool.false_eq_true, ite_false] at this
    exact mono this (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  | @again t c _ _ _ m n ht h h' ih ih' =>
    have := one none _ (h.first (h'.first last))
    simp only [Cmd.box, Box.run, ht, ite_true] at this
    exact mono (trans (trans this (ih (h'.first last) fun p => one (some p))) (ih' last one))
      (by have := steps_again c.len m n; rw [Cmd.len]; omega)

end Crypto.Complexity.Commands

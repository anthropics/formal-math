/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Basic

/-! # Requests to the qubits

The classical layers of the simulation reach the bank of qubits by requests only. A request is carried out by effects
of the library's computations (`Request.perform`). Along one path of a run the replies are fixed. A state carries the
events to come with it (`Dialogue`), so every layer is deterministic. -/

namespace Crypto.Complexity.Requests

open ITree Crypto.Comp

/-- A request to the bank. Operands are numbers (`α = ℕ`), or name what holds a number. -/
public inductive Request (α : Type) : Type where
  | none
  /-- the gate `g` on the positions `q` -/
  | gate (g : Gate) (q : Fin g.numQubits → α)
  /-- position `q` measured -/
  | meas (q : α)
  /-- the bank made `w` wide: fresh qubits on top, or the top discarded -/
  | resize (w : α)

namespace Request

/-- The same request on other operands. -/
@[expose, simp] public def map {α β : Type} (f : α → β) : Request α → Request β
  | none => none
  | gate g q => gate g fun j => f (q j)
  | meas q => meas (f q)
  | resize w => resize (f w)

/-- The effects that carry it out on a bank of width `W`. The reply is `false` unless a qubit is measured. -/
@[expose] public def perform (W : ℕ) : Request ℕ → Comp noOracle Bool
  | none => .done false
  | gate g q => .ask (.gate g) q fun _ => .done false
  | meas q => .ask .measure q .done
  | resize w => (alloc (w - W)).bind fun _ => (free (W - w)).map fun _ => false

/-- The width of the bank afterward. -/
@[expose] public def widthAfter (W : ℕ) : Request ℕ → ℕ
  | resize w => w
  | _ => W

/-- It names distinct positions of a bank of width `W`. -/
@[expose] public def Fits (W : ℕ) : Request ℕ → Prop
  | gate _ q => q.Injective ∧ ∀ j, q j < W
  | meas q => q < W
  | _ => True

/-- The number of its effects. -/
@[expose] public def length (W : ℕ) : Request ℕ → ℕ
  | none => 0
  | resize w => if w = W then 0 else 1
  | _ => 1

/-- A wider bank has fresh qubits. -/
public theorem perform_add (W k : ℕ) : (resize (W + k)).perform W = (alloc k).map fun _ => false := by
  simp [perform, free]

/-- A narrower bank has lost its top. -/
public theorem perform_sub {W k : ℕ} (h : k ≤ W) : (resize (W - k)).perform W = (free k).map fun _ => false := by
  simp [perform, alloc, Nat.sub_sub_self h]

end Request

/-! ## The dialogue along a path -/

/-- The width of the bank, the events to come, and whether all requests so far were carried out by the events that
came. -/
public structure Dialogue : Type where
  width : ℕ := 0
  events : Trace noOracle := []
  sound : Prop := True

namespace Dialogue

variable (d : Dialogue)

/-- The reply to a request. -/
@[expose] public def reply {α : Type} : Request α → Bool
  | .meas _ => match d.events with
    | ⟨.measure, _, m⟩ :: _ => m
    | _ => false
  | _ => false

/-- The dialogue after a request. -/
@[expose] public def ask (ρ : Request ℕ) : Dialogue :=
  ⟨ρ.widthAfter d.width, d.events.drop (ρ.length d.width),
    d.sound ∧ ρ.Fits d.width ∧ (ρ.perform d.width).Path (d.events.take (ρ.length d.width)) (d.reply ρ)⟩

/-- All events have come, each on request. -/
public abbrev Ended : Prop := d.events = [] ∧ d.sound

/-- The reply does not depend on the operands. -/
@[simp] public theorem reply_map {α β : Type} (f : α → β) (ρ : Request α) : d.reply (ρ.map f) = d.reply ρ := by
  cases ρ <;> rfl

/-- A request that the next events carry out. -/
public theorem ask_of_path {W : ℕ} {ρ : Request ℕ} {m es} (fits : ρ.Fits W) (path : (ρ.perform W).Path es m) (es') :
    reply ⟨W, es ++ es', True⟩ ρ = m ∧ ask ⟨W, es ++ es', True⟩ ρ = ⟨ρ.widthAfter W, es', True⟩ := by
  have ⟨same, len⟩ : reply ⟨W, es ++ es', True⟩ ρ = m ∧ ρ.length W = es.length := by
    cases ρ <;> simp only [Request.perform, alloc, free] at path
    all_goals (repeat' split at path) <;> aesop (add simp [reply, Request.length]) (add safe (by omega))
  simp [ask, same, len, fits, path]

/-- No request, no change. -/
public theorem ask_none : d.ask .none = d :=
  congrArg (mk _ _) (propext ⟨And.left, fun h => ⟨h, trivial, .done _⟩⟩)

end Dialogue

end Crypto.Complexity.Requests

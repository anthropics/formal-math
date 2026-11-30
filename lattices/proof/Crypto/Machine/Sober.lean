/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Cases
public import Crypto.Machine.Exec
public import Crypto.Machine.WellFormed
public import Crypto.Machine.Transition
import Crypto.Machine.Moves

/-! # One transition of a classical program -/

public section

namespace Crypto.Prog

open Crypto.Comp ITree

variable {Ω : Type} {ar : Arity Ω Empty} {c : Control Ω Empty Unit}

/-- A state of a classical program. -/
structure Sober (c : Control Ω Empty Unit) : Prop where
  layout : c.WellFormed False 0 0
  classical : c.Classical

theorem Sober.root {P : Prog Ω Empty} (h : P.Classical) (C : Store) : Sober (.root P 0 id 0 C) :=
  ⟨Control.wellFormed_start, h.root⟩

/-- A transition is silent or a call. -/
theorem Sober.next (h : Sober c) : (∃ r, c.next ar.qsig 0 = .done r ∧ Sober r.1) ∨
    ∃ (o : Ω) (q : _) (k : _ → _), c.next ar.qsig 0 = .ask (.call o) q (fun a => .done (k a)) ∧ ∀ a, Sober (k a).1 := by
  have shape := h.layout.next (Θ := ar.qsig)
  obtain ⟨r, e, next⟩ | ⟨o, q, k, e, next⟩ := h.classical.next (Θ := ar.qsig) (base := 0) <;> rw [e] at shape
  · cases shape with | silent kept => exact .inl ⟨r, e, kept, next⟩
  · generalize e' : (fun a => ITree.done (k a)) = k' at shape
    cases shape with | call kept =>
    exact .inr ⟨o, q, k, e, fun a => ⟨ITree.done.inj (congrFun e' a) ▸ kept a, next a⟩⟩

variable [DecidableEq Ω] (O : Oracle ar) (R : QOracle ar) (x : Transcript ar)

/-- A transition with one result is a step of the machine with one result. -/
theorem step_of_branches {p K es x'} {r : Control Ω Empty Unit × ℕ} (h : c.WellFormed p 0 (QBank.W K))
    (one : (c.next ar.qsig 0).branches O R K x = [⟨es, r.1, r.2, K, x'⟩]) : r.1.WellFormed p 0 K.W ∧
      ∃ τ, step ar O R (c.cfg K x) = [(r.1.cfg K x', τ)] ∧ τ.own = r.2 + Trace.weight (Eff.charge ar.prices) es := by
  refine ⟨(h.next.of_mem_branches (one.symm.subst (List.mem_singleton_self _))).2, ?_⟩
  have same := one ▸ matches_step (O := O) (R := R) (x := x) h
  generalize step ar O R _ = l at same
  obtain _ | ⟨⟨state, price⟩, ⟨⟩⟩ := same
  exact ⟨_, congrArg (fun c => [(c, _)]) state, price.own⟩

/-- A silent transition on the machine. -/
theorem Sober.step_silent (h : Sober c) {r} (e : c.next ar.qsig 0 = .done r) :
    ∃ τ, step ar O R (c.cfg ⟨0, .basis 0⟩ x) = [(r.1.cfg ⟨0, .basis 0⟩ x, τ)] ∧ τ.own = r.2 :=
  (step_of_branches O R x (K := ⟨0, .basis 0⟩) h.layout (congrArg (Transition.branches O R _ x) e)).2

/-- A call on the machine: `O` answers, and the exchange is kept. -/
theorem Sober.step_call (h : Sober c) {o q} {k : _ → _}
    (e : c.next ar.qsig 0 = .ask (.call o) q fun a => .done (k a)) :
    ∃ τ, step ar O R (c.cfg ⟨0, .basis 0⟩ x) = [((k (O o x q)).1.cfg ⟨0, .basis 0⟩ (⟨o, q, O o x q⟩ :: x), τ)] ∧
      τ.own = (k (O o x q)).2 + ar.price o :=
  (step_of_branches O R x (K := ⟨0, .basis 0⟩) h.layout (congrArg (Transition.branches O R _ x) e)).2

end Crypto.Prog

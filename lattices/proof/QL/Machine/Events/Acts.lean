/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Trace
public import Crypto.Machine.Step
import Crypto.Machine.Exec

/-! # What a transition of the machine does to the qubits -/

public section

namespace QL.Machine

open Crypto Crypto.Comp Prog

variable {Ω : Type} {ar : Arity Ω Empty}

/-- What an effect does to a bank of `top` qubits. -/
@[expose] def actOf (top : ℕ) : ITree.Event ar.qsig.effects → Option QAct
  | ⟨.gate g, q, _⟩ => some (.gate g q)
  | ⟨.measure, q, b⟩ => some (.read q b)
  | ⟨.alloc, n, _⟩ => some (.fresh top n)
  | ⟨.free, n, _⟩ => some (.free n)
  | _ => none

/-- What the trusted definition shows of a transition is the act of its effect. -/
theorem stepActs_next {O : Oracle ar} {R base K x} {c : Control Ω Empty Unit} (h : c.WellFormed True base K.W) {b}
    (hb : b ∈ (c.next ar.qsig base).branches O R K x) :
    stepActs (c.cfg K x) (b.control.cfg b.bank b.side) = b.events.filterMap (actOf K.W) := by
  obtain ⟨W, σ⟩ := K
  have within : c.a.Between 0 W := h.within trivial
  have move := Control.moves_next ar.qsig base c
  generalize c.next ar.qsig base = t at hb move
  cases move
  case back hi e =>
    have held := (h.pop e).1
    unfold Comp.free at hb
    split at hb <;> obtain rfl := List.mem_singleton.1 hb
    · simp [stepActs, hi]
    · simp [stepActs, hi, actOf, QBank.free, Nat.sub_sub_self held, Nat.pos_of_ne_zero ‹_›,
        (Nat.pos_of_ne_zero ‹_›).trans_le held]
  case enter hi _ _ _ _ _ _ =>
    unfold Comp.alloc at hb
    split at hb <;> obtain rfl := List.mem_singleton.1 hb
    · simp [stepActs, hi]
    · simp [stepActs, hi, actOf, QBank.extend, Nat.pos_of_ne_zero ‹_›]
  case gate hi lt inj =>
    obtain rfl := List.mem_singleton.1 hb
    simp only [stepActs, hi, Control.C_cfg]
    rw [qubits_eq, ite_eq_left ⟨lt, inj⟩, qubits_id (fun j => within.lt _ (lt j)) fun i j e =>
      inj (within.inj _ (lt i) _ (lt j) e)]
    rfl
  case measure hi lt =>
    have inside := within.lt _ lt
    simp only [stepActs, hi, Control.C_cfg]
    rw [qubits_eq, ite_eq_left ⟨fun _ => lt, Function.injective_of_subsingleton _⟩,
      qubits_id (fun _ => inside) (Function.injective_of_subsingleton _)]
    simp only [Transition.branches, branches, QBank.measure, dite_eq_left inside, List.map, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hb
    obtain rfl | rfl := hb <;> simp [actOf, writeAt, Control.advance_C, h.store_lt]
  case noGate hi off | noMeasure hi off =>
    obtain rfl := List.mem_singleton.1 hb
    simp [stepActs, hi, Control.C_cfg, qubits_eq c.a.win, off]
  case qask | idle => exact ‹Empty›.elim
  all_goals
    obtain rfl := List.mem_singleton.1 hb
    simp [stepActs, actOf, *]

end QL.Machine

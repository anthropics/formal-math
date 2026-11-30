/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Sober
public import QL.Machine.Recorded.Silenced
public import QL.Machine.Events.Traces

/-! # One transition of a classical program that records, and that of the silent program -/

public section

namespace QL.Machine

open Crypto Crypto.Comp ITree Prog

variable {Ω : Type} {ar : Arity Ω Empty}

/-- A computation that is related to a finished one is finished, with a related result. -/
private theorem eq_done_of_rel {T : Sig} {β γ : Type*} {R : β → γ → Prop} {t : ITree T β} {b}
    (h : Rel R t (.done b)) : ∃ a, t = .done a ∧ R a b := by
  cases h with | done h => exact ⟨_, rfl, h⟩

/-- A computation that is related to one that asks a question asks the same question, and goes on in a related way. -/
private theorem eq_ask_of_rel {T : Sig} {β γ : Type*} {R : β → γ → Prop} {t : ITree T β} {o q l}
    (h : Rel R t (.ask o q l)) : ∃ k, t = .ask o q k ∧ ∀ r, Rel R (k r) (l r) := by
  cases h with | ask h => exact ⟨_, rfl, h⟩

/-- A computation that does not know the recorder does not call it. -/
private theorem mapNames_ne_record {β : Type*} {p} {t : Comp ar.qsig β} {q k} :
    mapNames (ar.toAdjoin p) t ≠ .ask (.call none) q k := by
  intro e
  obtain _ | ⟨_ | _ | _ | _ | _ | _ | _ | _⟩ := t <;> cases e

/-- The transition of a program that records and that of the silent program: without effect, a record, a call. -/
theorem _root_.Crypto.Prog.Sober.both {c : Control (Adjoin Ω) Empty Unit} (h : Sober c) {c'} (silent : Silenced c c') :
    (∃ r d, c.next (Rec ar) 0 = .done r ∧ Sober r.1 ∧ Silenced r.1 d ∧ c'.next ar.qsig 0 = .done (d, r.2)) ∨
    (∃ (x : _) (k : _ → _) (d : _), c.next (Rec ar) 0 = .ask (.call none) x (fun a => .done (k a)) ∧
      (∀ a, Sober (k a).1) ∧ Silenced (k (0 : BitVec 0)).1 d ∧ c'.next ar.qsig 0 = .done (d, 1)) ∨
    ∃ (o : _) (q : _) (k d : _ → _), c.next (Rec ar) 0 = .ask (.call (some o)) q (fun a => .done (k a)) ∧
      (∀ a, Sober (k a).1) ∧ (∀ a, Silenced (k a).1 (d a)) ∧
      c'.next ar.qsig 0 = .ask (.call o) q fun a => .done (d a, ar.qsig.callSteps (.inl o)) := by
  replace silent := silent.next_cases (ar := ar) ⟨64, 0, 1⟩ 0
  generalize c'.next ar.qsig 0 = t at silent ⊢
  have same {u} (e : SameStep ⟨64, 0, 1⟩ t u) := mute_mapNames (ar := ar) _ rfl t ▸ rel_mute e
  obtain ⟨r, e, next⟩ | ⟨_ | o, q, k, e, next⟩ := h.next (ar := recording ar) <;> rw [e] at silent
  · obtain heard | ⟨_, _, _, record, -⟩ := silent
    · obtain ⟨_, rfl, later⟩ := eq_done_of_rel (b := r) (same heard)
      exact .inl ⟨r, _, e, next, later.1, later.2 ▸ rfl⟩
    · cases record
  · obtain heard | ⟨_, _, _, record, rfl, later⟩ := silent
    · obtain ⟨_, records, -⟩ := eq_ask_of_rel heard
      exact absurd records mapNames_ne_record
    · refine .inr (.inl ⟨q, k, _, e, next, ?_, rfl⟩)
      rwa [ITree.done.inj (congrFun (eq_of_heq (ITree.ask.inj record).2.2) (0 : BitVec 0)),
        Prog.Store.answered_nil]
  · obtain heard | ⟨_, _, _, record, -⟩ := silent
    swap
    · cases (ITree.ask.inj record).1
    obtain ⟨k', rfl, later⟩ :=
      eq_ask_of_rel (T := ar.qsig.effects) (o := .call o) (q := q) (l := fun a => .done (k a)) (same heard)
    have each a : ∃ d, Silenced (k a).1 d ∧ k' a = .done (d, ar.qsig.callSteps (.inl o)) := by
      obtain ⟨_, eq, later⟩ := eq_done_of_rel (later a)
      exact ⟨_, later.1, eq.trans (congrArg _ (Prod.ext rfl (later.2.trans (steps_of_call e a).result)))⟩
    choose d later eq using each
    exact .inr (.inr ⟨o, q, k, d, e, next, later, congrArg _ (funext eq)⟩)

end QL.Machine

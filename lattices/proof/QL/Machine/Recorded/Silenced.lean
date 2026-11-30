/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Recorded.Mute
public import QL.Machine.Text.RenameCalls
import Crypto.Words.Memory

/-! # The states of a program and of the program without the calls of the recorder, side by side -/

public section

namespace QL.Machine

open Crypto Crypto.Comp ITree Prog

variable {Ω Ξ : Type} {ar : Arity Ω Ξ}

mutual
/-- The second activation is the first without the calls of the names that stand for the further oracle. -/
inductive Hushed : Act (Adjoin Ω) Ξ → Act Ω Ξ → Prop
  | mk {N N' X : Type} (d : Dub N N') {P : Prog N X} {pc win w i names names' qnames qnames'}
      (dropped : ∀ o, d.name o = none → names o = .oracle none)
      (kept : ∀ o o', d.name o = some o' → HushedEntry some (names o) (names' o'))
      (coherent : ∀ o, HushedEntry id (qnames o) (qnames' o)) :
      Hushed ⟨P, pc, win, w, i, names, qnames⟩ ⟨d.prog P, pc, win, w, i, names', qnames'⟩
/-- The same oracle, or code that is related. -/
inductive HushedEntry : {N N' : Type} → (N' → N) → Import (Adjoin Ω) Ξ N → Import Ω Ξ N' → Prop
  | oracle {N N' : Type} {g : N' → N} (o) : HushedEntry g (.oracle (g o)) (.oracle o)
  | code {N N' : Type} {g : N' → N} {h h' buf m n} : Hushed h h' → HushedEntry g (.code h buf m n) (.code h' buf m n)
end

/-- The second state is the first without the calls of the further oracle. -/
inductive Silenced : Control (Adjoin Ω) Ξ Unit → Control Ω Ξ Unit → Prop
  | mk {a a' st st' l} : Hushed a a' →
      List.Forall₂ (fun p p' => ∃ b, Hushed p.caller b ∧ p' = ⟨b, p.dst, p.bits, p.stores, p.qubits, p.record⟩) st st' →
      Silenced ⟨a, st, l, ()⟩ ⟨a', st', l, ()⟩

variable {a : Act (Adjoin Ω) Ξ} {a' : Act Ω Ξ} {c : Control (Adjoin Ω) Ξ Unit} {c' : Control Ω Ξ Unit}

private theorem Hushed.same (h : Hushed a a') : a'.pc = a.pc ∧ a'.store = a.store ∧ a'.prog.size = a.prog.size := by
  cases h with | mk d => cases d; exacts [⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, size_renameCalls ..⟩]

private theorem Hushed.goto (h : Hushed a a') (t : ℕ) : Hushed (a.goto t) (a'.goto t) := by
  cases h with | mk d dropped kept coherent => exact .mk d dropped kept coherent

private theorem Hushed.lend (h : Hushed a a') (k b) : Hushed (a.lend k b) (a'.lend k b) := by
  cases h with | mk d dropped kept coherent => exact .mk d dropped kept coherent

theorem Silenced.root (P : Prog (Adjoin Ω) Ξ) (pc win w C) :
    Silenced (.root P pc win w C) (.root (silence P) pc win w C) :=
  .mk (.mk (.along id) (by rintro _ ⟨⟩; rfl) (by rintro _ _ ⟨⟩; exact .oracle _) fun _ => .oracle _) .nil

theorem Silenced.measures (h : Silenced c c') : c'.qubits = c.qubits ∧ c'.fp = c.fp ∧ c'.C = c.C := by
  obtain ⟨act, stack⟩ := h
  refine ⟨?_, congrArg (_ + ·) ?_, by simp only [Control.C, act.same]⟩ <;> dsimp only [Control.qubits]
  all_goals
    induction stack with
    | nil => rfl
    | cons p _ ih => obtain ⟨_, -, rfl⟩ := p; simp only [List.map_cons, List.sum_cons, ih]

theorem Silenced.final (h : Silenced c c') : c'.Final ↔ c.Final := by
  obtain ⟨act, _ | _⟩ := h <;> simp [Control.Final, act.same]

private theorem Silenced.advance (h : Silenced c c') (C t) : Silenced (c.advance C t) (c'.advance C t) := by
  obtain ⟨act, stack⟩ := h
  simp only [Control.advance, act.same]
  exact .mk (act.goto t) stack

private theorem Silenced.push (h : Silenced c c') (act : Hushed a a') (dst bits new k m) :
    Silenced (c.push a dst bits new k m) (c'.push a' dst bits new k m) := by
  obtain ⟨caller, stack⟩ := h
  exact .mk act (.cons ⟨_, caller, rfl⟩ stack)

private theorem Silenced.write (h : Silenced c c') (i buf ws) : Silenced (c.write i buf ws) (c'.write i buf ws) := by
  obtain ⟨act, stack⟩ := h
  exact .mk act stack

section
variable (p : OracleSpec)

/-- The transition `t` of the silent program is the transition `t'`. -/
abbrev SameStep (t : Transition ar.qsig) (t' : Transition (ar.adjoin p).qsig) : Prop :=
  Rel (fun r r' => Silenced r'.1 r.1 ∧ r.2 = r'.2) (mapNames (ar.toAdjoin p) t) t'

private theorem SameStep.ite {q : Prop} {i i' : Decidable q} {t u t' u'} (pos : SameStep p t t')
    (neg : SameStep (ar := ar) p u u') : SameStep p (@ite _ q i t u) (@ite _ q i' t' u') := by
  by_cases q <;> simp only [*, ite_true, ite_false]

private theorem Silenced.nextRet (h : Silenced c c') : SameStep p (nextRet ar.qsig c') (nextRet _ c) := by
  obtain ⟨act, _ | @⟨⟨_, _, _, _, k, _⟩, _, _, _, ⟨b, caller, rfl⟩, stack⟩⟩ := h
  · exact .done ⟨.mk act .nil, rfl⟩
  cases act
  cases id caller
  have back l := (Silenced.mk (l := l) caller stack).advance
  cases k
  exacts [.done ⟨back .., rfl⟩, .ask fun _ => .done ⟨back .., rfl⟩]

private theorem Silenced.nextCall (h : Silenced c c') (v : ℕ) {e e'} (entry : HushedEntry some e e') :
    SameStep p (nextCall ar.qsig c' v e') (nextCall _ c v e) := by
  have next : c'.a.pc = c.a.pc := by cases h with | mk act => exact act.same.1
  cases entry <;> simp only [Prog.nextCall, h.measures.2.2, next]
  · exact .ask fun _ => .done ⟨h.advance .., rfl⟩
  · next act => exact .done ⟨act.same.2.1 ▸ (h.push act ..).write .., rfl⟩

private theorem Silenced.nextQCall (h : Silenced c c') (v : ℕ) {e e'} (entry : HushedEntry id e e') :
    SameStep p (nextQCall ar.qsig c' v e') (nextQCall _ c v e) := by
  have same : c'.a.pc = c.a.pc ∧ c'.a.win = c.a.win ∧ c'.a.w = c.a.w := by
    obtain ⟨⟨⟩⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  cases entry <;> simp only [Prog.nextQCall, h.measures.2.2, same]
  · exact .ite p (.ask fun _ => .done ⟨h.advance .., rfl⟩) (.ask fun _ => .done ⟨h.advance .., rfl⟩)
  · next act => split; exacts [.done ⟨h.push (act.lend ..) .., rfl⟩, .done ⟨h.advance .., rfl⟩]

/-- A step of the silent program is that of the program; for a call of the further name it makes one step that changes
nothing. -/
theorem Silenced.next_cases (h : Silenced c c') (base : ℕ) :
    SameStep p (c'.next ar.qsig base) (c.next (ar.adjoin p).qsig base) ∨
      ∃ (x : _) (v : ℕ) (d : Control Ω Ξ Unit), c.next (ar.adjoin p).qsig base = .ask (.call none) x (fun a =>
          .done (c.advance (c.C.answered v p.inLen a), (ar.adjoin p).qsig.callSteps (.inl none))) ∧
        c'.next ar.qsig base = .done (d, 1) ∧ Silenced (c.advance c.C) d := by
  have stay := h.advance
  unfold Control.next
  rw [h.measures.1]
  generalize base + c.qubits = top
  obtain ⟨⟨d, dropped, kept, coherent⟩, stack⟩ := id h
  simp only [at?_prog]
  generalize Prog.at? _ _ = i
  rcases i with _ | u | _ | ⟨o | ⟨wid, emb, A, b, bq, fr⟩, r⟩ | _ | _ | ⟨o, r⟩ | _ | _ <;>
    dsimp only [Option.map, Dub.instr, nextInstr]
  case name =>
    cases named : d.name o <;> dsimp only [Option.elim, nextInstr]
    · exact .inr ⟨_, _, _, by rw [dropped o named]; rfl, by rw [act_and_self]; rfl, stay ..⟩
    · exact .inl (h.nextCall p _ (kept _ _ named))
  all_goals left
  case none => exact h.nextRet p
  case atom => rw [(Dub.atom_spec ..).1, (Dub.atom_spec ..).2]; exact .done ⟨stay .., rfl⟩
  case qcall => exact h.nextQCall p _ (coherent o)
  case text =>
    rw [SameStep, mapNames_map, rel_map_left, rel_map_right, mapNames_alloc]
    refine .refl (fun _ => ⟨h.push (.mk (d.down b) (fun o e => ?_) (fun o _ e => ?_) fun o => ?_) .., rfl⟩) _
    · obtain ⟨o₁, handed, named⟩ := Dub.of_down_none e
      rw [handed]
      exact dropped o₁ named
    · obtain ⟨rfl, below⟩ := Dub.of_down_some e
      dsimp only
      cases handed : b o
      · exact .code (.mk d dropped kept coherent)
      · obtain ⟨_, named⟩ := below _ handed
        simpa only [Dub.bound, Dub.handed, named, Option.elim, Act.link] using kept _ _ named
    · dsimp only
      cases bq o
      exacts [.code (.mk d dropped kept coherent), coherent _]
  case qgate | measure => exact .ite p (.ask fun _ => .done ⟨stay .., rfl⟩) (.done ⟨stay .., rfl⟩)
  all_goals exact .done ⟨stay .., rfl⟩

end

/-- Related states, at no higher cost and at half the cost at least. -/
theorem Silenced.next (h : Silenced c c') (base : ℕ) :
    Rel (fun r r' => Silenced r'.1 r.1 ∧ r.2 ≤ r'.2 ∧ r'.2 ≤ 2 * r.2) (c'.next ar.qsig base)
      (mute (c.next (recording ar).qsig base)) := by
  obtain same | ⟨_, _, _, record, silent, later⟩ := h.next_cases (ar := ar) ⟨64, 0, 1⟩ base
  · rw [← mute_mapNames _ rfl (Control.next ..)]
    exact (rel_mute same).mono fun _ _ ⟨later, e⟩ => ⟨later, e.le, by omega⟩
  · rw [record, silent, mute, Store.answered_nil]
    exact .done ⟨later, by simp [QSig.callSteps, words, wordBits]⟩

theorem Silenced.cut (h : Silenced c c') (base fuel : ℕ) :
    Rel (fun l l' => Silenced l'.1 l.1 ∧ l.2 ≤ l'.2 ∧ l'.2.steps ≤ 2 * l.2.steps ∧ l'.2.space ≤ l.2.space)
      (c'.cut ar.qsig base fuel) (mute (c.cut (recording ar).qsig base fuel)) :=
  Control.rel_cut (φ := mute) (R := fun c' c => Silenced c c')
    (S := fun κ κ' => κ ≤ κ' ∧ κ'.steps ≤ 2 * κ.steps ∧ κ'.space ≤ κ.space) (fun _ => rfl) (fun _ _ => mute_bind ..)
    (fun ⟨le, steps, space⟩ ⟨le', steps', space'⟩ => ⟨Cost.add_le_add le le',
      (Nat.add_le_add steps steps').trans_eq (Nat.mul_add ..).symm, max_le_max space space'⟩)
    (fun _ _ h => ⟨h.final, h.measures.2.1 ▸ ⟨le_rfl, le_rfl, le_rfl⟩⟩)
    (fun _ _ h _ => (h.next base).mono fun _ _ ⟨later, le, half⟩ =>
      ⟨later, h.measures.2.1 ▸ ⟨⟨le, le_rfl⟩, half, le_rfl⟩⟩)
    h fuel

theorem Silenced.tree (h : Silenced c c') (base fuel : ℕ) :
    Rel (fun l l' => l.1 = l'.1 ∧ l.2 ≤ l'.2 ∧ l'.2.steps ≤ 2 * l.2.steps ∧ l'.2.space ≤ l.2.space)
      (c'.tree ar.qsig base fuel) (mute (c.tree (recording ar).qsig base fuel)) := by
  have ended (l : Control (Adjoin Ω) Ξ Unit × Cost) :
      mute (ar := ar) (if l.1.Final then .done (l.1.C, l.2) else abort) =
      if l.1.Final then .done (l.1.C, l.2) else abort := by split; exacts [rfl, ask_abort ..]
  simp only [c.tree_eq_cut, mute_bind, ended]
  exact Control.rel_tree_of_cut ((h.cut base fuel).mono fun _ _ ⟨later, cost⟩ =>
    ⟨later.final, later.measures.2.2, cost⟩)

end QL.Machine

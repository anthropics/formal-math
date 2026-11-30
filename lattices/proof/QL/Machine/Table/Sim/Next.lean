/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Table.Sim.Basic

/-! # The interpreter follows a transition of the trusted machine -/

public section

namespace QL.ProgramTable

open Crypto Prog ITree

variable {T : Table} {plan : Plan T} {Ω : Type} {num : Ω → ℕ}
  {Θ : QSig Ω Empty} {dec : ℕ → Option Ω} {M base : ℕ} {c : Control Ω Empty Unit} {s : Config}

/-- One transition as a computation, the operations on qubits left out; `dec` finds the name from its number. -/
@[expose] def inext (Θ : QSig Ω Empty) (dec : ℕ → Option Ω) (T : Table) (M : ℕ) (s : Config) : Comp Θ Config :=
  match (s.pending T).bind fun p => (dec p.1).map (·, p.2) with
  | none => .done (step T M (0, []) s)
  | some (o, v) => .ask (.call o) (readBits s.S.word v _) fun r => .done (step T M (words (Θ.inW o), toWords r) s)

/-- One transition as a computation. -/
@[expose] def qnext (Θ : QSig Ω Empty) (dec : ℕ → Option Ω) (T : Table) (M : ℕ) (s : Config) : Comp Θ Config :=
  match s.action T with
  | none => inext Θ dec T M s
  | some (.gate g qs) => .ask (.gate g) (fun j => qs.getD j 0) fun _ => .done (step T M (0, []) s)
  | some (.measure q) => .ask .measure q fun b => .done (step T M (0, [if b then 1 else 0]) s)
  | some (.alloc k) => .ask .alloc k fun _ => .done (step T M (0, []) s)
  | some (.free k) => .ask .free k fun _ => .done (step T M (0, []) s)

theorem Plan.start {P : Prog Ω Empty} {k} (h : plan.mem (numbers num) P k) (ps : List ℕ) (input : List Word) :
    Sim T num 0 (.root P 0 id 0 (.start ps input)) (.start k ps input) plan :=
  ⟨_, .mk h rfl rfl rfl (.base rfl fun j => (Nat.zero_add j).symm) Nat.one_pos (fun _ _ e => .oracle e) nofun, .nil,
    .start .., .cons (.start ..) .nil, rfl⟩

theorem sim_start {P : Prog Ω Empty} {k} (h : DescribesAt T num P k) (ps : List ℕ) (input : List Word) :
    Sim T num 0 (.root P 0 id 0 (.start ps input)) (.start k ps input) :=
  (Plan.all T).start h ps input

/-- The running store is among the stores. -/
private theorem Sim.of {num'} (act : ActIs plan num s.callers s.panes c.a num' s.a)
    (stack : List.Forall₂ (WaitIs plan num s.callers s.panes) c.stack s.stack)
    (stores : List.Forall₂ Memory.Is s.stores c.stores) (top : s.top = base + c.qubits) : Sim T num base c s plan :=
  ⟨_, act, stack, by rw [Control.C, act.store]; exact .storeAt stores _, stores, top⟩

theorem Sim.final (h : Sim T num base c s plan) : c.Final ↔ s.Fin T := by
  obtain ⟨num', act, stack, -⟩ := h
  have ins := act.ins
  have empty : c.stack = [] ↔ s.stack = [] := by simp only [← List.length_eq_zero_iff, stack.length_eq]
  rw [Control.Final, Config.Fin, empty, and_comm, ← at?_eq_none_iff, act.pc]
  refine and_congr_left' ?_
  cases e : c.a.prog.at? s.a.pc <;> rw [e] at ins
  · simpa using ins
  · obtain ⟨_, _, ins, -⟩ := ins; simp [ins]

theorem Sim.advance (h : Sim T num base c s plan) {S C} (hS : S.Is C) (t : ℕ) :
    Sim T num base (c.advance C t) (s.advance S t) plan :=
  have ⟨_, act, stack, _, stores, top⟩ := h
  .of (act.goto t) stack (by rw [Control.advance_stores, act.store]; exact Memory.Is.set stores hS _) top

private theorem qnext_silent (action : s.action T = none) (pending : s.pending T = none) :
    qnext Θ dec T M s = .done (step T M (0, []) s) := by
  simp only [qnext, inext, action, pending, Option.bind_none]

private theorem qnext_free {k : ℕ} (action : s.action T = if k ≠ 0 then some (.free k) else none)
    (pending : s.pending T = none) : qnext Θ dec T M s = (Comp.free k).map fun _ => step T M (0, []) s := by
  by_cases none : k = 0 <;> simp [qnext, inext, action, pending, Comp.free, none]

private theorem qnext_alloc {k : ℕ} (action : s.action T = if k ≠ 0 then some (.alloc k) else none)
    (pending : s.pending T = none) : qnext Θ dec T M s = (Comp.alloc k).map fun _ => step T M (0, []) s := by
  by_cases none : k = 0 <;> simp [qnext, inext, action, pending, Comp.alloc, none]

/-- The transitions of `c` and `s` correspond. -/
private abbrev Steps (Θ : QSig Ω Empty) (dec : ℕ → Option Ω) (plan : Plan T) (num : Ω → ℕ) (M base : ℕ)
    (c : Control Ω Empty Unit) (s : Config) : Prop :=
  Rel (fun r s' => Sim T num base r.1 s' plan) (c.next Θ base) (qnext Θ dec T M s)

/-- A text has halted: the return to its caller. -/
private theorem Sim.steps_back (h : Sim T num base c s plan) (hM : s.due ≤ M) (e : c.a.prog.at? c.a.pc = none) :
    Steps Θ dec plan num M base c s := by
  have ⟨num', act, stack, hS, stores, top⟩ := h
  have ins := act.ins_none e
  have pending : s.pending T = none := by rw [Config.pending, ins, Option.bind_none]
  rw [Steps, Control.next_of_none e, nextRet]
  generalize ec : c.stack = st, es : s.stack = st' at stack
  cases stack with
  | nil =>
    rw [qnext_silent (by simp [Config.action, ins, es]) pending, step, ins]
    simp only [Config.back, es]
    exact .done h
  | @cons f d _ _ first rest =>
    obtain ⟨num'', caller⟩ := first.caller
    have whole : cap (64 * M) d.bits = f.bits := (min_eq_left (Config.bits_le es hM)).trans first.bits.symm
    rw [qnext_free (k := d.qubits) (by simp [Config.action, ins, es]) pending, step, ins]
    simp only [Config.back, es, whole, first.qubits, rel_map_left, rel_map_right]
    refine .refl (fun _ => .of caller (by simpa only [Control.pop_stack, ec, List.tail_cons] using rest) ?_ ?_) _
    · have kept := List.forall₂_take (s.stores.length - d.stores) stores
      rw [Control.pop_stores, ← stores.length_eq, first.stores, first.dst, show f.caller.store = _ from caller.store]
      exact Memory.Is.set kept ((Memory.Is.storeAt kept _).write' rfl (hS.a ▸ hS.block _ rfl)) _
    · have := Control.pop_qubits ec
      have := first.qubits
      dsimp only
      omega

variable (plan num s) in
/-- What the name number `n` means to the machine is what the interpreter finds: an oracle, or a handler. -/
inductive Reaches {N : Type} (tag : N → Option ℕ) (n : ℕ) : Import Ω Empty N → Prop
  | outside {o} : s.port n = none → tag o = some (s.way n).1 → Reaches tag n (.oracle o)
  | handler {h num' x F} : s.port n = some (x, F) →
      ActIs plan num s.callers s.panes h num' { F.host with k := min x.text T.length, pc := 0 } →
      Reaches tag n (.code h F.buf x.queryWidth x.answerWidth)

private theorem ImportIs.reaches {N : Type} {tag : N → Option ℕ} {e n₀ n l f}
    (h : ImportIs plan num s.callers s.panes tag e n l) (fuel : l ≤ f) (way : s.way n₀ = (hop s.callers)^[f] (n, l)) :
    Reaches plan num s tag n₀ e := by
  induction f generalizing n l with
  | zero | succ f ih =>
    cases h with
    | oracle named =>
      rw [Function.iterate_fixed (by simp [hop])] at way
      exact .outside (by simp [Config.port, way]) (way ▸ named)
    | code inner record port served act =>
      rw [Function.iterate_fixed (by simp [hop, record, port, served])] at way
      obtain ⟨_, text, -⟩ := plan.stands act.prog
      exact .handler (by simp [Config.port, way, inner, record, port])
        (by rwa [min_eq_left (List.getElem?_eq_some_iff.1 text).1.le])
    | same inner record port passed lt h =>
      first
      | omega
      | exact ih h (by omega) (by simpa [hop, inner, record, port, passed] using way)

/-- The call of a name goes the way that the interpreter computes. -/
theorem Sim.reaches (h : Sim T num base c s plan) {o b} (e : c.a.prog.at? c.a.pc = some (.call (.name o) b)) :
    ∃ n, s.ins T = some { kind := .callName, a := n, b } ∧
      Reaches plan num s (fun o => some (num o)) n (c.a.names o) := by
  obtain ⟨num', act, -⟩ := h
  obtain ⟨j, hs', ins, hi⟩ := act.ins_some e
  rw [DescribesInstruction] at hi
  obtain ⟨n, hn⟩ := hi
  exact ⟨n, by simpa only [instructionOf, hn, Option.getD_some] using ins, (act.names hn).reaches act.record.le rfl⟩

/-- So does a coherent call. -/
theorem Sim.qreaches (h : Sim T num base c s plan) {o b} (e : c.a.prog.at? c.a.pc = some (.qcall o b)) :
    ∃ n, s.ins T = some { kind := .qcall, a := n, b } ∧ Reaches plan num s nofun n (c.a.qnames o) := by
  obtain ⟨num', act, -⟩ := h
  obtain ⟨j, hs', ins, hi⟩ := act.ins_some e
  rw [DescribesInstruction] at hi
  obtain ⟨n, hn⟩ := hi
  exact ⟨n, by simpa only [instructionOf, hn, Option.getD_some] using ins, (act.qnames hn).reaches act.record.le rfl⟩

/-- The call of a name: it is answered from outside, or by a handler of a host. -/
private theorem Sim.steps_name (hd : ∀ o, dec (num o) = some o) (h : Sim T num base c s plan) (hM : s.need T ≤ M) {o b}
    (e : c.a.prog.at? c.a.pc = some (.call (.name o) b)) : Steps Θ dec plan num M base c s := by
  obtain ⟨n, ins, reaches⟩ := h.reaches e
  have ⟨num', act, stack, hS, stores, top⟩ := h
  have action : s.action T = none := by simp [Config.action, ins, Instruction.action]
  rw [Steps, Control.next_of_some e, nextInstr]
  generalize c.a.names o = entry at reaches
  cases reaches with
  | outside port name =>
    simp only [qnext, action, inext, Config.pending, step, ins, Option.bind_some, and_self, ite_true, port,
      ← Option.some.inj name, hd, Option.map_some, nextCall, Config.call, hS.m, hS.a, act.pc]
    exact .ask fun x => .done (h.advance (hS.write ..) _)
  | @handler _ _ x F port handler =>
    have whole : cap M x.queryWidth = x.queryWidth := by
      simp only [Config.need, ins, ite_true, port, Option.elim_some] at hM
      exact min_eq_left ((le_max_left ..).trans hM)
    rw [qnext_silent action (by simp [Config.pending, ins, port]), step, ins]
    simp only [ite_true, Config.call, port, whole, nextCall, hS.a]
    refine .done (.of handler (.cons ⟨⟨_, act.next⟩, rfl, rfl, rfl, rfl⟩ stack) ?_ (by simpa using top))
    simpa only [Control.write_stores, Control.push_stores, List.append_nil, handler.store, hS.block _ rfl] using
      Memory.Is.writeTo stores ..

/-- A coherent call: a handler of a host works on the block of the caller, if the caller names that block. -/
private theorem Sim.steps_qcall (h : Sim T num base c s plan) {o b} (e : c.a.prog.at? c.a.pc = some (.qcall o b)) :
    Steps Θ dec plan num M base c s := by
  obtain ⟨n, ins, reaches⟩ := h.qreaches e
  have ⟨num', act, stack, hS, stores, top⟩ := h
  rw [Steps, Control.next_of_some e, nextInstr,
    qnext_silent (by simp [Config.action, ins, Instruction.action]) (by simp [Config.pending, ins])]
  generalize c.a.qnames o = entry at reaches
  cases reaches with
  | @outside o => exact o.elim
  | @handler _ _ x F port handler =>
    simp only [step, ins, ite_true, reduceCtorEq, ite_false, nextQCall, Config.qcall, port, hS.a, act.w]
    split
    · next block =>
      have grow := fun pane => List.append_nil s.callers ▸ handler.append [] [pane]
      refine .done (.of (.mk handler.prog handler.pc (congrArg _ handler.w) handler.store
        (.lent List.getElem?_concat_length block.1 act.pane.lt handler.pane.lt (act.pane.append _)
          (handler.pane.append _)) handler.record (fun _ _ => (grow _).names) fun _ _ => (grow _).qnames)
        (List.append_nil s.callers ▸ (List.Forall₂.cons ⟨⟨_, act.next⟩, rfl, rfl, rfl, rfl⟩ stack).imp
          fun _ _ h => h.append [] _) (by simpa using stores) (by simpa using top))
    · exact .done (act.pc ▸ h.advance hS _)

/-- The call of a text: its qubits are put on top of the bank. -/
private theorem Sim.steps_text (h : Sim T num base c s plan) (hM : s.need T ≤ M) {Ω' Ξ' : Type} [Fintype Ω']
    [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {wid} {emb : Ξ' → Ω'} {A serve serveQ fr b}
    (e : c.a.prog.at? c.a.pc = some (.call (.text wid emb A serve serveQ fr) b)) :
    Steps Θ dec plan num M base c s := by
  obtain ⟨num', act, stack, hS, stores, top⟩ := h
  obtain ⟨j, hs', ins, -⟩ := act.ins_some e
  have whole : cap M (s.S.areg fr.ℓ) = s.S.areg fr.ℓ := by
    simp only [Config.need, ins, instructionOf, reduceCtorEq, ite_false, ite_true] at hM
    exact min_eq_left ((le_max_left ..).trans hM)
  have fresh : (if fr.k.elim 0 (· + 1) = 0 then 0 else s.S.areg (fr.k.elim 0 (· + 1) - 1)) = fr.k.elim 0 s.S.areg := by
    cases fr.k <;> rfl
  obtain ⟨num'', hA, hh⟩ := plan.call act.prog (act.pc ▸ e) ins
  rw [Steps, Control.next_of_some e, qnext_alloc (k := fr.k.elim 0 s.S.areg)
    (by simp [Config.action, ins, instructionOf, Instruction.action, Config.fresh, fresh])
      (by simp [Config.pending, ins, instructionOf])]
  simp only [step, ins, instructionOf, reduceCtorEq, ite_false, ite_true, nextInstr, Config.enter, Config.fresh,
    fresh, whole, Store.guest, hS.a, hS.m, ← top, rel_map_left, rel_map_right]
  have read {n : ℕ} {x : Port} (port : hs'[n]? = some x) : (hs'.map (Port.read s.S))[n]? = some (x.read s.S) := by
    simp [port]
  refine .refl (fun _ => .of (.mk hA rfl rfl stores.length_eq.symm (.base List.getElem?_concat_length fun _ => rfl)
      (by simp) (fun o n hn => ?_) fun o n hn => ?_)
    ((List.Forall₂.cons ⟨⟨_, act.next⟩, rfl, rfl, rfl, rfl⟩ stack).imp fun _ _ h => h.append _ _)
    (List.rel_append stores (.cons ?_ .nil)) ?_) _
  · obtain ⟨j, p, port, bound⟩ := hh _ n hn
    exact act.link _ c.a.names (num' ∘ .inl) (fun _ _ => act.names) (read port) bound
  · obtain ⟨j, p, port, bound⟩ := hh _ n hn
    exact act.link _ c.a.qnames (num' ∘ .inr) (fun _ _ => act.qnames) (read port) bound
  · exact have h := Memory.Is.start ..; ⟨h.r, h.a, h.m⟩
  · simp only [Control.push_qubits]
    omega

/-- The instruction calls nothing. -/
private abbrev Kind.Plain (t : Kind) : Prop := t ≠ .callName ∧ t ≠ .callText ∧ t ≠ .qcall

/-- An instruction that calls nothing changes the position and the store only. -/
private theorem Sim.step_plain (h : Sim T num base c s plan) {i : Instruction} (ins : s.ins T = some i) {a t C'}
    (ht : t = i.next s.S c.a.pc) (hC : (i.act M (a.2.headD 0) s.S).Is C')
    (kind : i.kind.Plain := by exact ⟨nofun, nofun, nofun⟩) :
    Sim T num base (c.advance C' t) (step T M a s) plan := by
  have ⟨_, act, _⟩ := h
  simp only [step, ins, kind, ite_false, ← act.pc, ht]
  exact h.advance hC _

theorem Sim.next (hd : ∀ o, dec (num o) = some o) (h : Sim T num base c s plan) (due : s.due ≤ M)
    (hM : s.need T ≤ M) : Rel (fun r s' => Sim T num base r.1 s' plan) (c.next Θ base) (qnext Θ dec T M s) := by
  rcases e : c.a.prog.at? c.a.pc with _ | i
  · exact h.steps_back due e
  have ⟨num', act, _, hS, _⟩ := h
  obtain ⟨j, hs', ins, -⟩ := act.ins_some e
  have silent {t C'} {n : ℕ} (ht : t = (instructionOf num' j hs' i).next s.S c.a.pc)
      (hC : ((instructionOf num' j hs' i).act M 0 s.S).Is C') (action : (instructionOf num' j hs' i).action s = none)
      (kind : (instructionOf num' j hs' i).kind.Plain := by exact ⟨nofun, nofun, nofun⟩) :
      Rel (S := Θ.effects) (fun r s' => Sim T num base r.1 s' plan) (.done (c.advance C' t, n))
        (qnext Θ dec T M s) := by
    rw [qnext_silent (by simp only [Config.action, ins, action]) (by simp [Config.pending, ins, kind])]
    exact .done (h.step_plain ins ht hC kind)
  cases i with
  | call callee => cases callee; exacts [h.steps_name hd hM e, h.steps_text hM e]
  | qcall => exact h.steps_qcall e
  | atom u =>
    have short : (atomInstruction u).moves s.S ≤ M := by
      cases u <;> simpa only [Config.need, ins, instructionOf, atomInstruction, reduceCtorEq, ite_false] using hM
    exact Control.next_of_some e ▸ silent (by cases u <;> rfl) (hS.act u short 0) (by cases u <;> rfl)
      (by cases u <;> exact ⟨nofun, nofun, nofun⟩)
  | aje => exact Control.next_of_some e ▸ silent (by rw [hS.a]; rfl) hS rfl
  | jz => exact Control.next_of_some e ▸ silent (by rw [hS.r]; rfl) hS rfl
  | jmp => exact Control.next_of_some e ▸ silent rfl hS rfl
  | qgate g rs =>
    rw [Control.next_of_some e, nextInstr, hS.a, act.w, act.win]
    split
    · next named =>
      have action : s.action T = some (.gate g (.ofFn fun j => s.win (s.S.areg (rs j)))) := by
        simpa [Config.action, ins, instructionOf, Instruction.action, List.nodup_ofFn, Function.comp_def] using named
      simp only [qnext, action, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, dite_true, Option.getD_some]
      exact .ask fun _ => .done (h.step_plain ins rfl hS)
    · next unnamed =>
      refine silent rfl hS ?_
      simpa [instructionOf, Instruction.action, List.nodup_ofFn, Function.comp_def] using unnamed
  | measure d r =>
    rw [Control.next_of_some e, nextInstr, hS.a, act.w, act.win]
    split
    · next named =>
      simp only [qnext, Config.action, ins, instructionOf, Instruction.action, named, reduceCtorEq, false_and,
        ite_false, and_self, ite_true]
      exact .ask fun _ => .done (h.step_plain ins rfl (hS.setR ..))
    · next unnamed => exact silent rfl (hS.setR ..) (by simp [instructionOf, Instruction.action, unnamed])

/-- The lengths that the next instruction names are paid for. -/
theorem Sim.need_le (h : Sim T num base c s plan) {es r} (p : (c.next Θ base).Path es r) : s.need T ≤ 64 * r.2 := by
  refine All.path (Φ := fun _ r => s.need T ≤ 64 * r.2) ?_ p
  refine Control.next_cases fun t move => ?_
  have ⟨num', act, _, hS, _⟩ := h
  cases move
  case rest e _ => simp [Config.need, act.ins_none e]
  case back e _ => exact all_map.2 ((Comp.total_free _).mono fun _ _ _ => by simp [Config.need, act.ins_none e])
  case qask o _ _ _ _ | idle o _ _ _ => exact o.elim
  case ask e name | serve e name =>
    obtain ⟨n, ins, reaches⟩ := h.reaches e
    cases name ▸ reaches with
    | _ port => simp [Config.need, ins, port, words, wordBits] <;> omega
  case enter e hv hℓ hn hk hl har =>
    obtain ⟨j, hs, ins, -⟩ := act.ins_some e
    refine all_map.2 ((Comp.total_alloc _).mono fun _ _ _ => ?_)
    simp only [Config.need, ins, instructionOf, reduceCtorEq, ite_false, ite_true, entryCost, hℓ, hn, hS.a]
    omega
  case atom u e =>
    obtain ⟨j, hs, ins, -⟩ := act.ins_some e
    have kind : s.need T = (atomInstruction u).moves s.S := by
      cases u <;> simp only [Config.need, ins, instructionOf, atomInstruction, reduceCtorEq, ite_false]
    exact .done (kind.trans_le ((hS.moves_le u).trans (Nat.le_mul_of_pos_left _ (by decide))))
  all_goals
    obtain ⟨j, hs, ins, -⟩ := act.ins_some ‹_›
    simp [Config.need, ins, instructionOf, Instruction.moves]

theorem qnext_due (due : s.due ≤ M) (need : s.need T ≤ M) : (qnext Θ dec T M s).All fun _ s' => s'.due ≤ M := by
  unfold qnext inext
  split
  · split
    exacts [.done (due_step due need), .ask ⟨0⟩ fun _ => .done (due_step due need)]
  all_goals exact .ask ⟨default⟩ fun _ => .done (due_step due need)

/-- A transition that does nothing to qubits. -/
theorem Sim.next_classical (hd : ∀ o, dec (num o) = some o) (h : Sim T num base c s plan) (due : s.due ≤ M)
    (need : s.need T ≤ M) (classical : Comp.Classical (c.next Θ base)) :
    Rel (fun r s' => Sim T num base r.1 s' plan ∧ s'.due ≤ M) (c.next Θ base) (inext Θ dec T M s) := by
  have next := (h.next (Θ := Θ) hd due need).of_path fun _ _ _ _ p h' => And.intro h' ((qnext_due due need).path p)
  have silent := next.classical_iff.1 classical
  unfold qnext at next silent
  split at next
  · exact next
  all_goals simp_all only [Comp.Classical]

end QL.ProgramTable

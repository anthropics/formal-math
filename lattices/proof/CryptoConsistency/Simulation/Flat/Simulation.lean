/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Flat.Control
public import Crypto.Machine.WellFormed
import Crypto.Words.Memory

/-! # The flat machine simulates the machine, step for step

A call stack without numbers and a state of the flat machine together spell a control state of the machine
(`control`, `Spell`). A transition of the machine is the request of the flat instruction, and it leads to the state that
is spelled afterward (`Spell.step`). -/

namespace Crypto.Complexity.Flat

open ITree Crypto.Comp Prog Requests Function

/-! ## The control state that is spelled -/

/-- A site as code that answers a name. -/
@[expose] public def Site.code (link : ℕ → Link) : Site → Import Empty Empty Empty
  | ⟨P, u, imports, ν, port⟩ =>
    .code ⟨P, 0, (link ν).host.pos, (link ν).host.w, u, fun o => (imports (.inl o)).code link,
      fun o => (imports (.inr o)).code link⟩ (link ν).buf ((link ν).regs port.1) ((link ν).regs port.2)

/-- A site as an activation with window `x` at position `t`. -/
public abbrev Site.act (link : ℕ → Link) (σ : Site) (x : Window) (t : ℕ) : Act Empty Empty :=
  ⟨σ.prog, t, x.pos, x.w, σ.store, fun o => (σ.imports (.inl o)).code link, fun o => (σ.imports (.inr o)).code link⟩

/-- The stack frames below an activation that owns a store or not; `record` gives the words that each is charged. -/
@[expose] public def frames (link : ℕ → Link) (frame : ℕ → CallRecord) (record : ℕ → ℕ) :
    (owns : Bool) → List Place → List (StackFrame Empty Empty)
  | _, [] => []
  | owns, q :: rest =>
    let f := frame rest.length
    ⟨q.site.act link f.caller q.pc, f.dst, f.bits, owns.toNat, f.qubits, record rest.length⟩ ::
      frames link frame record q.owns rest

/-- The control state with the running place `p`. -/
public abbrev control (p : Place) (below : List Place) (s : State) (record : ℕ → ℕ) : Control Empty Empty Unit :=
  ⟨p.site.act s.link s.win p.pc, frames s.link s.frame record p.owns below,
    (List.range (live (p :: below))).map s.store, ()⟩

/-- The call stack and the state spell the control state; the bank holds the qubits of the guests. -/
public inductive Spell (P : Prog Empty Empty) : List Place → State → Control Empty Empty Unit → Prop where
  | mk {p below s} (record) (nested : Nested P (p :: below)) (width : s.width = (control p below s record).qubits) :
      Spell P (p :: below) s (control p below s record)

variable {P : Prog Empty Empty} {k below : List Place} {p q : Place} {σ : Site} {s s' : State}
  {c : Control Empty Empty Unit} {link link' : ℕ → Link} {frame frame' : ℕ → CallRecord} {record record' : ℕ → ℕ}
  {ι : Instruction} {n u : ℕ} {m : Bool}

theorem Site.code_eq : σ.code link = .code (σ.act link (link σ.link).host 0) (link σ.link).buf
    ((link σ.link).regs σ.port.1) ((link σ.link).regs σ.port.2) := by
  cases σ; rfl

/-- The bank holds the qubits of the guests. -/
public theorem Spell.width (h : Spell P k s c) : s.width = c.qubits := by cases h; assumption

/-! ## What is not read may change -/

/-- The dialogue is not read. -/
public theorem Spell.talk (h : Spell P k s c) (d : Dialogue) : Spell P k { s with talk := d } c := by
  cases h with | mk record nested width => exact .mk (s := { s with talk := d }) record nested width

/-- A site reads the links up to the number of its store. -/
theorem Site.Sound.code_congr {d} (h : σ.Sound d) (same : ∀ ν ≤ σ.store, link' ν = link ν) (o) :
    (σ.imports o).code link' = (σ.imports o).code link := by
  induction h with | mk older _ _ ih =>
  rw [Site.code_eq, Site.code_eq, same _ (older o).2]
  simp only [Site.act, ih o fun ν le => same ν (by have := older o; omega)]

/-- What the entry of guest `ν` links is the code of the site that the binding means. -/
theorem Site.Sound.code_bind {d ν port N} {L : Link} (h : σ.Sound d) (lt : σ.store < ν) (t) (mine : N → _) (β) :
    (σ.bind mine ν port β).code (update link ν L) = (σ.act link L.host t).link
      (fun o => (σ.imports (mine o)).code link) L.buf (L.regs port.1) (L.regs port.2) β := by
  have code := h.code_congr (link' := update link ν L) fun ν' le => update_of_ne (le.trans_lt lt).ne ..
  cases β
  exacts [by simp only [Site.bind, Site.code, code, update_self]; rfl, code _]

theorem Nested.act_congr (h : Nested P (p :: below)) (links : ∀ ν < live (p :: below), link' ν = link ν) (x t) :
    p.site.act link' x t = p.site.act link x t := by
  have ⟨lt, _, sound, _⟩ := h.sound
  simp only [Site.act, sound.code_congr fun ν le => links ν (le.trans_lt lt)]

/-- Frames read the links of the live stores and the records of their depths. -/
theorem frames_congr (h : Nested P (p :: below)) (links : ∀ ν < live (p :: below), link' ν = link ν)
    (calls : ∀ d < below.length, frame' d = frame d ∧ record' d = record d) :
    frames link' frame' record' p.owns below = frames link frame record p.owns below := by
  induction below generalizing p with
  | nil => rfl
  | cons q rest ih =>
    replace links ν (hν : ν < live (q :: rest)) := links ν (hν.trans_le (List.sublist_cons_self ..).countP_le)
    rw [frames, frames, (calls _ (by simp)).1, (calls _ (by simp)).2, h.tail.1.act_congr links,
      ih h.tail.1 links fun d hd => calls d (Nat.lt_succ_of_lt hd)]

theorem set_stores (w : ℕ → Store) (C : Store) :
    ((List.range n).map w).set u C = (List.range n).map (update w u C) :=
  List.ext_getElem (by simp) fun j _ _ => by simp [List.getElem_set, update_apply, eq_comm]

theorem modify_stores (w : ℕ → Store) (f : Store → Store) :
    ((List.range n).map w).modify u f = (List.range n).map (update w u (f (w u))) :=
  List.ext_getElem (by simp) fun j _ _ => by simp [List.getElem_modify, update_apply, eq_comm]; grind

theorem getD_stores (w : ℕ → Store) (lt : u < n) : ((List.range n).map w).getD u {} = w u := by simp [lt]

theorem control_C (h : Nested P (p :: below)) : (control p below s record).C = s.store p.site.store :=
  getD_stores _ h.sound.1

/-! ## One step -/

variable (P k s c ι) in
/-- The outcome `r` of a transition from `c` is that of `ι` on the reply `m`. -/
public structure Step (r : Control Empty Empty Unit × ℕ) (m : Bool) : Prop where
  spell : Spell P (next k (ι.taken s)) (ι.act s m) r.1
  /-- the charge pays for the cells moved; a call pays in advance for the words of its result (`Control.owed`) -/
  paid : ι.moved s + r.1.owed ≤ r.2 + c.owed
  /-- every store is as before or is the one that runs next -/
  writes : ∀ u, (ι.act s m).store u = s.store u ∨ (ι.act s m).store u = r.1.C

/-- It is enough to name the place and the records after the step. -/
theorem Step.of_eq {r} (h : Nested P k) (place : next k (ι.taken s) = p :: below)
    (spelled : r.1 = control p below (ι.act s m) record) (width : (ι.act s m).width = r.1.qubits)
    (off : ∀ u ≠ p.site.store, (ι.act s m).store u = s.store u) (paid : ι.moved s + r.1.owed ≤ r.2 + c.owed) :
    Step P k s c ι r m := by
  have nested := place ▸ h.next _
  refine ⟨place ▸ spelled ▸ .mk record nested (spelled ▸ width), paid, fun u => ?_⟩
  exact (em (u = p.site.store)).symm.imp (off u) fun e : u = _ => e ▸ spelled ▸ (control_C nested).symm

section
variable (h : Nested P (p :: below)) (width : s.width = (control p below s record).qubits)
include h width

/-- A step within a program changes its position and its store. -/
theorem Step.local {t : ℕ} (f : Store → Store) (place : next (p :: below) (ι.taken s) = { p with pc := t } :: below)
    (act : ι.act s m = s.upd p.site.store f) (paid : ι.moved s ≤ n) :
    Step P (p :: below) s (control p below s record) ι
      ((control p below s record).advance (f (s.store p.site.store)) t, n) m :=
  .of_eq (record := record) h place (act ▸ Control.ext rfl rfl (set_stores ..) rfl) (act ▸ width)
    (fun _ ne => act ▸ update_of_ne ne ..) (Nat.add_le_add_right paid _)

/-- The same, the store unchanged. -/
theorem Step.stay {t : ℕ} (place : next (p :: below) (ι.taken s) = { p with pc := t } :: below)
    (act : ι.act s m = s) (free : ι.moved s = 0) : Step P (p :: below) s (control p below s record) ι
      ((control p below s record).advance (s.store p.site.store) t, n) m :=
  .local h width id place (by simp [act, State.upd]) (free ▸ n.zero_le)

/-- A call adds a frame at the present depth. -/
theorem Step.push {owns L W x dst bits k w r} (place : next (p :: below) (ι.taken s) = ⟨σ, 0, owns⟩ :: p :: below)
    (act : ι.act s m = { s.push below.length dst bits k x with link := L, store := W })
    (old : ∀ ν < live (p :: below), L ν = s.link ν) (off : ∀ u ≠ σ.store, W u = s.store u)
    (a : r.1.a = σ.act L x 0) (stack : r.1.stack =
      ⟨p.site.act s.link s.win p.pc, dst, bits, owns.toNat, k, w⟩ :: frames s.link s.frame record p.owns below)
    (stores : r.1.stores = (List.range (live (p :: below) + owns.toNat)).map W) (paid : ι.moved s + words bits ≤ r.2) :
    Step P (p :: below) s (control p below s record) ι r m := by
  refine .of_eq (record := update record below.length w) h place (act ▸ Control.ext a (stack.trans ?_) ?_ rfl) ?_
    (act ▸ off) (by simp only [Control.owed, stack, List.map_cons, List.sum_cons]; omega)
  · simp only [frames, State.push, update_self]
    rw [h.act_congr old, frames_congr h old fun d hd => ⟨update_of_ne hd.ne .., update_of_ne hd.ne ..⟩]
  · simpa [List.countP_cons, Bool.toNat] using stores
  · rw [act, Control.qubits, stack, List.map_cons, List.sum_cons, Nat.add_comm]
    exact congrArg (· + k) width

variable {i : Instr p.site.Ω p.site.Ξ} (hi : p.site.prog.at? p.pc = some i)
include hi

omit h width in
theorem next_call {b owns} (e : p.site.callee (live (p :: below)) i b = some (σ, owns)) :
    next (p :: below) b = ⟨σ, 0, owns⟩ :: p :: below := by
  simp only [next, hi, e]

omit h width in
theorem next_goto {b} (e : p.site.callee (live (p :: below)) i b = none) :
    next (p :: below) b = { p with pc := target p.pc i b } :: below := by
  simp only [next, hi, e]

/-- An instruction's transition is the request of the flat instruction. -/
theorem rel_instr (within : (control p below s record).a.Between 0 s.width) :
    let c := control p below s record; let ι := p.site.flat (live (p :: below)) below.length i
    Rel (Step P (p :: below) s c ι) (nextInstr noOracle c s.width i) ((ι.request s).perform s.width) := by
  have held {k} (ix : Fin k → ℕ) : ((∀ j, ix j < s.win.w) ∧ Injective ix) ↔ s.Holds ix := and_congr_right fun lt =>
    ⟨fun inj _ _ e => inj (within.inj _ (lt _) _ (lt _) e), Injective.of_comp (f := s.win.pos)⟩
  rcases i with a | _ | ⟨o | ⟨wid, emb, A, b, bq, fr⟩, r⟩ | _ | ⟨d, r⟩ | ⟨o, r⟩ | _ | _ <;>
    simp only [nextInstr, control_C h, Site.flat, Instruction.request]
  case atom => exact .done (.local h width a.act (next_goto hi rfl) rfl le_rfl)
  case jmp => exact .done (.stay h width (next_goto hi rfl) rfl rfl)
  case aje | jz =>
    refine .done (.stay h width ((next_goto hi rfl).trans ?_) rfl rfl)
    simp only [Instruction.taken]; split <;> simp only [target, *, decide_true, decide_false]
  case qgate =>
    split <;> rename_i e
    · exact ite_eq_left ((held _).1 e) ▸ .ask fun _ => .done (.stay h width (next_goto hi rfl) rfl rfl)
    · exact ite_eq_right (mt (held _).2 e) ▸ .done (.stay h width (next_goto hi rfl) rfl rfl)
  case measure =>
    simp only [← held, forall_const, injective_of_subsingleton, and_true]
    split
    exacts [.ask fun m => .done (.local h width (·.setBit d m) (next_goto hi rfl) rfl (Nat.zero_le _)),
      .done (.local h width (·.setBit d false) (next_goto hi rfl) rfl (Nat.zero_le _))]
  case call.name =>
    rw [Site.code_eq, nextCall, control_C h]
    exact .done (.push h width (next_call hi rfl) rfl (fun _ _ => rfl) (fun _ ne => update_of_ne ne ..) rfl rfl
      ((congrArg (List.modify · _ _) (List.append_nil _)).trans (modify_stores ..))
      (Nat.le_succ_of_le (Nat.add_le_add_right (Nat.div_le_div_right (Nat.le_add_right ..)) _)))
  case qcall =>
    rw [Site.code_eq, nextQCall]
    split <;> rename_i fits
    · have taken : (p.site.flat (live (p :: below)) below.length (.qcall o r)).taken s = true := decide_eq_true fits
      exact .done (.push h width ((congrArg _ taken).trans (next_call hi rfl)) (ite_eq_left taken) (fun _ _ => rfl)
        (fun _ _ => rfl) rfl rfl (List.append_nil _) (Nat.zero_le _))
    · have taken : (p.site.flat (live (p :: below)) below.length (.qcall o r)).taken s = false := decide_eq_false fits
      exact control_C h ▸
        .done (.stay h width (taken ▸ next_goto hi rfl) (ite_eq_right (Bool.ne_true_of_eq_false taken)) rfl)
  case call.text =>
    have ⟨lt, _, sound, _⟩ := h.sound
    simp only [Request.perform_add, rel_map_left, rel_map_right]
    refine .refl (fun _ => .push h width (next_call hi rfl) rfl (fun _ lt => update_of_ne lt.ne ..)
      (fun _ ne => update_of_ne ne ..) ?_ rfl ?_ (by simp only [Instruction.moved, entryCost, words_mul]; omega)) _
    · simp only [Site.act, Sum.elim_inl, Sum.elim_inr, State.push, State.noteLink, sound.code_bind lt p.pc,
        List.length_map, List.length_range]
      rfl
    · simp only [Control.push_stores, Bool.toNat_true, List.range_succ, List.map_append, List.map_singleton,
        update_self]
      exact congrArg (· ++ _) (List.map_congr_left fun u hu => (update_of_ne (List.mem_range.1 hu).ne ..).symm)

end

/-- A halted program returns to its caller. -/
theorem rel_ret (h : Nested P (p :: q :: below)) (width : s.width = (control p (q :: below) s record).qubits)
    (hi : p.site.prog.at? p.pc = none) :
    let c := control p (q :: below) s record; let ι := Instruction.ret p.site.store q.site.store below.length
    Rel (Step P (p :: q :: below) s c ι) (nextRet noOracle c) ((ι.request s).perform s.width) := by
  have top : s.width = (s.frame below.length).qubits + _ := width
  simp only [nextRet, frames, Instruction.request, Request.perform_sub (top ▸ Nat.le_add_right ..), rel_map_left,
    rel_map_right]
  refine .refl (fun _ => .of_eq (p := { q with pc := q.pc + 1 }) (record := record) h (by simp only [next, hi])
    (Control.ext rfl rfl ?_ rfl) (Nat.sub_eq_of_eq_add (top.trans (Nat.add_comm ..))) (fun _ ne => update_of_ne ne ..)
    ?_) _
  · have kept : live (p :: q :: below) - p.owns.toNat = live (q :: below) := by
      rw [live, List.countP_cons]; cases p.owns <;> rfl
    rw [Control.pop_stores, control_C h, List.length_map, List.length_range, kept, ← List.map_take, List.take_range,
      Nat.min_eq_left (kept ▸ Nat.sub_le ..), getD_stores _ h.tail.1.sound.1]
    exact set_stores ..
  · have := words_eq (s.frame below.length).bits
    simp only [Instruction.moved, Control.owed, Control.pop_stack, frames, List.tail_cons, List.map_cons, List.sum_cons]
    omega

/-- A transition of the machine is a step of the flat machine. -/
public theorem Spell.step (h : Spell P k s c) (within : c.a.Between 0 s.width) (live : ¬c.Final) :
    ∃ ι, instr k = some ι ∧ Rel (Step P k s c ι) (c.next noOracle 0) ((ι.request s).perform s.width) := by
  obtain @⟨p, below, _, record, nested, width⟩ := h
  rcases hi : p.site.prog.at? p.pc with _ | i <;> simp only [Control.next, instr, hi, Nat.zero_add, ← width]
  · obtain _ | ⟨q, below⟩ := below
    exacts [(live ⟨rfl, at?_eq_none_iff.1 hi⟩).elim, ⟨_, rfl, rel_ret nested width hi⟩]
  · exact ⟨_, rfl, rel_instr nested width hi within⟩

/-! ## The ends of a run -/

/-- The start of a run is spelled by the start of the flat machine. -/
public theorem Spell.start (ps : List ℕ) (x : List Word) (o : Trace noOracle) :
    Spell P (numbering P (flatten P).first) (.start ps x o) (.root P 0 id 0 (.start ps x)) := by
  simp only [flatten, Equiv.apply_symm_apply]
  convert Spell.mk (P := P) (s := .start ps x o) 0 (.main (.inl rfl)) rfl using 1
  exact Control.ext congr(Act.mk P 0 id 0 0 $(funext nofun) $(funext nofun)) rfl rfl rfl

/-- At a final control state the flat machine has halted, and the final store is store 0. -/
public theorem Spell.final (h : Spell P k s c) (final : c.Final) : instr k = none ∧ c.C = s.store 0 := by
  obtain @⟨p, _ | _, _, record, nested, -⟩ := h
  · refine ⟨by simp only [instr, at?_eq_none_iff.2 final.2], control_C nested ▸ ?_⟩
    cases nested; rfl
  · cases final.1

end Crypto.Complexity.Flat

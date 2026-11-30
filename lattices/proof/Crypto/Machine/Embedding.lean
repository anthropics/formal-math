/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Crypto.Machine.Paths
public import Crypto.Machine.Tree

/-! # A run inside a frame

A control state is embedded in a larger one by moving its qubits and store numbers, putting imports for its oracles and
stack frames below its stack. Transitions other than calls of oracles commute with the embedding, and a run does not
depend on where its qubits lie (`tree_root`). -/

namespace Crypto.Prog

open ITree Crypto.Comp

variable {Ω₀ Ξ₀ Ω Ξ : Type}

/-- The state is about to call an oracle. -/
public inductive Control.Calls (c : Control Ω Ξ Unit) : Prop where
  | call {o r o'} : c.a.prog.at? c.a.pc = some (.call (.name o) r) → c.a.names o = .oracle o' → Calls c
  | qcall {o r o'} : c.a.prog.at? c.a.pc = some (.qcall o r) → c.a.qnames o = .oracle o' → Calls c

/-- Where a run over `Ω`, `Ξ` is put inside one over `Ω₀`, `Ξ₀`. -/
public structure Embedding (Ω₀ Ξ₀ Ω Ξ : Type) : Type 1 where
  /-- the renaming of qubits -/
  ρ : ℕ → ℕ
  /-- the window of an activation on the first store, past its width -/
  τ : ℕ → ℕ
  /-- what stands for the oracles -/
  names : Ω → Import Ω₀ Ξ₀ Ω₀
  qnames : Ξ → Import Ω₀ Ξ₀ Ξ₀
  /-- the stack frames below -/
  stack : List (StackFrame Ω₀ Ξ₀)
  /-- the stores before the run's first store, and those between it and the stores of its guests -/
  (older newer : List Store)

namespace Embedding
variable (E : Embedding Ω₀ Ξ₀ Ω Ξ)

/-- The number of a store. -/
@[expose] public def number : ℕ → ℕ
  | 0 => E.older.length
  | i + 1 => E.older.length + (E.newer.length + i + 1)

/-- The window of an activation on store `i` with `w` qubits. -/
@[expose] public def window (i w : ℕ) (win : ℕ → ℕ) : ℕ → ℕ :=
  fun j => if j < w ∨ i ≠ 0 then E.ρ (win j) else E.τ (j - w)

/-- The import with `table o` for oracle `o` and its code embedded. -/
@[expose] public def entry {N N₀ : Type} (table : N → Import Ω₀ Ξ₀ N₀) : Import Ω Ξ N → Import Ω₀ Ξ₀ N₀
  | .oracle o => table o
  | .code ⟨P, pc, win, w, i, names, qnames⟩ buf m n =>
      .code ⟨P, pc, E.window i w win, w, E.number i, fun o => entry E.names (names o),
        fun o => entry E.qnames (qnames o)⟩ buf m n

/-- The embedded activation. -/
public abbrev act (a : Act Ω Ξ) : Act Ω₀ Ξ₀ :=
  ⟨a.prog, a.pc, E.window a.store a.w a.win, a.w, E.number a.store, fun o => E.entry E.names (a.names o),
    fun o => E.entry E.qnames (a.qnames o)⟩

@[simp] public theorem entry_oracle {N N₀ : Type} (table : N → Import Ω₀ Ξ₀ N₀) (o : N) :
    E.entry table (.oracle o) = table o := by rw [entry]

@[simp] public theorem entry_code {N N₀ : Type} (table : N → Import Ω₀ Ξ₀ N₀) (h : Act Ω Ξ) (buf m n : ℕ) :
    E.entry table (.code h buf m n) = .code (E.act h) buf m n := by cases h; rw [entry]

theorem entry_link (a : Act Ω Ξ) {N N₁ N₀ : Type} (table : N₁ → Import Ω₀ Ξ₀ N₀) (mine : N → Import Ω Ξ N₁)
    (buf m n : ℕ) (b : Binding a.Ω a.Ξ N) :
    E.entry table (a.link mine buf m n b) = (E.act a).link (fun o => E.entry table (mine o)) buf m n b := by
  cases b <;> simp [Act.link]

/-- The embedded stack frame. -/
public abbrev pending (f : StackFrame Ω Ξ) : StackFrame Ω₀ Ξ₀ := { f with caller := E.act f.caller }

/-- The stores among those of `E`. -/
@[expose] public def stores (l : List Store) : List Store := E.older ++ l.headD {} :: (E.newer ++ l.tail)

/-- The embedded control state. -/
@[expose] public def control (c : Control Ω Ξ Unit) : Control Ω₀ Ξ₀ Unit :=
  ⟨E.act c.a, c.stack.map E.pending ++ E.stack, E.stores c.stores, ()⟩

section
variable {l : List Store} (e : l.length = E.older.length)
include e

theorem entry_older {N N₀ : Type} (table : N → Import Ω₀ Ξ₀ N₀) :
    (x : Import Ω Ξ N) → entry { E with older := l } table x = E.entry table x
  | .oracle _ => by simp only [entry_oracle]
  | .code ⟨_, _, _, _, i, names, qnames⟩ .. => by
    have number : number { E with older := l } i = E.number i := by cases i <;> simp only [number, e]
    rw [entry, entry, number, funext fun o => entry_older E.names (names o),
      funext fun o => entry_older E.qnames (qnames o)]
    rfl

/-- Of the older stores only their number matters. -/
public theorem control_older (c : Control Ω Ξ Unit) : control { E with older := l } c =
    { E.control c with stores := stores { E with older := l } c.stores } := by
  have act (a : Act Ω Ξ) : act { E with older := l } a = E.act a := by
    simpa using E.entry_older e E.names (.code a 0 0 0)
  have pending : pending { E with older := l } = E.pending :=
    funext fun f => congrArg ({ f with caller := · }) (act f.caller)
  simp only [control, act, pending]

end

/-- The qubits of the guests below. -/
@[expose] public def qubits : ℕ := (E.stack.map (·.qubits)).sum

/-- The space held below. -/
@[expose] public noncomputable def held : ℕ :=
  (E.older.map Store.fp).sum + (E.newer.map Store.fp).sum + (E.stack.map fun f => f.qubits + f.record).sum

public theorem qubits_control (c : Control Ω Ξ Unit) : (E.control c).qubits = c.qubits + E.qubits := by
  simp [control, Control.qubits, qubits, Function.comp_def]

public theorem fp_control (c : Control Ω Ξ Unit) : (E.control c).fp = c.fp + E.held := by
  obtain ⟨a, st, _ | ⟨C, l⟩, _⟩ := c <;> simp [control, Control.fp, held, stores, Function.comp_def, Store.fp] <;> omega

public theorem getD_stores (l : List Store) (i : ℕ) : (E.stores l).getD (E.number i) {} = l.getD i {} := by
  rcases l with _ | ⟨C, l⟩ <;> cases i <;> simp [stores, number, List.getElem?_append_right]

@[simp] public theorem control_C (c : Control Ω Ξ Unit) : (E.control c).C = c.C := E.getD_stores ..

public theorem not_final {c : Control Ω Ξ Unit} (h : ¬c.Final) : ¬(E.control c).Final :=
  fun h' => h ⟨List.map_eq_nil_iff.1 (List.append_eq_nil_iff.1 h'.1).1, h'.2⟩

theorem modify_append_add (l l' : List Store) (i : ℕ) (f : Store → Store) :
    (l ++ l').modify (l.length + i) f = l ++ l'.modify i f := by
  induction l <;> simp [Nat.add_right_comm, *]

section
variable {l : List Store} (hl : l ≠ [])
include hl

theorem stores_modify (i : ℕ) (f : Store → Store) : E.stores (l.modify i f) = (E.stores l).modify (E.number i) f := by
  obtain _ | ⟨C, l⟩ := l
  · exact (hl rfl).elim
  cases i
  exacts [(modify_append_add E.older (C :: (E.newer ++ l)) 0 f).symm, by simp [stores, number, modify_append_add]]

theorem stores_set (i : ℕ) (C : Store) : E.stores (l.set i C) = (E.stores l).set (E.number i) C := by
  simp only [List.set_eq_modify, E.stores_modify hl]

theorem stores_append (new : List Store) : E.stores (l ++ new) = E.stores l ++ new := by
  obtain _ | ⟨C, l⟩ := l
  · exact (hl rfl).elim
  simp [stores]

end

theorem stores_take {l : List Store} {k : ℕ} (hk : k < l.length) :
    E.stores (l.take (l.length - k)) = (E.stores l).take ((E.stores l).length - k) := by
  have ne : l.take (l.length - k) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have split := E.stores_append ne (l.drop (l.length - k))
  rw [List.take_append_drop] at split
  rw [split, List.take_left']
  simp; omega

section
variable {c : Control Ω Ξ Unit} (hc : c.Balanced)
include hc

theorem length_stores : (E.control c).stores.length = E.number c.stores.length := by
  obtain ⟨a, st, _ | ⟨C, l⟩, _⟩ := c
  · exact (hc.stores_ne_nil rfl).elim
  simp [control, stores, number, Nat.add_assoc]

public theorem control_advance (C : Store) (t : ℕ) : E.control (c.advance C t) = (E.control c).advance C t :=
  congrArg (Control.mk _ _ · ()) (E.stores_set hc.stores_ne_nil ..)

theorem control_write (i buf : ℕ) (ws : List Word) :
    E.control (c.write i buf ws) = (E.control c).write (E.number i) buf ws :=
  congrArg (Control.mk _ _ · ()) (E.stores_modify hc.stores_ne_nil ..)

theorem control_push (h : Act Ω Ξ) (dst bits : ℕ) (new : List Store) (k m : ℕ) :
    E.control (c.push h dst bits new k m) = (E.control c).push (E.act h) dst bits new k m :=
  congrArg (Control.mk _ _ · ()) (E.stores_append hc.stores_ne_nil new)

theorem control_pop {f st} (e : c.stack = f :: st) :
    E.control (c.pop f) = (E.control c).pop (E.pending f) := by
  have lt : f.stores < c.stores.length := by
    rw [hc, Control.guests, e, List.map_cons, List.sum_cons]; omega
  have ne : c.stores.take (c.stores.length - f.stores) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  refine Control.ext rfl (by simp [control, e]) ?_ rfl
  rw [Control.pop_stores, control_C]
  simp only [control, Control.pop_stores, ← E.stores_take lt, E.stores_set ne, getD_stores]

/-- The guest of an embedded activation. -/
theorem act_guest {base base₀ : ℕ} (hρ : ∀ i, E.ρ (base + i) = base₀ + (i + E.qubits)) {Ω' Ξ' : Type}
    (ar : Arity Ω' Ξ') (A : Prog Ω' Ξ') (h hq) (buf k : ℕ) :
    E.act (c.a.guest ar A h hq buf (base + c.qubits) k c.stores.length) =
      (E.act c.a).guest ar A h hq buf (base₀ + (E.control c).qubits) k (E.control c).stores.length := by
  have pos : c.stores.length ≠ 0 := by rw [hc]; omega
  have win : E.window c.stores.length k (base + c.qubits + ·) = (base₀ + (E.control c).qubits + ·) := by
    funext j; simp only [window, pos, ne_eq, not_false_eq_true, or_true, ite_true, Nat.add_assoc, hρ, qubits_control]
    omega
  simp only [act, Act.guest, win, E.length_stores hc, entry_link]

end

/-- Embedding coherent code with a block of the window of `g`. -/
theorem act_lend (h g : Act Ω Ξ) {v b : ℕ} (hb : v + b ≤ g.w) :
    E.act (h.lend b fun i => g.win (v + i)) = (E.act h).lend b fun i => (E.act g).win (v + i) := by
  have win : E.window h.store (b + h.w) (fun i => if i < b then g.win (v + i) else h.win (i - b)) =
      fun i => if i < b then E.window g.store g.w g.win (v + i) else E.window h.store h.w h.win (i - b) := by
    funext i
    by_cases hi : i < b
    · simp [window, hi, Nat.lt_add_right, (Nat.add_lt_add_left hi v).trans_le hb]
    · simp [window, hi, Nat.sub_lt_iff_lt_add', Nat.not_lt.1 hi, Nat.sub_add_eq]
  simp only [act, Act.lend, win]

variable {Θ : QSig Ω Ξ} {Θ₀ : QSig Ω₀ Ξ₀}

/-- A transition without oracle call, `n` qubits being held by guests, and its image under `E`. -/
public inductive Moved (n : ℕ) : Transition Θ → Transition Θ₀ → Prop where
  | silent {r} : r.1.qubits = n → Moved n (.done r) (.done (E.control r.1, r.2))
  | gate {g r} {q : Fin g.numQubits → ℕ} : r.1.qubits = n →
      Moved n (.ask (.gate g) q fun _ => .done r)
        (.ask (.gate g) (fun j => E.ρ (q j)) fun _ => .done (E.control r.1, r.2))
  | measure {q : ℕ} {r : Bool → Control Ω Ξ Unit × ℕ} : (∀ m, (r m).1.qubits = n) →
      Moved n (.ask .measure q fun m => .done (r m)) (.ask .measure (E.ρ q) fun m => .done (E.control (r m).1, (r m).2))
  | alloc {k : ℕ} {r} : r.1.qubits = n + k →
      Moved n (.ask .alloc k fun _ => .done r) (.ask .alloc k fun _ => .done (E.control r.1, r.2))
  | free {k : ℕ} {r} : r.1.qubits + k = n →
      Moved n (.ask .free k fun _ => .done r) (.ask .free k fun _ => .done (E.control r.1, r.2))

public theorem moved_next {base base₀ : ℕ} (hρ : ∀ i, E.ρ (base + i) = base₀ + (i + E.qubits)) {c : Control Ω Ξ Unit}
    (hn : c.Balanced) (hc : ¬c.Final) : c.Calls ∨ E.Moved c.qubits (c.next Θ base) ((E.control c).next Θ₀ base₀) := by
  have win {j} (h : j < c.a.w) : (E.control c).a.win j = E.ρ (c.a.win j) := ite_eq_left (.inl h)
  have w : (E.control c).a.w = c.a.w := rfl
  have pc : (E.control c).a.pc = c.a.pc := rfl
  have advance (C t) := (E.control_advance hn C t).symm
  cases hi : c.a.prog.at? c.a.pc with
  | none =>
    refine .inr ?_
    rw [Control.next_of_none hi, Control.next_of_none (c := E.control c) hi]
    rcases e : c.stack with _ | ⟨f, st⟩
    · exact (hc ⟨e, at?_eq_none_iff.1 hi⟩).elim
    have e' : (E.control c).stack = E.pending f :: (st.map E.pending ++ E.stack) := by simp [control, e]
    have := c.pop_qubits e
    simp only [nextRet, e, e', free, ← E.control_pop hn e]
    split
    exacts [.silent (by dsimp only; omega), .free this]
  | some i =>
    rw [Control.next_of_some hi, Control.next_of_some (c := E.control c) hi]
    rcases i with u | _ | ⟨o | ⟨wid, emb, A, h, hq, fr⟩, r⟩ | ⟨g, rs⟩ | ⟨d, r⟩ | ⟨o, r⟩ | _ | _ <;>
      simp only [nextInstr, control_C, w, pc, advance]
    case call.name =>
      rcases e : c.a.names o with _ | ⟨h, buf, m, n⟩
      · exact .inl (.call hi e)
      have e' : (E.control c).a.names o = .code (E.act h) buf m n := (congrArg _ e).trans (E.entry_code ..)
      simp only [e', nextCall, control_C, ← E.control_push hn, ← E.control_write (hn.push ..)]
      exact .inr (.silent (Nat.zero_add _))
    case qcall =>
      rcases e : c.a.qnames o with _ | ⟨h, buf, m, n⟩
      · exact .inl (.qcall hi e)
      have e' : (E.control c).a.qnames o = .code (E.act h) buf m n := (congrArg _ e).trans (E.entry_code ..)
      simp only [e', nextQCall, control_C, w, pc, advance]
      split
      · next hb => exact .inr (E.act_lend h c.a hb.2 ▸ E.control_push hn .. ▸ .silent (Nat.zero_add _))
      · exact .inr (.silent rfl)
    case call.text =>
      refine .inr (E.act_guest hn hρ .. ▸ E.control_push hn .. ▸ ?_)
      unfold alloc
      split
      · next h0 => exact .silent (by simp [h0])
      · exact .alloc (Nat.add_comm ..)
    case qgate =>
      split
      · next h => simp only [fun j => win (h.1 j)]; exact .inr (.gate rfl)
      · exact .inr (.silent rfl)
    case measure =>
      split
      · next h => rw [win h]; exact .inr (.measure fun _ => rfl)
      · exact .inr (.silent rfl)
    all_goals exact .inr (.silent rfl)

end Embedding

/-! ## An activation at the outermost level -/

variable {Θ : QSig Ω Ξ} {P : Prog Ω Ξ} {w pc : ℕ} {C : Store}

/-- The embedding under stack frames `st` and their stores `newer`: same oracles, first store. -/
public abbrev Embedding.under (ρ τ : ℕ → ℕ) (st : List (StackFrame Ω Ξ)) (newer : List Store) : Embedding Ω Ξ Ω Ξ :=
  ⟨ρ, τ, .oracle, .oracle, st, [], newer⟩

public theorem next_under {ρ τ : ℕ → ℕ} {st : List (StackFrame Ω Ξ)} {newer : List Store} {base base₀ : ℕ}
    (hρ : ∀ i, ρ (base + i) = base₀ + (i + (st.map (·.qubits)).sum)) {c : Control Ω Ξ Unit} (hn : c.Balanced)
    (hc : ¬c.Final) : ((Embedding.under ρ τ st newer).control c).next Θ base₀ =
    (rename ρ (c.next Θ base)).map fun r => ((Embedding.under ρ τ st newer).control r.1, r.2) := by
  set E := Embedding.under ρ τ st newer
  have advance (C t) := (E.control_advance hn C t).symm
  rcases E.moved_next (Θ := Θ) (Θ₀ := Θ) hρ hn hc with h | h
  · cases h with
    | @call o r o' hi e =>
      have e' : (E.control c).a.names o = .oracle o' := (congrArg _ e).trans (E.entry_oracle ..)
      rw [Control.next_of_some hi, Control.next_of_some (c := E.control c) hi]
      simp only [nextInstr, e, e', nextCall, E.control_C, advance]; rfl
    | @qcall o r o' hi e =>
      have e' : (E.control c).a.qnames o = .oracle o' := (congrArg _ e).trans (E.entry_oracle ..)
      have w : (E.control c).a.w = c.a.w := rfl
      rw [Control.next_of_some hi, Control.next_of_some (c := E.control c) hi]
      simp only [nextInstr, e, e', nextQCall, E.control_C, advance, w]
      split
      · next hb =>
        have win (j : Fin (Θ.block o')) : (E.control c).a.win (c.C.aregs r + j) = ρ (c.a.win (c.C.aregs r + j)) :=
          ite_eq_left (.inl ((Nat.add_lt_add_left j.2 _).trans_le hb.2))
        simp only [win]; rfl
      · rfl
  · generalize c.next Θ base = t, Control.next Θ base₀ _ = t' at h
    cases h <;> rfl

theorem tree_under {ρ τ : ℕ → ℕ} {base base₀ : ℕ} (hρ : ∀ i, ρ (base + i) = base₀ + i) (f : ℕ) {c : Control Ω Ξ Unit}
    (hn : c.Balanced) : ((Embedding.under ρ τ [] []).control c).tree Θ base₀ f = rename ρ (c.tree Θ base f) := by
  have fp (c : Control Ω Ξ Unit) : ((Embedding.under ρ τ [] []).control c).fp = c.fp := Embedding.fp_control ..
  have final {c : Control Ω Ξ Unit} (h : c.Final) : ((Embedding.under ρ τ [] []).control c).Final :=
    ⟨by simp [Embedding.control, h.1], h.2⟩
  induction f generalizing c with
  | zero | succ f ih =>
    by_cases hc : c.Final
    · rw [Control.tree_final hc, Control.tree_final (final hc), fp, Embedding.control_C]; rfl
    first
    | rw [Control.tree_zero hc, Control.tree_zero (Embedding.not_final _ hc)]; exact (ask_abort ..).symm
    | have hs := hn.next (Θ := Θ) (base := base)
      rw [Control.tree_succ hc, Control.tree_succ (Embedding.not_final _ hc), next_under (st := []) hρ hn hc, fp]
      rcases c.next_shape (Θ := Θ) (base := base) with ⟨r, e⟩ | ⟨e, q, r, -, e⟩ <;> rw [e] at hs ⊢
      · simp [ih hs.result]
      · simp [fun x => ih (hs.next x).result]

/-- The outermost activation on `0, …, w - 1`, embedded at the window `win`. -/
public theorem control_under_root (win : ℕ → ℕ) (top : ℕ) (st : List (StackFrame Ω Ξ)) (newer : List Store) :
    (Embedding.under (placement win w top) (fun i => win (w + i)) st newer).control (.root P pc id w C) =
      ⟨.root P pc win w, st, C :: newer, ()⟩ := by
  have : (Embedding.under (placement win w top) (fun i => win (w + i)) st newer).window 0 w id = win := by
    funext j
    by_cases h : j < w
    · exact (ite_eq_left (.inl h)).trans (placement_of_lt h)
    · exact (ite_eq_right (by simpa using h)).trans (congrArg win (by omega))
  simp [Embedding.control, Embedding.act, this, Embedding.stores, Embedding.number]

/-- The run on any window is the run on `0, …, w - 1`, moved. -/
public theorem tree_root (win : ℕ → ℕ) (top fuel : ℕ) :
    (Control.root P pc win w C).tree Θ top fuel = place win w top (P.tree Θ w pc C fuel) :=
  (congrArg _ (control_under_root win top [] [])).symm.trans (tree_under (placement_add win w top) fuel rfl)

end Crypto.Prog

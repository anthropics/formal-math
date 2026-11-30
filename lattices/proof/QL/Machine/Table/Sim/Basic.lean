/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Table.Plan
public import Crypto.Machine.Certificates
import Crypto.Words.Memory
import QL.Comb.List.Basic
import QL.Comb.List.Lookup
import QL.Comb.List.Related

/-! # A configuration of the interpreter stands for a configuration of the trusted machine -/

public section

namespace QL.ProgramTable

open Crypto Prog ITree

variable {T : Table} {plan : Plan T} {Ω : Type} {num : Ω → ℕ}

/-- The store `C` has the contents of `S`. -/
structure Memory.Is (S : Memory) (C : Store) : Prop where
  r : C.regs = S.reg
  a : C.aregs = S.areg
  m : C.mem = S.word

/-- Window `p` is the function `f`. -/
inductive PaneIs (W : List Pane) : ℕ → (ℕ → ℕ) → Prop
  | base {p v g h f} : W[p]? = some ⟨0, v, g, h⟩ → (∀ j, f j = v + j) → PaneIs W p f
  | lent {p b v g h f f'} : W[p]? = some ⟨b, v, g, h⟩ → 0 < b → g < p → h < p → PaneIs W g f → PaneIs W h f' →
      PaneIs W p fun i => if i < b then f (v + i) else f' (i - b)

namespace PaneIs

variable {W : List Pane} {p : ℕ} {f : ℕ → ℕ} (h : PaneIs W p f)
include h

theorem lt : p < W.length := by cases h <;> exact (List.getElem?_eq_some_iff.1 ‹_›).1

theorem append (W' : List Pane) : PaneIs (W ++ W') p f := by
  induction h with
  | base e hf => exact .base (get_of_prefix (List.prefix_append ..) e) hf
  | lent e pos hg hh _ _ ih ih' => exact .lent (get_of_prefix (List.prefix_append ..) e) pos hg hh ih ih'

private theorem walk {n : ℕ} (hn : p ≤ n) (j : ℕ) :
    f j = (W.getD ((descend W)^[n] (p, j)).1 {}).v + ((descend W)^[n] (p, j)).2 := by
  induction h generalizing n j with
  | base e hf => rw [Function.iterate_fixed (by simp [descend, e]), hf]; simp [e]
  | lent e pos hg hh _ _ ih ih' =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Function.iterate_succ_apply, descend, List.getD_eq_getElem?_getD, e, Option.getD_some, pos.ne',
      ite_false]
    split
    exacts [ih (by omega) _, ih' (by omega) _]

theorem eq_position : f = position W p := funext (h.walk h.lt.le)

end PaneIs

section
variable (plan num) (L : List Caller) (W : List Pane)

mutual
/-- The activation `a`, whose names have the numbers `num'`, is `t`, among the records `L` and the windows `W`. -/
inductive ActIs : (a : Act Ω Empty) → (a.Ω ⊕ a.Ξ → Option ℕ) → Active → Prop
  | mk {a : Act Ω Empty} {num' : a.Ω ⊕ a.Ξ → Option ℕ} {t : Active} (prog : plan.mem num' a.prog t.k) (pc : a.pc = t.pc)
      (w : a.w = t.w) (store : a.store = t.u) (pane : PaneIs W t.p a.win) (record : t.l < L.length)
      (names : ∀ o n, num' (.inl o) = some n → ImportIs (fun o => some (num o)) (a.names o) n t.l)
      (qnames : ∀ o n, num' (.inr o) = some n → ImportIs nofun (a.qnames o) n t.l) : ActIs a num' t
/-- The name number `n` in the record `l` means `e`; `tag` numbers the oracles. -/
inductive ImportIs : {N : Type} → (tag : N → Option ℕ) → (e : Import Ω Empty N) → (n l : ℕ) → Prop
  | oracle {N : Type} {tag : N → Option ℕ} {o n} : tag o = some n → ImportIs tag (.oracle o) n 0
  | code {N : Type} {tag : N → Option ℕ} {h num' n l} {F : Caller} {x : Port} : l ≠ 0 → L[l]? = some F →
      F.ws[n]? = some x → x.pass = 0 → ActIs h num' { F.host with k := x.text, pc := 0 } →
      ImportIs tag (.code h F.buf x.queryWidth x.answerWidth) n l
  | same {N : Type} {tag : N → Option ℕ} {e n l m} {F : Caller} {x : Port} : l ≠ 0 → L[l]? = some F →
      F.ws[n]? = some x → x.pass = m + 1 → F.host.l < l → ImportIs tag e m F.host.l → ImportIs tag e n l
end

/-- The stack frames correspond; the caller goes on at its next position. -/
structure WaitIs (f : StackFrame Ω Empty) (d : Waiting) : Prop where
  caller : ∃ num', ActIs plan num L W (f.caller.goto (f.caller.pc + 1)) num' d.caller
  dst : f.dst = d.dst
  bits : f.bits = d.bits
  stores : f.stores = d.stores
  qubits : f.qubits = d.qubits

end

/-- `s` is the configuration `c`, in which `base` qubits lie below those of the guests. -/
@[expose] def Sim (T : Table) (num₀ : Ω → ℕ) (base : ℕ) (c : Control Ω Empty Unit) (s : Config)
    (plan : Plan T := .all T) : Prop :=
  ∃ num, ActIs plan num₀ s.callers s.panes c.a num s.a ∧
    List.Forall₂ (WaitIs plan num₀ s.callers s.panes) c.stack s.stack ∧ s.S.Is c.C ∧
    List.Forall₂ Memory.Is s.stores c.stores ∧ s.top = base + c.qubits

section
variable {L : List Caller} {W : List Pane} (L' : List Caller) (W' : List Pane)

mutual
theorem ActIs.append {a num' t} : ActIs plan num L W a num' t → ActIs plan num (L ++ L') (W ++ W') a num' t
  | .mk prog pc w store pane record names qnames =>
    .mk prog pc w store (pane.append W') (by rw [List.length_append]; omega)
      (fun o n e => (names o n e).append) fun o n e => (qnames o n e).append
theorem ImportIs.append {N : Type} {tag : N → Option ℕ} {e n l} :
    ImportIs plan num L W tag e n l → ImportIs plan num (L ++ L') (W ++ W') tag e n l
  | .oracle e => .oracle e
  | .code inner record port served h => .code inner (get_of_prefix (List.prefix_append ..) record) port served h.append
  | .same inner record port passed lt h =>
    .same inner (get_of_prefix (List.prefix_append ..) record) port passed lt h.append
end

theorem WaitIs.append {f d} (h : WaitIs plan num L W f d) : WaitIs plan num (L ++ L') (W ++ W') f d :=
  { h with caller := h.caller.imp fun _ h => h.append L' W' }

namespace ActIs

variable {a : Act Ω Empty} {num' : a.Ω ⊕ a.Ξ → Option ℕ} {t : Active} (h : ActIs plan num L W a num' t)
include h

theorem prog : plan.mem num' a.prog t.k := by cases h; assumption
theorem pc : a.pc = t.pc := by cases h; assumption
theorem w : a.w = t.w := by cases h; assumption
theorem store : a.store = t.u := by cases h; assumption
theorem pane : PaneIs W t.p a.win := by cases h; assumption
theorem record : t.l < L.length := by cases h; assumption

theorem names {o n} (e : num' (.inl o) = some n) : ImportIs plan num L W (fun o => some (num o)) (a.names o) n t.l := by
  cases h with | mk _ _ _ _ _ _ names => exact names o n e

theorem qnames {o n} (e : num' (.inr o) = some n) : ImportIs plan num L W nofun (a.qnames o) n t.l := by
  cases h with | mk _ _ _ _ _ _ _ qnames => exact qnames o n e

/-- Another text of the same names, at another position. -/
theorem text {P : Prog a.Ω a.Ξ} {k : ℕ} (mem : plan.mem num' P k) (j : ℕ) :
    ActIs plan num L W { a with prog := P, pc := j } num' { t with k, pc := j } :=
  .mk mem rfl h.w h.store h.pane h.record (fun _ _ => h.names) fun _ _ => h.qnames

theorem goto (j : ℕ) : ActIs plan num L W (a.goto j) num' { t with pc := j } := h.text h.prog j

theorem next : ActIs plan num L W (a.goto (a.pc + 1)) num' t.next := h.pc ▸ h.goto _

/-- What the guest of `a`, whose ports are `ws`, finds at the port `x`. -/
theorem link {N N₀ : Type} {tag : N₀ → Option ℕ} (mine : N → Import Ω Empty N₀) (own : N → Option ℕ)
    (hm : ∀ o m, own o = some m → ImportIs plan num L W tag (mine o) m t.l) {ws : List Port} {x : Port} {n buf : ℕ}
    (port : ws[n]? = some x) {b : Binding a.Ω a.Ξ N} (bound : BoundTo (plan.mem num') own x.text x.pass b) :
    ImportIs plan num (L ++ [⟨ws, buf, { t with k := 0, pc := 0 }⟩]) (W ++ W') tag
      (a.link mine buf x.queryWidth x.answerWidth b) n
      L.length := by
  have inner : L.length ≠ 0 := (Nat.zero_lt_of_lt h.record).ne'
  cases b with
  | code P => exact .code inner List.getElem?_concat_length port bound.1 ((h.text bound.2 0).append _ _)
  | same o =>
    obtain ⟨m, named, passed⟩ := bound
    exact .same inner List.getElem?_concat_length port passed h.record ((hm o m named).append _ _)

end ActIs

end

theorem ActIs.ins {a : Act Ω Empty} {num' : a.Ω ⊕ a.Ξ → Option ℕ} {s : Config} {L W}
    (h : ActIs plan num L W a num' s.a) : (a.prog.at? s.pc).elim (s.ins T = none)
      fun i => ∃ k hs, s.ins T = some (instructionOf num' k hs i) ∧ DescribesInstruction T num' k hs i :=
  (plan.stands h.prog).get s.pc

theorem ActIs.ins_none {a : Act Ω Empty} {num' : a.Ω ⊕ a.Ξ → Option ℕ} {s : Config} {L W}
    (h : ActIs plan num L W a num' s.a) (e : a.prog.at? a.pc = none) : s.ins T = none := by
  simpa only [← h.pc, e, Option.elim] using h.ins

theorem ActIs.ins_some {a : Act Ω Empty} {num' : a.Ω ⊕ a.Ξ → Option ℕ} {s : Config} {L W i}
    (h : ActIs plan num L W a num' s.a) (e : a.prog.at? a.pc = some i) :
    ∃ k hs, s.ins T = some (instructionOf num' k hs i) ∧ DescribesInstruction T num' k hs i := by
  simpa only [← h.pc, e, Option.elim] using h.ins

theorem ActIs.win {a : Act Ω Empty} {num' : a.Ω ⊕ a.Ξ → Option ℕ} {s : Config} {L}
    (h : ActIs plan num L s.panes a num' s.a) : a.win = s.win :=
  h.pane.eq_position

theorem get_cons {α : Type} (l : List (ℕ × α)) (z : α) (d : ℕ) (x : α) :
    get ((d, x) :: l) z = writeAt (get l z) d [x] := by
  funext a
  rw [writeAt_single_ite, get, List.lookup_cons_eq_ite]
  split <;> rfl

theorem get_put {α : Type} (l : List (ℕ × α)) (z : α) (d : ℕ) (ws : List α) :
    get (put l d ws) z = writeAt (get l z) d ws := by
  induction ws generalizing d with
  | nil => funext a; simp [put, writeAt]
  | cons w ws ih =>
    refine (get_cons (put l (d + 1) ws) z d w).trans (funext fun a => ?_)
    simp only [ih, writeAt_apply]
    grind

namespace Memory.Is

variable {S : Memory} {C : Store}

theorem start (ps : List ℕ) (input : List Word) : (Memory.start ps input).Is (.start ps input) :=
  ⟨rfl, (get_put [] 0 1 ps).symm, (get_put [] 0 0 input).symm⟩

theorem write (h : S.Is C) (d : ℕ) (ws : List Word) : (S.write d ws).Is (C.write d ws) :=
  ⟨h.r, h.a, (congrArg (writeAt · d ws) h.m).trans (get_put ..).symm⟩

theorem write' (h : S.Is C) {d d' : ℕ} {ws ws' : List Word} (e : d = d') (e' : ws = ws') :
    (S.write d ws).Is (C.write d' ws') :=
  e ▸ e' ▸ h.write ..

theorem block (h : S.Is C) (v : ℕ) {n n' : ℕ} (e : n = n') : S.block v n = toWords (readBits C.mem v n') := by
  rw [h.m, e, Memory.block]

theorem setR (h : S.Is C) (d : ℕ) (x : Word) : (S.setR d x).Is { C with regs := writeAt C.regs d [x] } :=
  ⟨(congrArg (writeAt · d [x]) h.r).trans (get_cons ..).symm, h.a, h.m⟩

theorem setA (h : S.Is C) (d x : ℕ) : (S.setA d x).Is { C with aregs := writeAt C.aregs d [x] } :=
  ⟨h.r, (congrArg (writeAt · d [x]) h.a).trans (get_cons ..).symm, h.m⟩

theorem act (h : S.Is C) (u : Atom) {M : ℕ} (short : (atomInstruction u).moves S ≤ M) (bit : Word) :
    ((atomInstruction u).act M bit S).Is (u.act C) := by
  have whole {a p l} (e : u = .ald a p l) : cap M (C.aregs l) = C.aregs l :=
    min_eq_left (by simpa [e, atomInstruction, Instruction.moves, h.a] using short)
  cases u <;> simp only [atomInstruction, Instruction.act, Atom.act, ← h.r, ← h.a, ← h.m, reduceCtorEq, ite_true,
    ite_false] <;>
    (try rw [whole rfl]) <;>
    first | exact h.setR .. | exact h.setA .. | exact h.write ..

/-- The words that an instruction moves are paid for. -/
theorem moves_le (h : S.Is C) (u : Atom) : (atomInstruction u).moves S ≤ u.cost C := by
  cases u <;> simp [atomInstruction, Instruction.moves, Atom.cost, h.a]

section
variable {l : List Memory} {l' : List Store} (all : List.Forall₂ Is l l')
include all

theorem storeAt (u : ℕ) : (storeAt l u).Is (l'.getD u {}) := all.getD ⟨rfl, rfl, rfl⟩ u

theorem set (h : S.Is C) (u : ℕ) : List.Forall₂ Is (l.set u S) (l'.set u C) := by
  induction all generalizing u with
  | nil => exact .nil
  | cons head tail ih => cases u; exacts [.cons h tail, .cons head (ih _)]

theorem writeTo (u d : ℕ) (ws : List Word) : List.Forall₂ Is (writeTo l u d ws) (l'.modify u (·.write d ws)) := by
  induction all generalizing u with
  | nil => cases u <;> exact .nil
  | cons head tail ih => cases u; exacts [.cons (head.write ..) tail, .cons head (ih _)]

end

end Memory.Is

end QL.ProgramTable

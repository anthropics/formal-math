/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Trace
public import Crypto.Machine.Tree

/-! # The kinds of transitions

`Control.Moves` lists what `Control.next` can be; most facts about all transitions are proved by cases on it. -/

namespace Crypto.Prog.Control

open ITree Crypto.Comp

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {base : ℕ} {c : Control Ω Ξ Unit}

public theorem next_of_none (h : c.a.prog.at? c.a.pc = none) : next Θ base c = nextRet Θ c := by
  simp only [next, h]

public theorem next_of_final (h : c.Final) : next Θ base c = .done (c, 0) := by
  rw [next_of_none (at?_eq_none_iff.2 h.2), nextRet, h.1]

public theorem next_of_some {i : Instr c.a.Ω c.a.Ξ} (h : c.a.prog.at? c.a.pc = some i) :
    next Θ base c = nextInstr Θ c (base + c.qubits) i := by
  simp only [next, h]

variable (Θ base c) in
/-- The transitions from `c`, each with the instruction that causes it. -/
public inductive Moves : Transition Θ → Prop where
  | rest : c.a.prog.at? c.a.pc = none → c.stack = [] → Moves (.done (c, 0))
  | back {f st} : c.a.prog.at? c.a.pc = none → c.stack = f :: st → Moves ((free f.qubits).map fun _ => (c.pop f, 1))
  | atom {u} : c.a.prog.at? c.a.pc = some (.atom u) → Moves (.done (c.advance (u.act c.C), u.cost c.C))
  | aje {r r' t} : c.a.prog.at? c.a.pc = some (.aje r r' t) →
      Moves (.done (c.advance c.C (if c.C.aregs r = c.C.aregs r' then t else c.a.pc + 1), 1))
  | jmp {t} : c.a.prog.at? c.a.pc = some (.jmp t) → Moves (.done (c.advance c.C t, 1))
  | jz {d t} : c.a.prog.at? c.a.pc = some (.jz d t) →
      Moves (.done (c.advance c.C (if c.C.regs d = 0 then t else c.a.pc + 1), 1))
  | gate {g rs} : c.a.prog.at? c.a.pc = some (.qgate g rs) → (∀ j, c.C.aregs (rs j) < c.a.w) →
      Function.Injective (fun j => c.C.aregs (rs j)) →
      Moves (.ask (.gate g) (fun j => c.a.win (c.C.aregs (rs j))) fun _ => .done (c.advance c.C, 1))
  /-- a gate on qubits that are missing or not distinct -/
  | noGate {g rs} : c.a.prog.at? c.a.pc = some (.qgate g rs) →
      ¬((∀ j, c.C.aregs (rs j) < c.a.w) ∧ Function.Injective fun j => c.C.aregs (rs j)) →
      Moves (.done (c.advance c.C, 1))
  | measure {d r} : c.a.prog.at? c.a.pc = some (.measure d r) → c.C.aregs r < c.a.w →
      Moves (.ask .measure (c.a.win (c.C.aregs r)) fun m => .done (c.advance (c.C.setBit d m), 1))
  | noMeasure {d r} : c.a.prog.at? c.a.pc = some (.measure d r) → ¬c.C.aregs r < c.a.w →
      Moves (.done (c.advance (c.C.setBit d false), 1))
  | ask {o r o'} : c.a.prog.at? c.a.pc = some (.call (.name o) r) → c.a.names o = .oracle o' →
      Moves (.ask (.call o') (readBits c.C.mem (c.C.aregs r) _) fun x =>
        .done (c.advance (c.C.answered (c.C.aregs r) (Θ.inW o') x), Θ.callSteps (.inl o')))
  | serve {o r h buf m n} : c.a.prog.at? c.a.pc = some (.call (.name o) r) → c.a.names o = .code h buf m n →
      Moves (.done ((c.push h (c.C.aregs r + words m) n).write h.store buf
        (toWords (readBits c.C.mem (c.C.aregs r) m)), words m + words n + 1))
  | enter {Ω' Ξ'} [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {wid emb} {A : Prog Ω' Ξ'}
      {h hq fr r v ℓ n k lv ar} : c.a.prog.at? c.a.pc = some (.call (.text wid emb A h hq fr) r) →
      v = c.C.aregs r → ℓ = c.C.aregs fr.ℓ → n = c.C.aregs fr.n → k = fr.k.elim 0 c.C.aregs → lv = c.C.aregs fr.lv →
      ar = Callee.textArity emb (fun o => c.C.aregs (wid o).1) (fun o => c.C.aregs (wid o).2) →
      Moves ((alloc k).map fun _ => (c.push (c.a.guest ar A h hq (v + ℓ + n) (base + c.qubits) k c.stores.length)
        (v + ℓ) (wordBits * n) [c.C.guest v ℓ lv] k (1 + frameWords ar.inLen ar.outLen v ℓ n),
        entryCost ar.inLen ar.outLen v ℓ n k lv))
  | qask {o r o'} : c.a.prog.at? c.a.pc = some (.qcall o r) → c.a.qnames o = .oracle o' → 0 < Θ.block o' →
      c.C.aregs r + Θ.block o' ≤ c.a.w →
      Moves (.ask (.qcall o') (fun j => c.a.win (c.C.aregs r + j)) fun _ =>
        .done (c.advance c.C, Θ.callSteps (.inr o')))
  | idle {o r o'} : c.a.prog.at? c.a.pc = some (.qcall o r) → c.a.qnames o = .oracle o' →
      ¬(0 < Θ.block o' ∧ c.C.aregs r + Θ.block o' ≤ c.a.w) →
      Moves (.ask (.idle o') () fun _ => .done (c.advance c.C, Θ.callSteps (.inr o')))
  | qserve {o r h buf m n} : c.a.prog.at? c.a.pc = some (.qcall o r) → c.a.qnames o = .code h buf m n →
      c.C.aregs r + (m + n) ≤ c.a.w →
      Moves (.done (c.push (h.lend (m + n) fun i => c.a.win (c.C.aregs r + i)) 0 0, words m + words n + 1))
  /-- code is not started on an ill-formed block -/
  | noServe {o r h buf m n} : c.a.prog.at? c.a.pc = some (.qcall o r) → c.a.qnames o = .code h buf m n →
      ¬(0 < m + n ∧ c.C.aregs r + (m + n) ≤ c.a.w) → Moves (.done (c.advance c.C, words m + words n + 1))

variable (Θ base c) in
public theorem moves_next : Moves Θ base c (next Θ base c) := by
  rcases hi : c.a.prog.at? c.a.pc with _ | i
  · rw [next_of_none hi, nextRet]
    split
    exacts [.rest hi ‹_›, .back hi ‹_›]
  rw [next_of_some hi]
  rcases i with _ | _ | ⟨o | _, _⟩ | _ | _ | ⟨o, _⟩ | _ | _ <;> simp only [nextInstr]
  case atom => exact .atom hi
  case aje => exact .aje hi
  case jmp => exact .jmp hi
  case jz => exact .jz hi
  case call.text => exact .enter hi rfl rfl rfl rfl rfl rfl
  case call.name =>
    rcases e : c.a.names o with _ | _
    exacts [.ask hi e, .serve hi e]
  case qgate =>
    split
    exacts [.gate hi ‹_ ∧ _›.1 ‹_ ∧ _›.2, .noGate hi ‹_›]
  case measure =>
    split
    exacts [.measure hi ‹_›, .noMeasure hi ‹_›]
  case qcall =>
    rcases e : c.a.qnames o with _ | _ <;> simp only [nextQCall] <;> split
    exacts [.qask hi e ‹_ ∧ _›.1 ‹_ ∧ _›.2, .idle hi e ‹_›, .qserve hi e ‹_ ∧ _›.2, .noServe hi e ‹_›]

/-- What holds of all kinds of transitions holds of the next one. -/
@[elab_as_elim] public theorem next_cases {motive : Transition Θ → Prop} (h : ∀ t, Moves Θ base c t → motive t) :
    motive (next Θ base c) :=
  h _ (moves_next Θ base c)

/-- A transition has at most one effect, and that effect has an answer. -/
public theorem next_shape (c : Control Ω Ξ Unit) : (∃ r, next Θ base c = .done r) ∨
    ∃ e q, ∃ r : Θ.effects.Out e → _, Nonempty (Θ.effects.Out e) ∧ next Θ base c = .ask e q fun x => .done (r x) := by
  refine next_cases fun t move => ?_
  cases move
  case back => unfold free; split; exacts [.inl ⟨_, rfl⟩, .inr ⟨_, _, _, ⟨()⟩, rfl⟩]
  case enter => unfold alloc; split; exacts [.inl ⟨_, rfl⟩, .inr ⟨_, _, _, ⟨()⟩, rfl⟩]
  case gate | measure | ask | qask | idle => exact .inr ⟨_, _, _, inferInstance, rfl⟩
  all_goals exact .inl ⟨_, rfl⟩

public theorem total_next (c : Control Ω Ξ Unit) : (next Θ base c).Total := by
  rcases next_shape (Θ := Θ) (base := base) c with ⟨r, h⟩ | ⟨e, q, r, ne, h⟩ <;> simp [*]

/-- A transition before the end takes a step, and at least the steps of the call it makes. -/
public theorem steps_next (h : ¬c.Final) :
    (next Θ base c).All fun es r => 1 ≤ r.2 ∧ Trace.weight (Eff.charge Θ.callSteps) es ≤ r.2 := by
  refine next_cases fun t move => ?_
  cases move
  case rest hi e => exact (h ⟨e, at?_eq_none_iff.1 hi⟩).elim
  case back => unfold free; split <;> simp [Eff.charge]
  case enter => unfold alloc; split <;> simp [Eff.charge, entryCost] <;> omega
  case atom u _ => cases u <;> simp [Atom.cost, wt_eq]
  all_goals simp [Eff.charge, QSig.callSteps]

/-- A transition keeps the count of the stores. -/
public theorem Balanced.next (h : c.Balanced) : (next Θ base c).All fun _ r => r.1.Balanced := by
  refine next_cases fun t move => ?_
  cases move
  case rest => exact .done h
  case back e => exact all_map.2 ((total_free _).mono fun _ _ _ => h.pop e)
  case enter => exact all_map.2 ((total_alloc _).mono fun _ _ _ => h.push ..)
  all_goals simp [h.advance, h.push, (h.push ..).write]

end Crypto.Prog.Control

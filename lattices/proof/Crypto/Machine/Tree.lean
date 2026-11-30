/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Simulate
public import Crypto.Machine.Control

/-! # The computation of a program

`Control.next` is one transition of the machine as a computation, `Control.tree` the run on fuel: its effects are the
oracle calls of the outermost program and all operations on qubits, its results the final store and the cost.
`Prog.Runs` says that a program behaves as a given computation. -/

namespace Crypto.Prog

open ITree Crypto.Comp

variable {Ω₀ Ξ₀ : Type}

section Next
variable (Θ : QSig Ω₀ Ξ₀) (c : Control Ω₀ Ξ₀ Unit)

/-- A transition: the next control state and the steps charged. -/
public abbrev Transition : Type 1 := Comp Θ (Control Ω₀ Ξ₀ Unit × ℕ)

/-- The return of a halted activation. -/
@[expose] public def nextRet : Transition Θ :=
  match c.stack with
  | [] => .done (c, 0)
  | p :: _ => (free p.qubits).map fun _ => (c.pop p, 1)

/-- A classical call at address `v`: an effect for an oracle, a call for code. -/
@[expose] public def nextCall (v : ℕ) : Import Ω₀ Ξ₀ Ω₀ → Transition Θ
  | .oracle o => .ask (.call o) (readBits c.C.mem v _) fun r =>
      .done (c.advance (c.C.answered v (Θ.inW o) r), Θ.callSteps (.inl o))
  | .code h buf m n =>
      .done ((c.push h (v + words m) n).write h.store buf (toWords (readBits c.C.mem v m)), words m + words n + 1)

/-- A coherent call on own qubits `v, v + 1, …`. -/
@[expose] public def nextQCall (v : ℕ) : Import Ω₀ Ξ₀ Ξ₀ → Transition Θ
  | .oracle o =>
      let r := (c.advance c.C, Θ.callSteps (.inr o))
      if 0 < Θ.block o ∧ v + Θ.block o ≤ c.a.w then .ask (.qcall o) (fun j => c.a.win (v + j)) fun _ => .done r
      else .ask (.idle o) () fun _ => .done r
  | .code h _ m n =>
      .done (if 0 < m + n ∧ v + (m + n) ≤ c.a.w then c.push (h.lend (m + n) fun i => c.a.win (v + i)) 0 0
        else c.advance c.C, words m + words n + 1)

/-- An instruction, `top` qubits being in use. -/
@[expose] public def nextInstr (top : ℕ) : Instr c.a.Ω c.a.Ξ → Transition Θ
  | .atom u => .done (c.advance (u.act c.C), u.cost c.C)
  | .aje r r' t => .done (c.advance c.C (if c.C.aregs r = c.C.aregs r' then t else c.a.pc + 1), 1)
  | .call (.name o) r => nextCall Θ c (c.C.aregs r) (c.a.names o)
  | .call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) wid emb A h hq fr) r =>
      let v := c.C.aregs r; let ℓ := c.C.aregs fr.ℓ; let n := c.C.aregs fr.n; let lv := c.C.aregs fr.lv
      let k := fr.k.elim 0 c.C.aregs
      let ar := Callee.textArity emb (fun o => c.C.aregs (wid o).1) fun o => c.C.aregs (wid o).2
      (alloc k).map fun _ =>
        (c.push (c.a.guest ar A h hq (v + ℓ + n) top k c.stores.length) (v + ℓ) (wordBits * n) [c.C.guest v ℓ lv] k
          (1 + frameWords ar.inLen ar.outLen v ℓ n), entryCost ar.inLen ar.outLen v ℓ n k lv)
  | .qgate g rs =>
      let r := (c.advance c.C, 1)
      if (∀ j, c.C.aregs (rs j) < c.a.w) ∧ Function.Injective fun j => c.C.aregs (rs j) then
        .ask (.gate g) (fun j => c.a.win (c.C.aregs (rs j))) fun _ => .done r
      else .done r
  | .measure d r =>
      let k (m : Bool) : Transition Θ := .done (c.advance (c.C.setBit d m), 1)
      if c.C.aregs r < c.a.w then .ask .measure (c.a.win (c.C.aregs r)) k else k false
  | .qcall o r => nextQCall Θ c (c.C.aregs r) (c.a.qnames o)
  | .jmp t => .done (c.advance c.C t, 1)
  | .jz d t => .done (c.advance c.C (if c.C.regs d = 0 then t else c.a.pc + 1), 1)

end Next

namespace Control
variable (Θ : QSig Ω₀ Ξ₀) (base : ℕ)

/-- One transition, `base` qubits lying below those of the guests. -/
@[expose] public def next (c : Control Ω₀ Ξ₀ Unit) : Transition Θ :=
  match c.a.prog.at? c.a.pc with
  | none => nextRet Θ c
  | some i => nextInstr Θ c (base + c.qubits) i

/-- The run on fuel: the final store and the cost; `abort` where the fuel runs out. -/
@[expose] public noncomputable def tree : (fuel : ℕ) → Control Ω₀ Ξ₀ Unit → Comp Θ (Store × Cost)
  | 0, c => if c.Final then .done (c.C, ⟨0, c.fp⟩) else abort
  | fuel + 1, c =>
      if c.Final then .done (c.C, ⟨0, c.fp⟩)
      else (next Θ base c).bind fun r => (tree fuel r.1).map fun l => (l.1, ⟨r.2, c.fp⟩ + l.2)

/-- The outermost program at position `pc`, on the qubits `win 0, …, win (w - 1)`. -/
public abbrev root (P : Prog Ω₀ Ξ₀) (pc : ℕ) (win : ℕ → ℕ) (w : ℕ) (C : Store) : Control Ω₀ Ξ₀ Unit :=
  ⟨.root P pc win w, [], [C], ()⟩

/-- The run follows each path of `t` that returns, to a related result; if `tot`, every path of `t` returns. -/
@[expose] public def Runs {α : Type} (c : Control Ω₀ Ξ₀ Unit) (t : Comp Θ α) (R : Store × Cost → α → Prop)
    (tot : Prop := True) : Prop :=
  (tot → t.Total) ∧ ∀ es a, t.Path es a → ∃ fuel l, (tree Θ base fuel c).Path es l ∧ R l a

/-- The run follows each path of `t` that returns. -/
public abbrev Partly {α : Type} (c : Control Ω₀ Ξ₀ Unit) (t : Comp Θ α) (R : Store × Cost → α → Prop) : Prop :=
  c.Runs Θ base t R False

end Control

variable {Ω Ξ : Type}

/-- The run of `P` from position `pc` and store `C`, as a computation on `w` qubits. -/
@[expose] public noncomputable def tree (P : Prog Ω Ξ) (Θ : QSig Ω Ξ) (w pc : ℕ) (C : Store) (fuel : ℕ) :
    Comp Θ (Store × Cost) :=
  (Control.root P pc id w C).tree Θ w fuel

/-- `P` halts with the effects of `t`; at a result `a`, `R a` holds of store and cost bound. Without `tot`, only
the paths of `t` that return are followed. -/
@[expose] public def Runs {α : Type} (P : Prog Ω Ξ) (Θ : QSig Ω Ξ) (w pc : ℕ) (C : Store) (t : Comp Θ α)
    (R : α → Store → Cost → Prop) (tot : Prop := True) : Prop :=
  (Control.root P pc id w C).Runs Θ w t (fun l a => ∃ κ, l.2 ≤ κ ∧ R a l.1 κ) tot

/-- A program that need not halt follows each path of `t` that returns. -/
public abbrev Partly {α : Type} (P : Prog Ω Ξ) (Θ : QSig Ω Ξ) (w pc : ℕ) (C : Store) (t : Comp Θ α)
    (R : α → Store → Cost → Prop) : Prop :=
  P.Runs Θ w pc C t R False

end Crypto.Prog

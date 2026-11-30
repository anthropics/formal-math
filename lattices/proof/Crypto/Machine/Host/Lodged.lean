/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Embedding
public import Crypto.Machine.Host
import Crypto.Words.Memory
import Crypto.Machine.Paths

/-! # A guest in its frame: the call, a query, the answer, the return -/

public section

namespace Crypto.Prog

open Crypto.Comp ITree

variable {Ω Ξ Ω' Ξ' : Type} [Fintype Ω'] {Θ : QSig Ω Ξ} {ar : Arity Ω' Ξ'} {X : Visit Ω Ξ Ω' Ξ'} {w : ℕ} {D : Store}

variable (ar X w) in
/-- The guest, in the state `c`, waits for the answer to its call of `o` with the query at `j`. -/
@[expose] def awaiting (c : Control Ω' Ξ' Unit) (o : Ω') (j : ℕ) : List (Prog.StackFrame Ω Ξ) :=
  ⟨((X.embed w ar {}).control c).a, j + words (ar.inLen o), ar.outLen o, 0, 0, 1⟩ :: ((X.embed w ar {}).control c).stack

theorem not_final_embed (D : Store) (c : Control Ω' Ξ' Unit) : ¬((X.embed w ar D).control c).Final :=
  fun over => nomatch (List.append_eq_nil_iff.1 over.1).2

/-- The host calls the guest. -/
theorem next_enter [DecidableEq Ω'] [Fintype Ξ'] [DecidableEq Ξ'] {wid emb G fr r}
    (hi : X.P.at? X.pc = some (.call (.text wid emb G X.h X.hq fr) r))
    (entry : Prog.Enters wid emb fr r D ar.qsig X.v X.ℓ X.n 0 X.lv) (plain : X.k = 0) :
    (Control.root X.P X.pc id w D).next Θ w = .done ((X.embed w ar D).control (.root G 0 id 0 (D.guest X.v X.ℓ X.lv)),
      Prog.entryCost ar.inLen ar.outLen X.v X.ℓ X.n 0 X.lv) := by
  obtain ⟨base, inWords, outWords, none, param, widths⟩ := entry
  have ins : (fun o => D.aregs (wid o).1) = ar.inLen := congrArg QSig.inW widths
  have outs : (fun o => D.aregs (wid o).2) = ar.outLen := congrArg QSig.outW widths
  rw [Control.next_of_some hi]
  simp only [Prog.nextInstr, Control.root_C, base, inWords, outWords, none, param, ins, outs, Visit.embed, plain]
  refine congrArg (fun a => ITree.done (Control.mk a _ _ _, _)) ?_
  simp only [Embedding.act, Embedding.entry_oracle, Prog.Act.guest]
  congr 1
  funext o
  rw [(congrFun ins (emb o)).symm.trans (congrFun (congrArg QSig.a widths) o),
    (congrFun outs (emb o)).symm.trans (congrFun (congrArg QSig.b widths) o)]

/-- The guest has ended, and the host goes on with its result. -/
theorem next_leave {c : Control Ω' Ξ' Unit} (hn : c.Balanced) (hc : c.Final) (plain : X.k = 0) :
    ((X.embed w ar D).control c).next Θ w =
      .done (.root X.P (X.pc + 1) id w (D.write (X.v + X.ℓ) (readWords c.C.mem (c.C.aregs 0) X.n)), 1) := by
  rw [Control.next_of_none (by exact Prog.at?_eq_none_iff.2 hc.2), ← Prog.toWords_readBits_words,
    ← (X.embed w ar D).control_C c, Visit.embed, plain]
  obtain ⟨a, st, l, _⟩ := c
  obtain rfl : st = [] := hc.1
  obtain ⟨G, rfl⟩ := List.length_eq_one_iff.1 hn
  rfl

variable {c : Control Ω' Ξ' Unit} {o : Ω'} {j : ℕ}

theorem qubits_awaiting : ((awaiting ar X w c o j).map (·.qubits)).sum = c.qubits + X.k :=
  (Nat.zero_add _).trans ((X.embed w ar {}).qubits_control c)

theorem held_awaiting {ρ τ} :
    (Embedding.under ρ τ (awaiting ar X w c o j) c.stores).held = c.fp + (X.held ar.qsig + 1) := by
  simp [Embedding.held, awaiting, Embedding.control, Control.fp, Function.comp_def, Visit.held]
  omega

theorem not_final_awaiting {ρ} (c' : Control Ω Ξ Unit) :
    ¬((Embedding.under ρ (w + ·) (awaiting ar X w c o j) c.stores).control c').Final :=
  fun over => nomatch (List.append_eq_nil_iff.1 over.1).2

/-- The guest, or a subprogram to which it has handed the name, calls `o`, and the handler starts on the query. -/
theorem next_query (hn : c.Balanced) {o' r Q} (hi : c.a.prog.at? c.a.pc = some (.call (.name o') r))
    (e : c.a.names o' = .oracle o) (code : X.h o = .code Q) : ((X.embed w ar D).control c).next Θ w =
      .done ((Embedding.under id (w + ·) (awaiting ar X w c o (c.C.aregs r)) c.stores).control
        (.root Q 0 id w (D.write (X.v + X.ℓ + X.n) (toWords (readBits c.C.mem (c.C.aregs r) (ar.inLen o))))),
        ar.qsig.callSteps (.inl o)) := by
  have under := Prog.control_under_root (P := Q) (pc := 0) (w := w)
    (C := D.write (X.v + X.ℓ + X.n) (toWords (readBits c.C.mem (c.C.aregs r) (ar.inLen o)))) id w
    (awaiting ar X w c o (c.C.aregs r)) c.stores
  rw [placement_id] at under
  rw [Control.next_of_some (c := (X.embed w ar D).control c) hi]
  refine .trans ?_ (congrArg (fun c => ITree.done (c, _)) under.symm)
  show Prog.nextCall Θ _ _ ((X.embed w ar D).entry _ (c.a.names o')) = _
  rw [e, Embedding.entry_oracle, show Embedding.names _ o = _ from congrArg (Prog.Act.link _ _ _ _ _) code,
    Prog.Act.link, Prog.nextCall, Embedding.control_C, Visit.control_embed {} D hn]
  simp only [Control.push, List.append_nil]
  rfl

/-- The name is handed on: the call is one of the host's name. -/
theorem next_same (hn : c.Balanced) {o' r o₀} (hi : c.a.prog.at? c.a.pc = some (.call (.name o') r))
    (e : c.a.names o' = .oracle o) (same : X.h o = .same o₀) : ((X.embed w ar D).control c).next Θ w =
      .ask (.call o₀) (readBits c.C.mem (c.C.aregs r) _) fun y => .done ((X.embed w ar D).control
        (c.advance (c.C.answered (c.C.aregs r) (Θ.inW o₀) y)), Θ.callSteps (.inl o₀)) := by
  rw [Control.next_of_some (c := (X.embed w ar D).control c) hi]
  show Prog.nextCall Θ _ _ ((X.embed w ar D).entry _ (c.a.names o')) = _
  rw [e, Embedding.entry_oracle, show Embedding.names _ o = _ from congrArg (Prog.Act.link _ _ _ _ _) same,
    Prog.Act.link, Prog.nextCall, Embedding.control_C]
  simp only [Embedding.control_advance _ hn]
  rfl

/-- The handler has ended, and the guest goes on with the answer. -/
theorem next_answer {ρ} (hn : c.Balanced) {c' : Control Ω Ξ Unit} (hc : c'.Final) (alone : c'.stores = [c'.C]) :
    ((Embedding.under ρ (w + ·) (awaiting ar X w c o j) c.stores).control c').next Θ w =
      .done ((X.embed w ar c'.C).control (c.advance (c.C.answered j (ar.inLen o) (c'.C.result (ar.outLen o)))), 1) := by
  rw [Control.next_of_none (by exact Prog.at?_eq_none_iff.2 hc.2), Embedding.control_advance _ hn,
    ← (X.embed w ar c'.C).control_C c, Visit.control_embed {} c'.C hn]
  have result := (Embedding.under ρ (w + ·) (awaiting ar X w c o j) c.stores).control_C c'
  have stack : ((Embedding.under ρ (w + ·) (awaiting ar X w c o j) c.stores).control c').stack =
      awaiting ar X w c o j := by simp [Embedding.control, hc.1]
  have stores : ((Embedding.under ρ (w + ·) (awaiting ar X w c o j) c.stores).control c').stores =
      c'.C :: c.stores := by rw [Embedding.control, alone]; simp [Embedding.stores]
  generalize Embedding.control _ c' = d at result stack stores
  rw [Prog.nextRet.eq_def, stack, awaiting]
  simp only [free_zero, map_done]
  rw [Control.pop, stack, stores, result, Nat.sub_zero, List.take_length]
  rfl

end Crypto.Prog

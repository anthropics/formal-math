/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Player.Branches.Channel
public import QL.Quantum.Player.Jobs.Host

/-! # Statements that measure no qubit; the measurement of a register -/

public section

namespace QL.Banks

open Crypto Crypto.Lang Crypto.Comp ITree

variable {Θ : QSig Empty Empty} {R W R' W' : Lang.Ctx} {Q Q' : List Shape}

/-- The statement measures no qubit, whatever the words hold. -/
@[expose] def Steady (S : Stmt Θ R W Q) : Prop := ∀ r w, Planned (⟦S⟧ r w)

namespace Steady

theorem skip : Steady (.skip : Stmt Θ R W Q) := fun _ _ => .done _

theorem seq {s t : Stmt Θ R W Q} (h : Steady s) (h' : Steady t) : Steady (s.seq t) :=
  fun r w => (h r w).bind (h' r)

theorem ite {c} {s t : Stmt Θ R W Q} (h : Steady s) (h' : Steady t) : Steady (.ite c s t) := fun r w => by
  rw [Stmt.den_ite]; split
  exacts [h r w, h' r w]

theorem letR {k e} {s : Stmt Θ (k :: R) W Q} (h : Steady s) : Steady (.letR e s) := fun _ w => h _ w

theorem letW {k e} {s : Stmt Θ R (k :: W) Q} (h : Steady s) : Steady (.letW e s) := fun r _ => (h r _).map _

theorem invoke {σ : Actuals R W Q R' W' Q'} {apart} {s : Stmt Θ R' W' Q'} (h : Steady s) :
    Steady (.invoke σ apart s) :=
  fun _ _ => ((h _ _).rename _).map _

theorem each {n c} {σ : LoopArgs R W Q n R' W' Q'} {apart} {s : Stmt Θ R' W' Q'} (h : Steady s) :
    Steady (.each c σ apart s) :=
  fun _ w => .forM (fun _ _ => ((h _ _).rename _).map _) w

theorem classical (s : Stmt Θ R W []) : Steady s := fun r w => .of_classical (s.classical_den r w)

theorem toStmt (C : Lang.Circ Θ R Q) : Steady C.toStmt := by
  induction C with
  | skip => exact skip
  | seq _ _ ih ih' => exact ih.seq ih'
  | gate => exact fun _ _ => .ask nofun fun _ => .done _
  | qcall o => exact o.elim
  | ite _ _ _ ih ih' => exact ih.ite ih'
  | letR _ _ ih => exact ih.letR
  | invoke _ _ _ ih => exact ih.invoke
  | each _ _ _ _ ih => exact ih.each
  | anc _ _ _ _ _ ih => exact fun r w => ((ih r w).rename _).withQubits _

end Steady

/-- Goes through the statement down to circuits, classical statements and hypotheses. -/
local macro "steady" : tactic => `(tactic| repeat' with_reducible first
  | assumption | exact .toStmt _ | exact .classical _ | exact .skip
  | apply Steady.seq | apply Steady.ite | apply Steady.letR | apply Steady.letW | apply Steady.invoke
  | apply Steady.each)

variable {M n : ℕ}

open Machine in
theorem steady_round (pos : 0 < n) :
    Steady (gates.round M n applyH.toStmt applyT.toStmt (gateX (Θ := Θ) M n pos)) := by
  unfold gates.round gateAt oneGate xorAt gateX
  steady

/-- The bit that the word number `j` stands for. -/
@[expose] def wordBit (m : Fin n → Word) (j : ℕ) : Bool := if h : j < n then m ⟨j, h⟩ ≠ 0 else false

/-- The qubits are measured in turn, and the words tell the outcomes. -/
theorem all_measureBits (m₀) : (⟦measureBits (Θ := Θ) (n := n)⟧ ((), ()) (m₀, ())).All fun p m =>
    p = (List.range n).map fun j => ⟨.measure, j, wordBit m.1 j⟩ := by
  run_proc [measureBits, measureBits.round]
  refine all_forM (S := Θ.effects) (fun i p (m : Ctx.Val [.vec n]) =>
    p = (List.range i).map fun j => ⟨.measure, j, wordBit m.1 j⟩) rfl ?_
  rintro i _ m rfl
  refine all_map.2 (.ask ⟨true⟩ fun found => .done ?_)
  rw [List.range_succ, List.map_append]
  refine congrArg₂ _ (List.map_congr_left fun j hj => ?_) ?_
  · have earlier (h : j < n) : (⟨j, h⟩ : Fin n) ≠ i := fun e => (List.mem_range.1 hj).ne (congrArg Fin.val e)
    simp only [wordBit, Function.update_of_ne (earlier _)]
  · cases found <;> simp [wordBit, renameQuery, placement]

theorem clears_measureBits (m₀) : (⟦measureBits (Θ := Θ) (n := n)⟧ ((), ()) (m₀, ())).All fun p _ => Clears p :=
  (all_measureBits m₀).mono fun _ m events =>
    ⟨[((List.range n).map fun j => (j, wordBit m.1 j), false)], by simp [events, Function.comp_def]⟩

theorem reads_measureBits (m₀) :
    (⟦measureBits (Θ := Θ) (n := n)⟧ ((), ()) (m₀, ())).All fun p _ => ∀ q < n, Reads q p :=
  (all_measureBits m₀).mono fun _ _ events q hq => ⟨_, events ▸ List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩⟩

end QL.Banks

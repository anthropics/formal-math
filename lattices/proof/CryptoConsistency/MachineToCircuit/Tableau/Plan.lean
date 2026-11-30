/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.MachineToCircuit.Controlled.Routing
public import CryptoConsistency.MachineToCircuit.Tableau.Grids

/-! # The plan of the tableau

A round carries out one round of the machine. Formulas compute the selectors of the request. Every gate then acts once,
on three slot qubits, to which controlled exchanges have brought the qubits of the pool that are selected for it.
Dropped qubits are exchanged for fresh ones, and the selected qubit is measured. Formulas compute the next
configuration. After the last round the output is brought to the first wires. -/

namespace Crypto.Complexity.Tableau.Spec

open Formulas Plans Gates Controlled

variable (S : Spec)

/-! ## Wires as forms in round and row -/

/-- The wire of selector `s` for the position given by the row. -/
public noncomputable abbrev selAt (s : Selector) : Affine := Grid.wireAt S.selectGrid.span S.round₀ S.roundWires s
/-- The qubit of the pool at the position given by the row. -/
public noncomputable abbrev poolAt : Affine := ⟨S.classicalWires, .const 0, .const 1⟩
/-- The qubit of slot `j`. -/
public noncomputable abbrev slotAt (j : Fin 3) : Affine := .cst (.add S.classicalWires (.add S.size (.const j)))
/-- The fresh qubit for the position given by the row. -/
public noncomputable abbrev trashAt : Affine := ⟨.add S.classicalWires (.add S.size (.const 3)), S.size, .const 1⟩
/-- The wire of the bit of the output given by the row. -/
public noncomputable abbrev answerAt : Affine :=
  Grid.wireAt S.span (.add (.add S.first (.mul S.roundWires S.size)) (.const S.rowWires)) (.const 0)
    (RowBit.output true : RowBit S.M)

/-! ## The loops -/

/-- The qubits of the pool that `s` selects are exchanged with those at `b`. -/
@[expose] public noncomputable def exchangeWith (s : Selector) (b : Affine) : List Rows :=
  [⟨S.size, (fredkin (S.selAt s) S.poolAt b).map Flip.raw⟩]

/-- Gate `g` on the operands selected for it. -/
@[expose] public noncomputable def gateRow (g : Gate) : List Rows :=
  around (fun j => S.exchangeWith (.operand g j) (S.slotAt (j.castLE g.numQubits_le)))
    [⟨.const 1, [(g, .ofFn fun j => S.slotAt (j.castLE g.numQubits_le))]⟩]

/-- The measurement of the selected qubit. -/
@[expose] public noncomputable def measureRow : List Rows :=
  [⟨S.size, [(Flip.ccx (S.selAt .measured) S.poolAt S.recordAt).raw]⟩]

/-- What carries out the request: each gate, the exchange of the dropped qubits, the measurement. -/
@[expose] public noncomputable def request : List Rows :=
  Finset.univ.toList.flatMap S.gateRow ++ S.exchangeWith .dropped S.trashAt ++ S.measureRow

/-- A round. -/
@[expose] public noncomputable def round : List Rows :=
  [S.selectGrid.loop S.round₀ S.roundWires] ++ S.request ++
    [S.nextGrid.loop (.add S.record₀ (.const (1 + S.rowWires))) S.roundWires]

/-- Two CNOT gates bring the value of wire `a` to wire `w`. -/
public abbrev bring {W : Type} (w a : W) : List (Flip W) := [.cnot w a, .cnot a w]

/-- The plan: marks and first configuration, rounds, output. -/
@[expose] public noncomputable def plan : Plan where
  width := .add S.classicalWires S.quantumWires
  loops := [
    ⟨.const 1, [S.markGrid.loop S.past (.const 0), S.startGrid.loop (.add S.first (.const S.rowWires)) (.const 0)]⟩,
    ⟨S.size, S.round⟩, ⟨.const 1, [⟨S.size, (bring row S.answerAt).map Flip.raw⟩]⟩]

/-! ## Their gates in circuit `n` -/

variable (n t : ℕ)

/-- The number of classical wires. -/
public noncomputable abbrev Nc : ℕ := S.base n (S.size.eval n)
/-- The number of qubits. -/
public abbrev Nq : ℕ := S.fresh n (S.size.eval n)

/-- The qubit of bank position `e`. -/
public abbrev pool (e : Fin (S.size.eval n)) : Fin (S.Nq n) := ⟨e, by unfold Nq fresh; omega⟩
/-- The qubit of slot `j`. -/
public abbrev slot (j : Fin 3) : Fin (S.Nq n) := ⟨S.size.eval n + j, by unfold Nq fresh; omega⟩
/-- Gate `g` on the first slots. -/
public abbrev onSlots (g : Gate) : Placed (S.Nq n) :=
  ⟨g, fun j => S.slot n (j.castLE g.numQubits_le), fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩

variable {t} in
/-- The fresh qubit for bank position `e` in round `t`. -/
public abbrev trash (ht : t < S.size.eval n) (e : Fin (S.size.eval n)) : Fin (S.Nq n) :=
  ⟨S.fresh n t + e, by have := Nat.mul_le_mul_left (S.size.eval n) ht; simp only [Nq, fresh, Nat.mul_succ] at *; omega⟩

/-- The wire that holds bit `i` of the output after the last round. -/
public noncomputable abbrev answer (i : ℕ) : ℕ :=
  Grid.wire S.span (S.rows n (S.size.eval n)) i (RowBit.output true : RowBit S.M)

/-- Each bit of the output is brought to its wire. -/
public noncomputable abbrev deliver : List (Flip ℕ) :=
  (List.range (S.size.eval n)).flatMap fun i => bring i (S.answer n i)

/-- The gates of loops over rows in round `t`. -/
public abbrev gates (L : List Rows) : List RawGate := L.flatMap (Rows.unroll n t)

variable {S n t}

theorem eval_poolAt (e : ℕ) : S.poolAt.eval n t e = S.Nc n + e :=
  congrArg₂ (· + ·) (Nat.zero_mul t ▸ rfl) (Nat.one_mul e)

theorem gates_exchangeWith (s : Selector) {b : Affine} {b' : Fin (S.size.eval n) → Fin (S.Nq n)}
    (hb : ∀ e, b.eval n t e.1 = S.Nc n + b' e) :
    gates n t (S.exchangeWith s b) = exchange (S.Nc n) (S.sel n t s) (S.pool n) b' := by
  simp [exchangeWith, Loop.unroll, Item.eval_raw, ← List.map_coe_finRange_eq_range, List.flatMap_map, exchange,
    Flip.map, hb, eval_poolAt]
  rfl

/-- A move to a slot is a row of exchanges. -/
public theorem gates_move (s : Selector) (j : Fin 3) : gates n t (S.exchangeWith s (S.slotAt j)) =
    exchange (S.Nc n) (S.sel n t s) (S.pool n) fun _ => S.slot n j :=
  gates_exchangeWith s fun _ => Affine.eval_cst ..

/-- A gate stands between its moves. -/
public theorem gates_gateRow (g : Gate) : gates n t (S.gateRow g) =
    around (fun j => exchange (S.Nc n) (S.sel n t (.operand g j)) (S.pool n) fun _ => (S.onSlots n g).wires j)
      [(g, .ofFn fun j => S.Nc n + (S.onSlots n g).wires j)] := by
  simp only [gateRow, flatMap_around, gates_move]
  simp [Loop.unroll, Item.eval, LenExpr.eval, List.map_ofFn, Function.comp_def]
  rfl

theorem gates_measureRow : gates n t S.measureRow =
    Controlled.record (S.Nc n) (S.sel n t .measured) (S.pool n) (S.record n t) (List.finRange _) := by
  simp [measureRow, Loop.unroll, Item.eval_raw, ← List.map_coe_finRange_eq_range, List.flatMap_map, Controlled.record,
    Flip.map, eval_poolAt, eval_recordAt, ← List.map_eq_flatMap]
  exact fun _ => rfl

/-- The request: gates, exchange for fresh qubits, record. -/
public theorem gates_request (ht : t < S.size.eval n) : gates n t S.request =
    Finset.univ.toList.flatMap (fun g => gates n t (S.gateRow g)) ++
      exchange (S.Nc n) (S.sel n t .dropped) (S.pool n) (S.trash n ht) ++
        Controlled.record (S.Nc n) (S.sel n t .measured) (S.pool n) (S.record n t) (List.finRange _) := by
  rw [← gates_measureRow, ← gates_exchangeWith (b := S.trashAt) _ fun e => by
    simp only [Affine.eval, LenExpr.eval, Nc, base, fresh]; omega]
  simp only [request, List.flatMap_append, List.flatMap_assoc]

/-- A round: selectors, request, next configuration. -/
public theorem gates_round : gates n t S.round = (S.selectGrid.flips n t (S.base n t)).map Flip.raw ++
    gates n t S.request ++ (S.nextGrid.flips n t (S.rows n (t + 1))).map Flip.raw := by
  simp only [round, List.flatMap_append, List.flatMap_singleton, Grid.unroll_loop, rows, ← (S.order n t).2.2.2]
  congr 3
  simp only [record, LenExpr.eval]; omega

/-- The circuit: opening, rounds, output. -/
public theorem raw_plan : S.plan.raw n = (S.opening n).map Flip.raw ++
    ((List.range (S.size.eval n)).flatMap (gates n · S.round) ++ (S.deliver n).map Flip.raw) := by
  have loop {J L} [Fintype J] (G : Grid J L) (c : LenExpr) :
      (G.flips n 0 (c.eval n)).map Flip.raw = (G.loop c (.const 0)).unroll n 0 := (G.unroll_loop c _).symm
  rw [List.map_append, loop, show S.rows n 0 = (S.first.add (.const S.rowWires)).eval n by
    rw [rows, cfgBase, Nat.mul_zero]; rfl, loop]
  simp [plan, Plan.raw, Loop.unroll, LenExpr.eval, Item.eval_raw, Flip.map, List.map_flatMap]
  rfl

end Crypto.Complexity.Tableau.Spec

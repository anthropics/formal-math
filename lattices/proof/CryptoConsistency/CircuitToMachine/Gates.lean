/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Sound
public import CryptoConsistency.CircuitToMachine.Reader
public import Crypto.Circuit.Register
import Batteries.Data.BitVec.Lemmas

/-! # Applying a described circuit, and its inverse

For each position of the description the entry is read and the gate it names is applied: from the first position to
the last (`applyGates`), or the adjoint gates from the last position to the first (`undoGates`). The wires are read from
data and need not be distinct, so the controls of a gate are first moved to the last two wires, which are spare. -/

namespace Crypto.Complexity.CircuitToMachine

open Matrix Quantum Crypto.Lang

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {F : Θ.QOracle} {m w B : ℕ}

/-! ## The procedures -/

/-- Exchange two wires. -/
circuit exchange (wire x y : qubit) :=
  CNOT x y
  CNOT y x
  CNOT x y

/-- CNOT from wire `b` to wire `c`. -/
circuit cnotAt {w : ℕ} (size w) (in b c : idx (w + 1)) (wire q : vec (w + 3)) :=
  exchange q[b] q[w + 1]
  CNOT q[w + 1] q[c]
  exchange q[b] q[w + 1]

/-- The Toffoli gate from the wires `a` and `b` to wire `c`. -/
circuit ccxAt {w : ℕ} (size w) (in a b c : idx (w + 1)) (wire q : vec (w + 3)) :=
  exchange q[a] q[w + 1]
  exchange q[b] q[w + 2]
  CCX q[w + 1] q[w + 2] q[c]
  exchange q[b] q[w + 2]
  exchange q[a] q[w + 1]

/-- The gate with opcode `g`, on the wires that the last of the three numbers name. -/
circuit issue {w : ℕ} (size w) (in g : word) (in a b c : idx (w + 1)) (wire q : vec (w + 3)) :=
  if g = 1 then X q[c]
  if g = 2 then H q[c]
  if g = 3 then S q[c]
  if g = 4 then T q[c]
  if g = 5 then cnotAt b c q
  if g = 6 then ccxAt a b c q

/-- Circuits that read an entry. -/
abbrev OnEntry (Θ : QSig Ω Ξ) (w : ℕ) : Type 1 :=
  Circ Θ [.nat w, .word, .idx (w + 1), .idx (w + 1), .idx (w + 1)] [.vec (w + 3) .one]

/-- The circuit `I` on the entry at position `t`. -/
proc atPosition {w B : ℕ} (I : OnEntry Θ w) (size w B) (in d : vec B) (in t : idx B) (wire q : vec (w + 3))
    using Θ :=
  var c : idx (w + 1) := 0
  var b : idx (w + 1) := 0
  var a : idx (w + 1) := 0
  var g : word := 0
  (readEntry (w := w)) d t g a b c
  I g a b c q

/-- The gates of the description `d`. -/
public proc applyGates {w B : ℕ} (size w B) (in d : vec B) (wire q : vec (w + 3)) :=
  for t in range B do atPosition issue d t q

/-- The inverse gates of the description `d`, the last first. -/
public proc undoGates {w B : ℕ} (size w B) (in d : vec B) (wire q : vec (w + 3)) :=
  for t in rev (range B) do atPosition (issue (w := w)).adj d t q

/-! ## Polynomial time -/

section Poly
variable {Θ : ℕ → QSig Ω Ξ} {w B : ℕ → ℕ} (hw : PolyBd w) (hB : PolyBd B)
include hw hB

attribute [local static] Gate.numQubits List.ofFn_succ List.ofFn_zero Matrix.cons_val_zero Matrix.cons_val_succ

/-- Applying the gates takes polynomial time. -/
public theorem poly_applyGates : Stmt.Poly fun n => applyGates (Θ := Θ n) (w := w n) (B := B n) := by
  have := poly_readEntry (Θ := Θ) hw hB
  poly_stmt

/-- Undoing the gates takes polynomial time. -/
public theorem poly_undoGates : Stmt.Poly fun n => undoGates (Θ := Θ n) (w := w n) (B := B n) := by
  have := poly_readEntry (Θ := Θ) hw hB
  poly_stmt

end Poly

/-! ## The operators -/

theorem clean_issue (e) : (issue (w := w)).Clean F e := by
  simp only [issue, cnotAt, ccxAt, exchange, Circ.gate₁, Circ.cnot, Circ.ccx, Circ.Clean, ite_self, and_self]

theorem perm_exchange (r q) : exchange.perm F r q = (q.2.1, q.1, ()) := by
  obtain ⟨_ | _, _ | _, ⟨⟩⟩ := q <;> rfl

theorem op_issue_none {e : Entry w} (none : e.raw = none) : (issue (w := w)).op F ((), e) = 1 := by
  obtain ⟨g, a, b, c, ⟨⟩⟩ := e
  have none (G) : g ≠ QCirc.gateCode G := fun e => by simp [Entry.raw, gateOfCode_eq_some.2 e] at none
  have := none .x; have := none .h; have := none .s; have := none .t; have := none .cnot; have := none .ccx
  simp_all [issue, QCirc.gateCode, Op.eval]

section
variable (h : m ≤ w) {G : Gate} {a b c : Fin (w + 1)} {q : Fin G.numQubits → Fin m} (inj : q.Injective)
  (wires : [a.1, b.1, c.1].drop (3 - G.numQubits) = List.ofFn fun j => (q j).1)
include wires

/-- CNOT and the Toffoli gate: both sides permute the basis states. -/
theorem op_issue_permuting (hG : G = .cnot ∨ G = .ccx) : (issue (w := w)).op F ((), QCirc.gateCode G, a, b, c, ()) =
    (Basis.low (h.trans (w.le_add_right 3))).lift (Placed.unitary ⟨G, q, inj⟩) := by
  rcases hG with rfl | rfl <;> simp +decide [issue, QCirc.gateCode, Op.eval] <;>
    simp [Gate.numQubits, List.ofFn_succ] at wires
  all_goals
    rw [(Circ.Reversible.of_plain F _ rfl).op_eq, Placed.unitary, onQubits_gateMap (by simp) inj]
    refine .trans (congrArg _ (funext fun ⟨x, ()⟩ => ?_)) (Lens.lift_funMatrix ..).symm
    run_proc [cnotAt, ccxAt, perm_exchange, Lens.modify, gateMap]
    refine Prod.ext (funext fun j => ?_) rfl
    simp [Function.update_apply, Fin.ext_iff, getLsbD_flipIf, wires, Fin.castLE]
    grind

/-- A gate on one wire: it is the same part of the register on both sides. -/
theorem op_issue_single (hG : G ≠ .cnot ∧ G ≠ .ccx) : (issue (w := w)).op F ((), QCirc.gateCode G, a, b, c, ()) =
    (Basis.low (h.trans (w.le_add_right 3))).lift (Placed.unitary ⟨G, q, inj⟩) := by
  have mat := Operator.toBits_gate G
  cases G
  case cnot | ccx => simp at hG
  all_goals
    simp +decide [issue, QCirc.gateCode, Op.eval]
    simp [Gate.numQubits, List.ofFn_succ] at wires
    rw [Placed.unitary, onQubits_eq_lift inj, ← Lens.lift_comp]
    ext ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    simp only [Circ.gate₁, Circ.op, Lens.lift_apply, ← eq_of_heq mat]
    congr 1
    · refine congrArg (_ = ·) (Prod.ext (funext fun j => ?_) rfl)
      simp [Gate.args, Function.update_apply, wires, Fin.castLE, Fin.ext_iff, setBits, pick, Gate.numQubits,
        BitVec.getLsbD_ofFnLE]
      grind
    · simp [Operator.toBits, Basis.equiv, Gate.args, pick, wires, Fin.castLE]

end

theorem op_issue_of_raw (h : m ≤ w) {e : Entry w} {p : Placed m} (raw : e.raw = some p.raw) :
    (issue (w := w)).op F ((), e) = (Basis.low (h.trans (w.le_add_right 3))).lift p.unitary := by
  obtain ⟨g, a, b, c, ⟨⟩⟩ := e
  obtain ⟨_, q, inj⟩ := p
  obtain ⟨G, code, same⟩ := Option.map_eq_some_iff.1 raw
  obtain ⟨rfl, wires⟩ := Prod.mk.inj same
  obtain rfl := gateOfCode_eq_some.1 code
  exact (em _).elim (op_issue_permuting h inj wires) fun hG => op_issue_single h inj wires (not_or.1 hG)

theorem prodRev_op_issue (h : m ≤ w) (es : List (Entry w)) (ps : List (Placed m))
    (raw : es.filterMap Entry.raw = ps.map Placed.raw) :
    (es.map fun e => (issue (w := w)).op F ((), e)).reverse.prod =
      (Basis.low (h.trans (w.le_add_right 3))).lift (QCirc.operator ps) := by
  induction es generalizing ps with
  | nil => obtain rfl := List.map_eq_nil_iff.1 raw.symm; simp [QCirc.operator]
  | cons e es ih =>
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    cases he : e.raw with
    | none =>
      rw [List.filterMap_cons_none he] at raw
      rw [ih ps raw, op_issue_none he, Matrix.mul_one]
    | some r =>
      rw [List.filterMap_cons_some he] at raw
      obtain ⟨p, ps, rfl, rfl, others⟩ := List.map_eq_cons_iff.1 raw.symm
      rw [ih ps others.symm, op_issue_of_raw h he, QCirc.operator, Lens.lift_mul]

theorem appliesOn_atPosition {I : OnEntry Θ w} (clean : ∀ e, I.Clean F e) (d : Fin B → Word) (t : Fin B) :
    AppliesOn F [.bits (w + 3)] (⟦atPosition I⟧ { d, t } ()) (I.op F ((), entry w d t)) () := by
  run_proc [atPosition, den_readEntry]
  exact (clean _).appliesOn.map _

/-- The operator of the circuit on the first wires of the register. -/
public noncomputable abbrev register (C : QCirc) (hC : C.width ≤ w) : Operator [.bits (w + 3)] :=
  (Basis.low (hC.trans (Nat.le_add_right w 3))).lift (QCirc.operator C.gates)

/-- On a register that starts with the input `x`, wire 0 ends as the result of the circuit. -/
public theorem sum_register {C : QCirc} (hC : C.width ≤ w) (pos : 0 < C.width) {q : Fin (w + 3) → Bool} {x : List Bool}
    (input : ∀ i, q i = x.getD i false) (b : Bool) :
    ∑ u, ‖(register C hC *ᵥ Pi.single (q, ()) 1) u‖ ^ 2 * (if u.1 0 = b then 1 else 0) = C.prob x b := by
  have : (Basis.low (hC.trans (Nat.le_add_right w 3))).get (q, ()) = QCirc.inputWord C.width x :=
    congrArg BitVec.ofFnLE (funext fun _ => input _)
  rw [Lens.sum_lift_single, this, QCirc.prob_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_ite, mul_one, mul_zero]
  exact if_congr (Eq.congr_left (ite_eq_left pos)) rfl rfl

variable {d : Fin B → Word} {C : QCirc} {rest : List Word} (hd : List.ofFn d = C.words ++ rest) (hC : C.width ≤ w)
include hd

theorem prodRev_entry : (prodRev fun t => (issue (w := w)).op F ((), entry w d t)) = register C hC := by
  rw [prodRev, register, ← prodRev_op_issue (F := F) hC _ _ (filterMap_entry hd hC), List.map_ofFn]; rfl

/-- `applyGates` applies the circuit. -/
public theorem appliesOn_applyGates :
    AppliesOn F [.bits (w + 3)] (⟦applyGates (w := w)⟧ { d } ()) (register C hC) () := by
  rw [← prodRev_entry (F := F) hd hC]
  run_proc [applyGates]
  exact .forM_prodRev fun t => (appliesOn_atPosition clean_issue d t).map _

/-- `undoGates` applies its adjoint. -/
public theorem appliesOn_undoGates :
    AppliesOn F [.bits (w + 3)] (⟦undoGates (w := w)⟧ { d } ()) (register C hC)ᴴ () := by
  simp only [← prodRev_entry (F := F) hd hC, prodRev_conjTranspose, ← Circ.op_adj]
  run_proc [undoGates]
  exact .forM_prodRev fun t => (appliesOn_atPosition (fun e => (clean_issue e).adj) d t.rev).map _

end Crypto.Complexity.CircuitToMachine

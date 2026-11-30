/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.MachineToCircuit.Plans.Grid
public import CryptoConsistency.MachineToCircuit.Tableau.Logic

/-! # Where the wires of the tableau lie

One size bounds the rows of a configuration, the qubits of the bank, the rounds and the bits of output.

Classical wires: the input; as many as the size, so that the output can be brought to the first wires; one spare wire,
so that wire 0 lies below all that is computed; marks, by which a row tells whether the input reaches it; the first
configuration; for each round the selectors, the record wire and the next configuration. A configuration begins and
ends with a row of zeros. Quantum wires: the pool, three slots, and fresh qubits for each round.

A row has a stretch of wires for each control state, and a formula is a case distinction over all bits of four rows: the
circuit has polynomial size, with a constant factor exponential in the number of control states. -/

namespace Crypto.Complexity.Tableau

open Stacks Formulas Plans

/-- A tableau's data: the machine, the length of the input and the size. -/
public structure Spec : Type 1 where
  M : StackMachine
  (len size : LenExpr)

/-- The largest size of the formulas `f j`. -/
public abbrev maxSize {J L : Type} [Fintype J] (f : J → Formula L) : ℕ := Finset.univ.sup fun j => (f j).size

/-- It bounds the size of each. -/
public theorem le_maxSize {J L : Type} [Fintype J] (f : J → Formula L) (j : J) : (f j).size ≤ maxSize f :=
  Finset.le_sup (f := fun j => (f j).size) (Finset.mem_univ j)

namespace Spec

variable (S : Spec)

/-! ## Numbers of wires, in the index of the circuit -/

/-- The bits of a configuration lie in stretches as long as the formulas that compute them need. -/
public noncomputable abbrev span : ℕ := max (maxSize (start S.M)) (maxSize (next S.M))
/-- The wires of a row. -/
public noncomputable abbrev rowWires : ℕ := Fintype.card (RowBit S.M) * (S.span + 1)
/-- The wires of a configuration. -/
public noncomputable abbrev cfgWires : LenExpr := .mul (.const S.rowWires) (.add S.size (.const 2))
/-- The wires of a round's selectors. -/
@[expose] public noncomputable def selWires : LenExpr :=
  .mul (.const (Fintype.card Selector * (maxSize (select S.M) + 1))) S.size
/-- The wires of a round. -/
@[expose] public noncomputable def roundWires : LenExpr := .add (.add S.selWires (.const 1)) S.cfgWires

/-- The first wire after those for input and output and the spare wire. -/
public abbrev past : LenExpr := .add (.add S.len S.size) (.const 1)
/-- The first wire of the first configuration, after the marks, each in a stretch of five wires. -/
public abbrev first : LenExpr := .add S.past (.mul (.const (Fintype.card Unit * (4 + 1))) (.add S.len S.size))
/-- The first wire of round 0. -/
public noncomputable abbrev round₀ : LenExpr := .add S.first S.cfgWires
/-- The record wire of round 0. -/
public noncomputable abbrev record₀ : LenExpr := .add S.round₀ S.selWires
/-- The number of classical wires. -/
public noncomputable abbrev classicalWires : LenExpr := .add S.round₀ (.mul S.roundWires S.size)
/-- The number of qubits. -/
public abbrev quantumWires : LenExpr := .add (.add S.size (.const 3)) (.mul S.size S.size)

/-! ## The wires of round `t` in circuit `n` -/

variable (n t : ℕ)

/-- The wire of mark `i`. -/
public noncomputable abbrev mark (i : ℕ) : ℕ := Grid.wire 4 (S.past.eval n) i ()
/-- The first wire of the configuration that the round reads. -/
@[expose] public noncomputable def cfgBase : ℕ := S.first.eval n + S.roundWires.eval n * t
/-- The first wire after its row of zeros. -/
public noncomputable abbrev rows : ℕ := S.cfgBase n t + S.rowWires
/-- The first wire that the round writes. -/
@[expose] public noncomputable def base : ℕ := S.round₀.eval n + S.roundWires.eval n * t
/-- The wire that records its measurement. -/
@[expose] public noncomputable def record : ℕ := S.record₀.eval n + S.roundWires.eval n * t
/-- The wire of selector `s` for position `e`. -/
public noncomputable abbrev sel (s : Selector) (e : ℕ) : ℕ := Grid.wire (maxSize (select S.M)) (S.base n t) e s
/-- Its first fresh qubit. -/
public abbrev fresh : ℕ := S.size.eval n + 3 + S.size.eval n * t

/-- The order of these wires. -/
public theorem order : S.len.eval n + S.size.eval n < S.cfgBase n t ∧
    S.cfgBase n t + S.cfgWires.eval n = S.base n t ∧ S.base n t + S.selWires.eval n = S.record n t ∧
      S.record n t + 1 = S.cfgBase n (t + 1) := by
  simp only [cfgBase, base, record, roundWires, LenExpr.eval, Nat.mul_succ]; omega

variable {S n t}

/-- Later rounds lie higher. -/
public theorem base_mono {t' : ℕ} (h : t ≤ t') : S.base n t ≤ S.base n t' :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

/-- The record wire lies below the later configurations. -/
public theorem record_lt {t' : ℕ} (h : t < t') : S.record n t < S.cfgBase n t' :=
  (S.order n t).2.2.2.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)

/-- The selectors lie below the record wire. -/
public theorem sel_lt (s : Selector) {e : ℕ} (h : e < S.size.eval n) : S.sel n t s e < S.record n t :=
  (Grid.wire_lt h s).trans_eq (S.order n t).2.2.1

/-- The marks lie below all configurations. -/
public theorem mark_lt {i : ℕ} (h : i < S.len.eval n + S.size.eval n) : S.mark n i < S.cfgBase n t :=
  (Grid.wire_lt h ()).trans_le (Nat.le_add_right ..)

/-- The rows and the last row of zeros end where the round begins. -/
public theorem rows_add : S.rows n t + S.rowWires * S.size.eval n + S.rowWires = S.base n t := by
  have := (S.order n t).2.1
  simp only [LenExpr.eval, rows, Nat.mul_add] at *; omega

variable (S n t) in
/-- The values `V` hold the configuration `c` for round `t` between its rows of zeros. -/
@[expose] public def Holds (V : ℕ → Bool) (c : S.M.Config) : Prop := ∀ i < S.size.eval n + 2, ∀ j,
  V (Grid.wire S.span (S.cfgBase n t) i j) = (i ≠ 0 && i ≤ S.size.eval n && rowBit c (i - 1) j)

variable {V V' : ℕ → Bool} {c : S.M.Config}

/-- Only the wires below the round matter. -/
public theorem Holds.congr (h : S.Holds n t V c) (same : ∀ i < S.base n t, V' i = V i) : S.Holds n t V' c :=
  fun i hi j => (same _ ((Grid.wire_lt hi j).trans_eq (S.order n t).2.1)).trans (h i hi j)

/-- A configuration that is written on zero wires, between the first and the last row. -/
public theorem Holds.of_written (zero : ZeroFrom (S.cfgBase n t) V)
    (frame : Confined (S.rows n t) (S.rows n t + S.rowWires * S.size.eval n) V V')
    (bits : ∀ r < S.size.eval n, ∀ j, V' (Grid.wire S.span (S.rows n t) r j) = rowBit c r j) : S.Holds n t V' c := by
  intro i hi j
  obtain _ | r := i
  · exact (frame.below _ ((Grid.wire_lt one_pos j).trans_eq (by rw [Nat.mul_one]))).trans
      (zero _ (le_of_add_le_left (Grid.le_wire ..)))
  rw [Nat.add_comm, Grid.wire_add, Nat.mul_one]
  by_cases last : r < S.size.eval n
  · simp [bits r last, Nat.one_add_le_iff, last]
  · simpa [Nat.one_add_le_iff, last] using frame.above _ (.trans (by gcongr; omega) (Grid.le_wire ..))

end Spec

end Crypto.Complexity.Tableau

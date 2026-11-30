/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Sampler
import QL.Named.Gates
import QL.P01.Part1.Written.BoxCount
import QL.P01.Part1.Written.Lifting
import QL.P01.Part1.Written.Trimmed

/-! # Paper 1, Section 4: the programs that write the circuits of Corollary 4.6 and Theorem 4.11 -/

namespace QL.Sieve

open F2

/-- The programs for `U_i` and for the controlled action, with their constant; `table` holds words over the set of gates
for the gates of the machine (`GateSet.OverElementary`). -/
def sourceWriters (table : BinaryTree) : Tape.Source × Tape.Source × ℕ from @source_circuit table

private theorem sources {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table) :
    SourceCircuit 𝒢 (sourceWriters table).1.det (sourceWriters table).2.1.det (sourceWriters table).2.2 := by named

/-- Corollary 4.6, the circuits are uniform. -/
theorem sourceCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    SourceCircuit 𝒢 (sourceWriters table).1.det (sourceWriters table).2.1.det (sourceWriters table).2.2 :=
  .of_tables fun _ _ => sources

/-- Corollary 4.6, where `Q` bounds numbers of gates; no gate acts on more than `c` qubits. -/
theorem sourceByGates_named : GateSet.OverElementary fun 𝒢 table => ∀ c, (∀ g, 𝒢.arity g ≤ c) →
    SourceByGates 𝒢 ((9 * c + 3) * (sourceWriters table).2.2) :=
  .of_tables fun _ _ words _ => (sources words).byGates

/-- The program for the circuit of Theorem 4.11, with its constant. -/
def liftWriter (table : BinaryTree) : Tape.Source × ℕ from @lift_circuit table

private theorem lifts {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table) :
    LiftCircuit 𝒢 (liftWriter table).1.det (liftWriter table).2 := by named

/-- Theorem 4.11, the circuit is uniform. -/
theorem liftCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    LiftCircuit 𝒢 (liftWriter table).1.det (liftWriter table).2 :=
  .of_tables fun _ _ => lifts

/-- Theorem 4.11, where `Q` bounds numbers of gates. -/
theorem liftByGates_named : GateSet.OverElementary fun 𝒢 table => ∀ c, (∀ g, 𝒢.arity g ≤ c) →
    LiftByGates 𝒢 ((9 * c + 3) * (liftWriter table).2) :=
  .of_tables fun _ _ words _ => (lifts words).byGates

/-! ## `Prep` as one further gate -/

/-- The sets of gates of Definition A.8; the table also names the gate for `Prep` and its inverse. -/
def OverBoxed (P : GateSet → BinaryTree → Prop) : Prop :=
  GateSet.OverAll GateSet.Elementary .nine (GateSet.shifted GateSet.nineNumbers) P

theorem OverBoxed.of_tables {P : GateSet → BinaryTree → Prop}
    (h : ∀ 𝒢 table, (∀ l (V : Matrix.unitaryGroup (BitVec l) ℂ), 𝒢.Boxed V table) → P 𝒢 table) : OverBoxed P :=
  ⟨fun 𝒢 elementary => elementary.exists_worded.elim fun _ words => words.exists_boxed.imp (h 𝒢),
    GateSet.elementary_nine, h _ _ fun _ V => GateSet.worded_nine.boxed V⟩

/-- The program for `U_i`, with its constant. -/
def boxedSourceWriter (table : BinaryTree) : Tape.Source × ℕ from @source_open table

private theorem opensSource {𝒢 : GateSet} {l : ℕ} {V : Matrix.unitaryGroup (BitVec l) ℂ} {table : BinaryTree}
    (words : 𝒢.Boxed V table) : SourceOpenAt 𝒢 V (boxedSourceWriter table).1.det (boxedSourceWriter table).2 := by named

/-- Corollary 4.6, the applications of `Prep` among the gates. -/
theorem sourceBoxed_named : OverBoxed fun 𝒢 table =>
    SourceBoxed 𝒢 (boxedSourceWriter table).1.det (boxedSourceWriter table).2 :=
  .of_tables fun _ _ words => .of_open fun l V => opensSource (words l V)

/-- The program for the circuit of Theorem 4.11, with its constant. -/
def boxedLiftWriter (table : BinaryTree) : Tape.Source × ℕ from @lift_open table

private theorem opensLift {𝒢 : GateSet} {l : ℕ} {V : Matrix.unitaryGroup (BitVec l) ℂ} {table : BinaryTree}
    (words : 𝒢.Boxed V table) : LiftOpenAt 𝒢 V (boxedLiftWriter table).1.det (boxedLiftWriter table).2 := by named

/-- Theorem 4.11, the applications of `Prep` among the gates. -/
theorem liftBoxed_named : OverBoxed fun 𝒢 table =>
    LiftBoxed 𝒢 (boxedLiftWriter table).1.det (boxedLiftWriter table).2 :=
  .of_tables fun _ _ words => .of_open fun l V => opensLift (words l V)

end QL.Sieve

#named

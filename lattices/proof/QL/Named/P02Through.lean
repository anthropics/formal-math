/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.P03
import QL.Named.Through
import QL.P03.Side.PaperTwoThrough

/-! # Paper 2, Section 18.3: the reduction through SIS for a given program. Nothing is assumed. -/

namespace QL.P02

open Common End

extract exists_afterSolver exists_afterTest

/-- The host that runs its guest and hands the circuit over to `Q`. -/
def solverHost (Q : PolyQuantumProgram) (d : ℕ) : Forwarder :=
  forwarder (@exists_afterSolver.xdata d).1 (@exists_afterSolver.xdata d).2 Q

@[inherit_doc solverHost] def testHost (Q : PolyQuantumProgram) (d : ℕ) : Forwarder :=
  forwarder (@exists_afterTest.xdata d).1 (@exists_afterTest.xdata d).2 Q

/-- The host hands the circuit that its guest writes over to `Q`. `Enc.Injective G`: the code of a gate determines the
gate. The guest writes into some number of words, which nothing here bounds. -/
theorem solverHost_hosts {G : Type} [Gates G] [Enc G] [Enc.Injective G] (Q : PolyQuantumProgram) (d : ℕ) :
    HostsFor G solverBound (solverHost Q d) Q d := by
  named (fun M κ u T V run => exists_afterSolver.xby G _ _ ‹_› M d κ u T V run Q) using
    fun hands => ⟨plugged_forwarder, hands⟩

/-- The same for a distinguisher. -/
theorem testHost_hosts {G : Type} [Gates G] [Enc G] [Enc.Injective G] (Q : PolyQuantumProgram) (d : ℕ) :
    HostsFor G testBound (testHost Q d) Q d := by
  named (fun M κ u T V run => exists_afterTest.xby G _ _ ‹_› M d κ u T V run Q) using
    fun hands => ⟨plugged_forwarder, hands⟩

/-- The program of Fact 19.2, the programs of `ThroughSis`, and the exponent for the first one. -/
def madeProgram (kit : Kit) (A : PolyOracleProgram) : Tape.Source × MadeTwo × MadeTwo × ℕ from
  exists_throughProgram kit A kit.table A.widthExponent A.timeExponent

/-- P02, in Section 18.3, for an algorithm `A` in place of the circuit; over every set of gates as in Section 19.1. -/
theorem throughProgram_named : GateSet.OverStandard fun 𝒢 kit => ∀ A : PolyOracleProgram,
    let (M, s, s', d) := madeProgram kit A
    ThroughProgram 𝒢.Gate A M.det (solverHost s.2.qalg d) (testHost s'.2.qalg d) s.forms s'.forms s.2.qalg s'.2.qalg
      cThrough d := by
  refine .of_kits fun 𝒢 kit fits A => ?_
  obtain ⟨letters, equipped⟩ := fits.equipped
  named using fun through => through _ _ (solverHost_hosts ..) (testHost_hosts ..)

end QL.P02

#named

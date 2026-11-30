/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Extract.Command
import QL.Named.Gates
import QL.Cited.Reg09.Quantum.Closed
import QL.Cited.Reg09.Quoted
import QL.Cited.PRS17.Plain.End
import QL.Named.Library.Errors

/-! # Cited theorems on worst-case hardness of LWE, of named programs -/

/-! ## [Reg09] Theorem 3.1 and its corollaries; Lemmas 3.14 and 3.17 on their own -/

namespace QL.Reg09

open Common

variable (kit : Kit)

/-- The data of the programs for `DGS`, for `GIVP` and `SIVP`, and for `GapSVP`; `kit` is what they know of the set of
gates (`GateSet.Standard.exists_kit`). -/
def made : MadeBoxAfter × MadeBoxAfter × MadeBoxAfter from exists_asPrinted kit kit.table

/-- The programs for `DGS`. -/
def sampler : QProg := (made kit).1.prog

/-- The programs for `GIVP` and `SIVP`. -/
def finder : QProg := (made kit).2.1.prog

/-- The programs for `GapSVP`. -/
def decider : QProg := (made kit).2.2.prog

/-- For a set of gates that `kit` fits. -/
private theorem asPrinted_named (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    AsPrinted 𝒢.Gate (sampler kit) (finder kit) (decider kit) := by named

/-- [Reg09, Theorem 3.1, Lemmas 3.17, 3.20] for a circuit over any standard set of gates. Nothing is assumed. For the
gates of the machine with their inverses the programs are closed terms. -/
theorem overStandard : GateSet.OverStandard fun 𝒢 kit => AsPrinted 𝒢.Gate (sampler kit) (finder kit) (decider kit) :=
  .of_kits fun 𝒢 kit => asPrinted_named kit 𝒢

extract exists_reachedClassical exists_reachedQuantum

/-- The quantum programs for `DGS`, for `GIVP` and `SIVP`, and for `GapSVP`, for the classical solver `t`. -/
def overClassical (t : Cryptography.Code) : PolyQuantumProgram × PolyQuantumProgram × PolyQuantumProgram :=
  (@exists_reachedClassical.xdata t t.C t.c).map MadeQAfter.qalg (.map MadeQAfter.qalg MadeQAfter.qalg)

/-- The same for the quantum solver with the programs `g` and `f`. -/
def overQuantum (g f : Cryptography.Code) : PolyQuantumProgram × PolyQuantumProgram × PolyQuantumProgram :=
  (@exists_reachedQuantum.xdata g f g.C f.C).map MadeQAfter.qalg (.map MadeQAfter.qalg MadeQAfter.qalg)

/-- [Reg09, Theorem 3.1, Lemmas 3.17, 3.20] for a uniform solver. Nothing is assumed. -/
theorem asymptotic_named : AsymptoticAsPrinted overClassical overQuantum := by
  named exists_reachedClassical, exists_reachedQuantum using fun classical quantum => ⟨inferInstance, inferInstance,
    fun m q p _ α a W bounded => ⟨classical m q p _ α a W bounded, quantum m q p _ α a W bounded⟩⟩

/-- The data of the programs for the quantum step. -/
def step : MadeBoxAfter from exists_samplesFromDecoder kit kit.table

/-- For a set of gates that `kit` fits. -/
private theorem step_named (𝒢 : GateSet) (fits : kit.Fits 𝒢) : SamplesFromDecoder 𝒢.Gate (step kit).prog := by named

/-- [Reg09, Lemma 3.14] on its own, for a circuit over any standard set of gates. Nothing is assumed. -/
theorem step_overStandard : GateSet.OverStandard fun 𝒢 kit => SamplesFromDecoder 𝒢.Gate (step kit).prog :=
  .of_kits fun 𝒢 kit => step_named kit 𝒢

/-- The data of the reduction of `GIVP` to `DGS`. -/
def independent : Made from exists_independentFromSamples

/-- [Reg09, Lemma 3.17] on its own. Nothing is assumed. -/
theorem independent_named : IndependentFromSamples independent.oalg := by named

end QL.Reg09

/-! ## [PRS17] Theorem 5.1 and Corollary 5.2 -/

namespace QL.PRS17

open Common

variable (kit : Kit)

/-- The data of the programs for `DGS`, for `GIVP` and `SIVP`, and for `GapSVP`; `kit` is what they know of the set of
gates (`GateSet.Standard.exists_kit`). -/
def made : MadeBoxAfter × MadeBoxAfter × MadeBoxAfter from exists_asPrinted kit kit.table

/-- The programs for `DGS`. -/
def sampler : QProg := (made kit).1.prog

/-- The programs for `GIVP` and `SIVP`. -/
def finder : QProg := (made kit).2.1.prog

/-- The programs for `GapSVP`. -/
def decider : QProg := (made kit).2.2.prog

/-- For a set of gates that `kit` fits. -/
private theorem asPrinted_named (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    AsPrinted 𝒢.Gate (sampler kit) (finder kit) (decider kit) := by named

/-- [PRS17, Theorem 5.1, Corollary 5.2] for a circuit over any standard set of gates. Nothing is assumed. For the gates
of the machine with their inverses the programs are closed terms. -/
theorem overStandard : GateSet.OverStandard fun 𝒢 kit => AsPrinted 𝒢.Gate (sampler kit) (finder kit) (decider kit) :=
  .of_kits fun 𝒢 kit => asPrinted_named kit 𝒢

extract exists_reachedClassical exists_reachedQuantum

/-- The quantum programs for `DGS`, for `GIVP` and `SIVP`, and for `GapSVP`, for the classical test `t`. -/
def overClassical (t : Cryptography.Code) : PolyQuantumProgram × PolyQuantumProgram × PolyQuantumProgram :=
  (@exists_reachedClassical.xdata t t.C t.c).map MadeQAfter.qalg (.map MadeQAfter.qalg MadeQAfter.qalg)

/-- The same for the quantum test with the programs `g` and `f`. -/
def overQuantum (g f : Cryptography.Code) : PolyQuantumProgram × PolyQuantumProgram × PolyQuantumProgram :=
  (@exists_reachedQuantum.xdata g f g.C f.C).map MadeQAfter.qalg (.map MadeQAfter.qalg MadeQAfter.qalg)

/-- [PRS17, Theorem 5.1, Corollary 5.2] for a uniform test. Nothing is assumed. -/
theorem asymptotic_named : AsymptoticAsPrinted overClassical overQuantum := by
  named exists_reachedClassical, exists_reachedQuantum using fun classical quantum =>
    ⟨inferInstance, inferInstance, inferInstance, fun m q p κ _ α a W bounded =>
      ⟨classical m q p κ _ α a W bounded, quantum m q p κ _ α a W bounded⟩⟩

end QL.PRS17

#named

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.P02.Inner.Coins
import QL.Quantum.Registers.Lined
import QL.Close.Format.Printed
import QL.Extract.Closed
import QL.Named.Library.Algo
import QL.Named.Library.Closing

/-! # Paper 2, Part 1 and Appendix A: sampling and trials with random bits, of named programs.
Nothing is assumed. -/

namespace QL.P02

open Common End

/-- Lemma A.2 (a); P03 Lemma 1.8 (a). -/
def progCoset : Made from exists_samplesCoset

/-- P02 Lemma A.2 (a); P03 Lemma 1.8 (a). -/
theorem progCoset_spec : SamplesCoset progCoset.oalg := by named

/-- Lemma A.2 (b); P03 Lemma 1.8 (b). -/
def progNormal : Made from exists_samplesNormal

/-- P02 Lemma A.2 (b); P03 Lemma 1.8 (b). -/
theorem progNormal_spec : SamplesNormal progNormal.oalg := by named

/-- Proposition A.4 for Proposition 7.2. -/
def progSisTrial : MadeAfter from exists_sisCoins

/-- P02 Proposition A.4 for the trial of Proposition 7.2. -/
theorem progSisTrial_spec : SisCoins progSisTrial.oalg := by named

/-- Proposition A.4 for Lemma 8.5. -/
def progUnitTrial : MadeAfter from exists_unitCoins

/-- P02 Proposition A.4 for the trial of Lemma 8.5. -/
theorem progUnitTrial_spec : UnitCoins progUnitTrial.oalg := by named

/-- Proposition A.4 for Proposition 10.10. -/
def progModuleTrial : MadeAfter from exists_moduleCoins

/-- P02 Proposition A.4 for the trial of Proposition 10.10. -/
theorem progModuleTrial_spec : ModuleCoins progModuleTrial.oalg := by named

/-- Proposition A.4 for Proposition 11.5. -/
def progCombiningTrial : MadeAfter from exists_combiningCoins

/-- P02 Proposition A.4 for the trial of Proposition 11.5. -/
theorem progCombiningTrial_spec : CombiningCoins progCombiningTrial.oalg := by named

/-- After Proposition 11.5. -/
def progFromCombining : MadeAfter × MadeAfter from exists_fromCombining

/-- P02, after Proposition 11.5. -/
theorem progFromCombining_spec : FromCombining cComb progFromCombining.1.oalg progFromCombining.2.oalg := by named

end QL.P02

#named

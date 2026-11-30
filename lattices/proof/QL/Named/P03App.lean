/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Gates
import QL.P03.PartOne.Ends.Appendix
import QL.Named.Library.Crypto
import QL.Named.Library.Quantum

/-! # Paper 3, Fact A.3 and the size of the distinguisher of Corollary 5.2, of named programs

Nothing is assumed. -/

namespace QL.P03

open QL.Common

/-- The programs that are read off the kit. -/
private def tools (kit : Kit) from @Kit.Fits.kitted kit kit.table

/-- The same with the words for the phase shifts. -/
private def turnWords (kit : Kit) from @Kit.Fits.turning kit kit.table

/-- The data of the programs. -/
def amplitudeMade (kit : Kit) : Made × ℕ × (BinaryTree × ℕ × ℕ) × (Play.Herald × ℕ) × Expand.Linear × ℕ from
  exists_amplitudeEstimation (turnWords kit)
/-- P03 Fact A.3. -/
theorem amplitudeEstimation_named : GateSet.OverStandard fun 𝒢 kit =>
    let (s, e, w, r, s', C) := amplitudeMade kit
    AmplitudeEstimation 𝒢.Gate s.oalg (Expand.unroller e w s.oalg r) (Expand.machine e w s.oalg s') C := by named

/-- The program that computes the template of the distinguisher, and the exponent. -/
def feedingMade (kit : Kit) : Made × ℕ from exists_feedingSize (tools kit)
/-- No assumption. P03 Corollary 5.2, last sentence of the proof. -/
theorem feedingSize_named : GateSet.OverStandard fun 𝒢 kit =>
    let (s, C) := feedingMade kit
    FeedingSize 𝒢.Gate s.oalg C := by named

end QL.P03

#named

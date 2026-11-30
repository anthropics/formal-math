/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Gates
import QL.P03.PartOne.Ends.Lemmas
import QLStatement.P01.Circuits.Input
import QLStatement.P01.Keys.Search
import QLStatement.P02.Text.TwoRuns
import QL.Text.Alg.Vegas.Seeds
import QL.Named.Library.Crypto
import QL.Named.Library.Quantum

/-! # Paper 3, Section 11: Propositions 11.4, 11.7, Lemma 11.6 and the proof of Theorem 5.1 (a), of named programs

Nothing is assumed. -/

namespace QL.P03

open QL.Common

/-- The programs and the words for the rotations and phase shifts that are read off the kit for the set of gates. -/
private def gear (kit : Kit) from @Kit.Fits.turning kit kit.table

/-- The data of the programs. The four theorems below are stated for one instance of `Reals`, that of `QL/P03/Reals`. -/
def estimationMade (kit : Kit) : TwinData × Made × ℕ from exists_estimation (gear kit)
@[inherit_doc estimationMade] def firstMade (kit : Kit) : TwinData from exists_firstAlgorithm (gear kit)
@[inherit_doc estimationMade] def decodingMade (kit : Kit) : TwinData × Made × ℕ from exists_decoding_prog (gear kit)
@[inherit_doc estimationMade] def samplingMade (kit : Kit) : Made × ℕ × ℕ × (BinaryTree × ℕ × ℕ) × Play.Herald × ℕ from
  exists_sampling (gear kit)

/-- P03 Proposition 11.4. -/
theorem estimation_named : GateSet.OverStandard fun 𝒢 kit =>
    let (T, H, d) := estimationMade kit
    Estimation 𝒢.Gate T.twin H.oalg 740 d := by named

/-- P03 Theorem 5.1, proof of (a): the first algorithm and its quantum variant. -/
theorem firstAlgorithm_named : GateSet.OverStandard fun 𝒢 kit =>
    FirstAlgorithm 𝒢.Gate (firstMade kit).twin (10 ^ 30) (10 ^ 12) := by named

/-- P03 Lemma 11.6. -/
theorem decoding_named : GateSet.OverStandard fun 𝒢 kit =>
    let (T, H, d) := decodingMade kit
    Decoding 𝒢.Gate T.twin H.oalg (10 ^ 30) d := by named

/-- P03 Proposition 11.7. -/
theorem sampling_named : GateSet.OverStandard fun 𝒢 kit =>
    let (s, e, l, w, r) := samplingMade kit
    Sampling 𝒢.Gate s.oalg (Expand.unroller l w s.oalg r) e l (2 * 10 ^ 13) := by named

end QL.P03

#named

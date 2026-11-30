/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Gates
import QL.P03.Limits.Entropy
import QL.P03.Limits.Price
import QL.P03.Limits.Text
import QL.P03.PartOneSteps
import QL.Quantum.Ops.Typed.Qubits
import QL.Quantum.Staged.Carrying.Carries
import QLStatement.P03.Lemmas.One
import QLStatement.Base.Number.Written
import QL.Quantum.Ops.Typed.Basic
import QL.Quantum.Long.Run
import QL.Named.Library.Closing

/-! # Paper 3: elliptical noise (Section 5.1); Section 13; Lemma 11.1, of a named program. Nothing is assumed. -/

namespace QL.P03

open Machine

/-- P03 Section 5.1: elliptical noise. -/
theorem elliptical_end : Elliptical := elliptical_spec

/-- P03 Proposition 13.1. -/
theorem normLower_end : Limits.NormLower := normLower

/-- P03 Proposition 13.2 (a), for every set of gates. -/
theorem priceQuantum_end (𝒢 : GateSet) : Limits.PriceQuantum 𝒢.Gate := priceQuantum _

/-- P03 Proposition 13.2 (b). -/
theorem priceClassical_end : Limits.PriceClassical := priceClassical

/-- P03 Proposition 13.3. -/
theorem entropyMax_end : Limits.EntropyMax := entropyMax

/-- The data of the program that computes `h_ψ`, and the exponent. -/
def sizesMade : Source × ℕ from exists_boundedSizes
/-- P03 Lemma 11.1. -/
theorem boundedSizes_named : BoundedSizes sizesMade.1.plain sizesMade.2 := by named

end QL.P03

#named

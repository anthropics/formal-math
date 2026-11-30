/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QLStatement.P01.Circuits.Input
import QL.Analysis.Growth.Asymp
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.GroupTheory.SemidirectProduct
import QL.Prob.Uniform.Characters
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import QLStatement.P01.Text.Decoding.Samples
import QL.Extract.Closed
import QL.Named.Library.Errors
import QL.Named.Library.Quantum
import QL.Named.Library.Short
import QLStatement.P01.Circuits.Input
import QL.P02.Side.Hermite

/-! # Paper 2, Section 12.3: the reduction from SIVP to Hermite-SVP, of a named program -/

namespace QL.HSVP

open Common

/-- The data of the reduction from SIVP to Hermite-SVP that paper 2 mentions in Section 12.3. -/
def projectingData : MadeAfter from exists_sivpFromHermite
theorem projectingData_spec : SivpFromHermite projectingData.oalg := by named

end QL.HSVP

#named

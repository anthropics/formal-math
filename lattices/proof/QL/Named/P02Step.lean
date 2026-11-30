/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Gates
import QL.P02.PartThree.Inner.Step
import QL.Named.Library.Circuits
import QL.Named.Library.Crypto

/-! # Paper 2: Theorem 19.6 (b) and Corollary 19.7 (paper 3: Theorem 2.6 (b) and Corollary 2.7) in finite precision -/

namespace QL.P02

open Common End

/-- The data of the programs for the set of gates that `kit` describes, with the exponents of their bounds. -/
def madeStep (kit : Kit) : MadeBoxAfter × MadeBoxAfter from exists_finiteStep kit kit.table
/-- P02 Theorem 19.6 (b) and Corollary 19.7 for the finite-precision version, Appendix B.1; P03 Theorem 2.6 (b) and
Corollary 2.7. Over every set of gates as in Section 19.1. Nothing is assumed. -/
theorem finiteStep : GateSet.OverStandard fun 𝒢 kit =>
    FiniteStep 𝒢.Gate (madeStep kit).1.prog (madeStep kit).2.prog 54 := by named

end QL.P02

#named

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Three.Module

/-! TRUSTED. No machine here. Paper 1, Remark 23.8: Find, with a rank-two oracle in the executions of Approx. -/

public section

namespace QL

variable [DegreeFacts] [Part3.Apps] [WeylFacts] [FlagFacts] [SphereFacts]

/-- Construction 24.6, the calls of Approx to RankTwo_N being left to an oracle. -/
@[expose] noncomputable def FiltQuery.findTwo (x : FiltQuery) : Alg (Two (EN (halfLog x.n))) (x.Chain × x.Cert) := do
  let (U, C, B) ← x.q.overText x.n
  U.find (C.under U B) Approx.approx

/-- The same, with its output written. -/
@[expose] noncomputable def ModuleLattices.ModuleLattice.findTwo (Λ : ModuleLattices.ModuleLattice) :
    Alg (Two (EN (halfLog Λ.n))) Λ.Output :=
  Λ.query.findTwo.bind fun o => .pure (Λ.plain o)

end QL

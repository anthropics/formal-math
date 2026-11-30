/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Notions
public import PaperDetails.Common.ProgramCode
public import PaperDefs.Common.Circuits
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Model.Quantum
public import QLStatement.Base.Registers.Distance
public import QLStatement.Base.Tasks.Linear
import QL.LinAlg.Form.Rational
import QL.LinAlg.Hermite.Basic
public import QL.Tactic.Small

/-! # Paper 1: the Gram matrices of `PaperDefs` are positive definite -/

public section

namespace QL.P01

theorem IsGramMatrix.posDef {m : ℕ} {G : Square m} (h : IsGramMatrix G) : G.PosDef := Matrix.posDef_map_intCast_iff.1 h

end QL.P01

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Model.Oracle

/-! TRUSTED. The words in which a given program is answered. -/

public section

namespace QL.Common

variable {A α : Type} [Enc A] [Enc α]

/-- The answer as a word; ones only if there is none or if it is too long. -/
@[expose] def writeAns (W : ℕ) (o : Option A) : BitVec W :=
  o.elim (.allOnes W) fun y => if (enc y).prefixCode.length ≤ W then word W (enc y).prefixCode else .allOnes W

variable (P : PolyOracleProgram) (u : ℕ) (x : α)

/-- The number of bits of queries, answers and output. -/
@[expose] def PolyOracleProgram.wide : ℕ := P.width (wordsOf x).length u

end QL.Common

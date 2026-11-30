/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Problem
public import QLStatement.Base.Machine.Run
public import PaperDetails.Common.Calls
public import PaperDefs.Common.Programs
public import PaperDetails.Common.Circuit

/-! TRUSTED. A named program for NP. The classes are in `PaperDefs/Common/Programs`. -/

public section

namespace QL

namespace Promise

variable {α : Type} (A : Promise α) [Enc α]

/-- The polynomial-time program `V` accepts some witness of at most `(|x| + 2)^c` bits for every YES instance `x`, and
no witness of any length for a NO instance; so `A` is in NP (`InNPBy.inNP`). -/
structure InNPBy (V : Crypto.Prog Empty Empty) (C c : ℕ) : Prop where
  time : PolyTime V C
  complete : ∀ x, A.yes x → ∃ w : List Bool, w.length ≤ (bitSize x + 2) ^ c ∧ Maps V C (x, w) true
  sound : ∀ x, A.no x → ∀ w : List Bool, Maps V C (x, w) false

end Promise

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Banks
public import QL.Tactic.Small

/-! # A run by one of some plans is a run by one of more plans -/

public section

namespace QL.InputTrial

open Crypto

variable {Y : Type} {F : InputTrial Y} {plans plans' : Set QAct.Plan} (le : plans ⊆ plans')
include le

theorem RunBy.mono {p} (h : F.RunBy p plans) : F.RunBy p plans' :=
  have ⟨n, J, j, a, d, start, write, body, lay, last, holds, written, main, ⟨plan, mem, sub⟩, rest⟩ := h
  ⟨n, J, j, a, d, start, write, body, lay, last, holds, written, main, ⟨plan, le mem, sub⟩, rest⟩

theorem following_mono {Ω : Type} {ar : Arity Ω Empty} {m : ℕ} {read : BitVec m → Y} {l o}
    (h : F.following (ar := ar) plans read l o) : F.following plans' read l o :=
  h.imp_right <| .imp fun _ => .imp_left fun ⟨base, p, run, seen⟩ => ⟨base, p, run.mono le, seen⟩

end QL.InputTrial

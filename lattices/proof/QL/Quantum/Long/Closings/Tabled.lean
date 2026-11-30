/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Long.Closings.Self
import QL.Host.Device.Spelled
public import QL.Machine.Table.Linked

/-! # The table of a program that computes its level is computed from the rows of its trees -/

public section

namespace QL.Long

open Crypto ProgramTable

theorem Front.spelled_before {Ω : Type} {φ : Prog (Adjoin Empty) Empty → Prog Ω Empty} {names} (hφ : Respells φ names)
    {num} (f : Front) {rest} (h : Spelled φ num rest) : Spelled φ num (f.before rest) := by
  have first : Listed (ProgramTable.numbers Empty.elim) (Machine.idleDevice.program f.first).prog := by
    rw [Lang.Program.prog, ← id_eq (Asm.Code.assemble _)]
    exact (Machine.idleDevice.spelled f.first .id _).assemble _ .id _
  exact (Spelled.const _ _ _).seq hφ ((Spelled.call hφ first ..).seq hφ h)

/-- The program holds the rows of the trees, not the instructions that write them. -/
theorem Source.listed (s : Source) (num : Empty → ℕ) : Listed (ProgramTable.numbers num) s.prog := by
  have quiet : Respells (silence : Prog (Adjoin Empty) Empty → Prog Empty Empty) id := .renameCalls id
  have numbers : Spelled silence (ProgramTable.numbers num) s.numbers := by
    unfold Source.numbers
    cases s.front
    exacts [Front.spelled_before quiet _ (.const _ _ _),
      Front.spelled_before quiet _ (Front.spelled_before quiet _ (.const _ _ _))]
  have body : Spelled silence (ProgramTable.numbers num) s.body :=
    numbers.seq quiet ((Spelled.const _ _ _).seq quiet (noting.spelled _ quiet _))
  exact body.assemble _ quiet _

end QL.Long

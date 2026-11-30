/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Bits
public import PaperDetails.P01.Letters

/-! TRUSTED. Programs with bounds for the steps and for the memory that depend on the input (`PaperDefs/Common/Programs`).
Except in `QuantumTime` the program is classical. It is given the string of its input, filled up with zeros to whole
words, and is told the number of words; it writes a one and the string of its output. Memory is counted in words of
64 bits (`Outcome.space`: the text of the program, the cells that differ from the input, the output included, and the
registers, also those of the subprograms in progress, and a record for each call in progress). The machine has random
access: a cell is read or written in one step; to load or to copy an address costs a step for each of its words; to
compare two addresses, or to add a word to one, is one step. The steps count the text and the words that it is told. -/

public section

namespace QL

open Crypto

variable {α β : Type} [Enc α] [Enc β]

/-- Time and memory `2^O(n) s^O(1)` on an input of `s` bits. The program is not told `n`. -/
@[expose] def Common.ExpTime (P : Prog Empty Empty) (c n : ℕ) (x : α) (good : β → Prop) : Prop :=
  DeterministicTime P x (2 ^ (c * n) * (bitSize x + 2) ^ c : ℕ) good

end QL

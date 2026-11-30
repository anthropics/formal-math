/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.P01.LongCircuits.Sampler
import QL.Extract.Closed
import QL.Named.Library.Circuits

/-! # Paper 1: the data of the sampler of Proposition 7.3, which the named programs of all parts share -/

namespace QL.Named

/-- A program with the constant `C` of its bounds and the exponent `e` of the length of its output. -/
abbrev Triple (α : Type) : Type := α × ℕ × ℕ

def Triple.C {α : Type} (x : Triple α) : ℕ := x.2.1
def Triple.e {α : Type} (x : Triple α) : ℕ := x.2.2

/-- The data of the programs, after those of the circuits. -/
def after {α β : Type} (x : α × β) : β := x.2

end QL.Named

extract QL.Sampler.exists_server

#named

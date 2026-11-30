/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.PartOne
public import QL.Close.Words.Long

/-! # The programs that compute the length of their queries, from their data -/

public section

namespace QL.P03

open QL.Common

/-- The data of a program that computes the length of its queries. -/
abbrev MadeR : Type := (Tape.Source × ℕ) × ℕ

/-- The program of `s`, with words of the exponent `s.2`. -/
@[expose] def Runner.ofSource (s : MadeR) : Runner := ⟨asker s.1, s.2⟩

end QL.P03

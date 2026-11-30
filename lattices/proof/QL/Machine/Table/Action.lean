/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Tactic.Enc.Derive

/-! # The operations of a machine on its bank of qubits -/

public section

namespace QL.ProgramTable

/-- An operation on the bank of qubits, with gates from `G`. -/
inductive Action (G : Type) : Type
  | gate (g : G) (qs : List ℕ)
  | measure (q : ℕ)
  | alloc (k : ℕ)
  | free (k : ℕ)
  deriving Enc

end QL.ProgramTable

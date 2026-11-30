/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.One.Circuits

/-! TRUSTED. Paper 1, Convention A.9: a list in a uniform circuit has a fixed number of entries of fixed length. -/

public section

namespace QL

/-- The integer has at most `64 κ` bits in two's complement. -/
@[expose] def FitsWords (κ : ℕ) (z : ℤ) : Prop := -2 ^ (64 * κ) ≤ 2 * z ∧ 2 * z < 2 ^ (64 * κ)

/-- Each bit beside its negation: strings of the same length are written on the same number of qubits. -/
@[expose] def rails (l : List Bool) : List (Bool × Bool) := l.map fun b => (b, !b)

namespace IntLat

variable {m : ℕ} (κ : ℕ)

/-- The entry for `P`: the Hermite normal form of a basis and zero rows, with `κ` words for each integer. -/
@[expose] noncomputable def entry (P : Submodule ℤ (Fin m → ℤ)) : List (Bool × Bool) := rails (latBits κ P)

/-- The list in `m` entries; the empty entries, which have zero rows only, come last. -/
@[expose] noncomputable def entries (l : List (Submodule ℤ (Fin m → ℤ))) : List (List (Bool × Bool)) :=
  (List.range m).map fun j => entry κ (l.getD j ⊥)

/-- The entries represent the members, and those that are not empty are in the lexicographic order of their bit
strings. -/
structure SortedEntries (l : List (Submodule ℤ (Fin m → ℤ))) : Prop where
  length_le : l.length ≤ m
  fits : ∀ P ∈ l, ∀ i j, FitsWords κ (padded P i j)
  sorted : l.Pairwise fun P Q => (enc (entry κ P)).prefixCode ≤ (enc (entry κ Q)).prefixCode

end IntLat

end QL

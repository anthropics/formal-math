/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Enc

/-! TRUSTED. A finite set as an index type. -/

public section

namespace QL

/-- A finite set as an index type (after `open scoped Sets`): its elements in the order of their encodings. -/
noncomputable scoped instance (priority := high) Sets.enumCoe {α : Type} [Enc α] (s : Finset α) : Enumeration s where
  list := (elems s).attachWith (· ∈ s) fun _ h => Finset.mem_toList.1 ((List.perm_insertionSort ..).subset h)
  nodup := .of_map Subtype.val (by simpa [elems] using (List.perm_insertionSort ..).nodup_iff.2 s.nodup_toList)
  complete := by simp [elems]

end QL

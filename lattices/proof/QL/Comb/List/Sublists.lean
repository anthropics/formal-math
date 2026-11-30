/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.List.Sublists
public import QL.Tactic.Small
import Mathlib.Tactic.Ring

/-! # The list of the short sublists -/

public section

namespace List

theorem filter_sublists'_cons {δ : Type*} (c : ℕ) (a : δ) (l : List δ) :
    (a :: l).sublists'.filter (·.length ≤ c) = l.sublists'.filter (·.length ≤ c) ++
      ((l.sublists'.filter (·.length ≤ c)).map (a :: ·)).filter (·.length ≤ c) := by
  simp only [sublists'_cons, filter_append, filter_map, filter_filter]
  congr 3 with u
  simp
  omega

end List

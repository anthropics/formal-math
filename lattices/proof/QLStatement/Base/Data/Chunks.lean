/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings
public import PaperDetails.Common.Strings

/-! TRUSTED. A list is cut into pieces of equal length. -/

public section

/-- The first `m` pieces of `k` members. -/
@[expose] def List.chunks {α : Type*} (m k : ℕ) (s : List α) : List (List α) := (range m).map (chunk k · s)

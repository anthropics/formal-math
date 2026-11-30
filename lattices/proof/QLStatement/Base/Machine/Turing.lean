/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Basic.Real.Basic
public import PaperDetails.Common.Turing

/-! TRUSTED. What a multitape Turing machine (`PaperDetails/Common/Turing`) leaves on its first tape. -/

public section

namespace QL

namespace Turing

variable {Γ : Type}

open Classical in
/-- The string from the head to the first blank. -/
@[expose] noncomputable def string (T : ℤ → Option Γ) : List Γ :=
  if h : ∃ n : ℕ, T n = none then (List.range (Nat.find h)).filterMap fun n : ℕ => T n else []

end Turing

end QL

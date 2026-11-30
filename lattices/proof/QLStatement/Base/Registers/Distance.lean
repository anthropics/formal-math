/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Hiding

/-! TRUSTED; no machine here. A state beside a register in the state zero (paper 1, Convention A.9). -/

public section

namespace QL

open Classical in
/-- The vector `φ ⊗ |0⟩`, the ancilla qubits `N` being in the state zero. -/
@[expose] noncomputable def besideZero {Z N : Type} [Zero N] (φ : Z → ℂ) : Z × N → ℂ :=
  fun p => if p.2 = 0 then φ p.1 else 0

end QL

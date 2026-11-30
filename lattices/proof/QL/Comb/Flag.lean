/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Slopes
public import QL.Tactic.Small
import QL.Comb.Sequence

/-! # Flags in a bounded lattice -/

public section

namespace QL

variable {α : Type} [Lattice α] [BoundedOrder α] {Y : ℕ → α} {p i j : ℕ}

theorem IsWeakFlag.mono (h : IsWeakFlag Y p) (hij : i ≤ j) (hj : j ≤ p) : Y i ≤ Y j :=
  le_of_steps (fun l _ hl => h.le l (hl.trans_le hj)) hij

theorem IsFlag.lt (h : IsFlag Y p) (i : ℕ) (hi : i < p) : Y i < Y (i + 1) := (h.le i hi).lt_of_ne (h.ne i hi)

theorem IsFlag.of_lt (zero : Y 0 = ⊥) (last : Y p = ⊤) (lt : ∀ i < p, Y i < Y (i + 1)) : IsFlag Y p :=
  ⟨⟨zero, last, fun i hi => (lt i hi).le⟩, fun i hi => (lt i hi).ne⟩

end QL

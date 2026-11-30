/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Sound
public import Crypto.Lang.Program.Sound
public import PaperDefs.Common.Programs
public import QL.Tactic.Small

/-! # The setting of a run: what the start costs, the numbers that are told, the names of coin and oracle -/

public section

/-- The steps that are charged before the first transition: the text and the numbers that are told. -/
notation "startCost(" P ", " ps ")" => Crypto.Prog.length P + List.sum (List.map Crypto.Prog.wt ps)

namespace QL.Machine

open Crypto Prog

/-- At most four numbers, each at most `T`. -/
structure Informed (ps : List ℕ) (T : ℕ) : Prop where
  four : ps.length ≤ 4
  small : ∀ p ∈ ps, p ≤ T

variable {ps : List ℕ} {T T' : ℕ}

theorem Informed.mono (h : Informed ps T) (le : T ≤ T') : Informed ps T' :=
  ⟨h.four, fun p hp => (h.small p hp).trans le⟩

theorem Informed.single {p : ℕ} (h : p ≤ T) : Informed [p] T := ⟨by simp, by simpa⟩

/-- The words of the numbers. -/
theorem Informed.words_le (h : Informed ps T) : (ps.map wt).sum ≤ 4 * (T + 1) := by
  have each x (hx : x ∈ ps.map wt) : x ≤ T + 1 := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (wt_le_succ p).trans (Nat.succ_le_succ (h.small p hp))
  exact (List.sum_le_length_nsmul _ _ each).trans (Nat.mul_le_mul_right _ (by simpa using h.four))

/-- The names of oracle and coin. -/
abbrev Names : Type := Adjoin (Adjoin Empty)

/-- Their widths. -/
abbrev askSig (W : ℕ) : QSig Names Empty := (oracleAndCoin W).qsig

end QL.Machine

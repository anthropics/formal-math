/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Hosting.Call
public import Crypto.Lang.Program.Strings

/-! # A prologue that changes the input and the level

An algorithm rewrites the input in place; the length that it returns becomes the level of the host. -/

namespace Crypto.Complexity.Hosting

open ITree Asm Lang
open scoped PolyBd

variable {m : ℕ → ℕ} (S : StrAlg m 0) (X : Lengths)

/-- Run `S`, take its length for the level, and load the registers. -/
public def feed : Code Empty Empty := .seq S.code (.seq (.atom (.acopy 1 (.reg 2))) X.load)

/-- The prologue is classical. -/
public theorem classical_feed : (feed S X).Classical := ⟨S.classical_code, by simp, X.classical_load⟩

/-- The table is loaded at the length that `S` returns, and the memory begins with the words that it returns. -/
public theorem prepares_feed : ∃ P, PolyBd P ∧ ∀ {n l out},
    S.den n l = .done out → Prepares X (feed S X) (P n) n l out.1 fun M => ∀ j, M j.1 = out.2 j := by
  obtain ⟨B, hB, run⟩ := S.runs 0
  obtain ⟨c, hc⟩ := X.polyBd_loadCost.le_poly
  have := S.polyBd_bound; have := S.polyBd_bound.poly_comp c
  refine ⟨fun n => 2 * B n + (S.bound n + 1) + poly c (S.bound n), by poly_bd, fun {n l out} den => ?_⟩
  have short := Nat.le_of_lt_succ out.1.2
  have load := (hc out.1).trans (poly_mono c short)
  refine ⟨le_add_left ((X.size_le _).trans load), .seq_done ((den ▸ run n l).at_result.use
    (le_inMemory (Set.Iio_subset_Iio (by dsimp only; omega)) le_rfl)
    fun _ D j ⟨ret, steps⟩ _ => .atom_seq trivial ?_)⟩
  refine (X.runs_load (C := (Asm.Atom.acopy 1 (.reg 2)).act D) (n := out.1) (by simpa using ret.length) le_rfl).use
    (le_inMemory nofun le_rfl) fun _ F _ ⟨⟨r, mem⟩, le⟩ _ => ⟨⟨r, mem ▸ ret.words⟩, ?_⟩
  have := Prog.awt_le_self (D.aregs 2)
  simp [Asm.Atom.steps, ret.length] at *; omega

end Crypto.Complexity.Hosting

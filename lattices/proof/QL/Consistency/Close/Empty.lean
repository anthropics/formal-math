/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Letters.Exist
public import QL.Close.Long.Quantum
import QL.Close.Format.Reading
import Crypto.Machine.Paths
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Rules.Det
import QL.Run.Long.Library.Lists.Tables
import QL.Close.Short.ToPoly

/-! # No program meets a bound against a class without oracles, or in no time -/

public section

section

open scoped ENNReal

namespace QL.Common

open Crypto

/-- The notion is not void: there is an oracle on words, so that something is said. -/
theorem BitwiseOracleProgram.not_meets_bot {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ]
    [Enc.Injective I] [∀ x, Enc.Injective (O x)] (P : BitwiseOracleProgram) (x : α) (L : OracleClass I O)
    {p : ℝ} (pos : 0 < p) : ¬P.Meets (γ := γ) x L p ⊥ := fun ⟨_, meets⟩ =>
  have ⟨K, speaks, _⟩ := Letter.exists_speaks L
  (ENNReal.ofReal_pos.2 pos).not_ge ((meets K speaks).trans (iSup_le fun _ => Tape.mean_le fun _ => by simp))

/-- CONSISTENCY. The same without coins. -/
theorem BitwiseOracleProgram.not_finds_bot {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ]
    [Enc.Injective I] [∀ x, Enc.Injective (O x)] (P : BitwiseOracleProgram) (x : α) (L : OracleClass I O)
    {p : ℝ} (pos : 0 < p) : ¬P.Finds (γ := γ) x L p ⊥ := fun finds => not_meets_bot P x L pos finds.meets

end QL.Common

end

section

namespace QL

open QL.BinaryTree Tape Crypto Common Machine

section

variable {α β : Type} [Enc α] [Enc β] {P : Prog Empty Empty} {x : α} {T T' p p' : ℝ} {good good' : β → Prop}

/-- Consistency: some branch that occurs has halted in time and written a good output. -/
theorem QuantumTime.exists_branch (h : QuantumTime P x T good p) (pos : 0 < p) : ∃ m N : ℕ, (N : ℝ) ≤ T ∧
    ∃ r ∈ runs P [(wordsOf x).length] N (wordsOf x) m, r.weight ≠ 0 ∧ ∃ y, good y ∧ Says r.out y := by
  obtain ⟨m, -, N, hN, -, success⟩ := h
  refine ⟨m, N, hN, ?_⟩
  by_contra none
  exact (pos.trans_le success).not_ge (outputWeight_le_zero_iff.2 fun r hr occurs out => none ⟨r, hr, occurs, out⟩)

/-- Consistency: the empty program, whose result is its input, writes no output on the input `()`. -/
theorem not_qtime_nil (pos : 0 < p) : ¬QuantumTime .nil () T good p := fun h => by
  obtain ⟨m, N, -, r, hr, occurs, y, -, spelt⟩ := h.exists_branch pos
  have halted : r.halted := by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hr
    by_contra running
    exact occurs (ite_eq_right running)
  obtain ⟨_, l, path, out, -⟩ := path_of_halted (runsWith_empty nofun ▸ hr) halted
  rw [Prog.tree, Prog.Control.tree_final (Prog.Control.final_root.2 rfl)] at path
  cases path
  have wide : 0 < m := (Nat.zero_lt_succ _).trans_le (by simpa using spelt.length_le)
  have first : true = r.out.getLsbD 0 := (spelt.getElem (Nat.zero_lt_succ _)).trans (List.getElem_ofFn _)
  have input : r.out.getLsbD 0 = ((wordsOf ()).getD 0 0).getLsbD 0 := out ▸ getLsbD_readBits _ _ _ _ wide
  rw [input, wordsOf_eq] at first
  exact Bool.noConfusion (first.trans (getLsbD_pack [false] 0))

end

end QL

end

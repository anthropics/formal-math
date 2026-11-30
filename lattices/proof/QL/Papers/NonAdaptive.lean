/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Programs
public import QLStatement.P02.Text.TwoRuns
import QL.P02.Exchanges

/-! # Non-adaptive queries: the form of `PaperDefs` follows from that on traces -/

public section

namespace QL.Common

/-- From the traces of a program to its runs. -/
theorem PolyOracleProgram.NonAdaptive.ignoresAnswers {α : Type} [Enc α] {P : PolyOracleProgram} {u : ℕ} {x : α}
    (h : P.NonAdaptive u x) :
    P.IgnoresAnswers u x := by
  intro κ input given O O' _ r run r' run' weight weight' coins
  obtain ⟨P', ⟨silent, -⟩, blind⟩ := h κ input given
  have occurs {O} {r} (run : r ∈ runsWith P.prog [κ, u] (P.time κ u) input O (P.width κ u)) (weight : r.weight ≠ 0) :
      ∃ es, Occurs (oracleAndCoin (P.width κ u)) ⊤ [κ, u] input P' O r.out es ∧
        coinWords es = (coinsIn r.side).reverse ∧ queryWords es = (queriesIn r.side).reverse :=
    (Machine.occurs_of_mem_runsWith (fair := ⊤) (silent ▸ run) weight fun _ _ => trivial).imp fun _ h =>
      ⟨h.1, words_eq_of_exchanges h.2⟩
  obtain ⟨es, trace, drawn, asked⟩ := occurs run weight
  obtain ⟨es', trace', drawn', asked'⟩ := occurs run' weight'
  rw [← List.reverse_inj, ← asked, ← asked']
  exact blind _ _ _ _ _ _ trace trace' (drawn ▸ drawn' ▸ List.reverse_prefix.2 coins)

end QL.Common

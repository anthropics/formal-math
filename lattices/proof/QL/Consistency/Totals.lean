/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Basic
import QL.P01.Counts.RankTwo
public import QLStatement.P01.Text.Three.Approx
public import QLStatement.Base.Lattice.Problems
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Batteries.Data.BitVec.Basic
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Nat.Bitwise

/-! # The laws under `Alg.Expects` are total

`Alg.Expects` speaks of the oracles that are lawful at all queries; it says nothing if one query has no lawful answer
(`expects_stuck`). The laws that the statements use have oracles (for `gauss` see `nonempty_gauss`). -/

public section

namespace QL.Consistency

open Part3

/-- If one query has no law, a text that never returns meets every bound. -/
theorem expects_stuck {S : Interface} {L : Laws S} {q} (lawless : L q = ∅) (p τ f) :
    (Alg.stuck : Alg S Unit).Expects L p τ f 0 := fun _ lawful =>
  (lawless ▸ lawful [] q : _ ∈ (∅ : Set _)).elim

/-- The oracles of the improvement procedure (`Descent.Scene`). -/
theorem nonempty_scene (x : Descent.Scene) (q) : (gaussTwo (E := EN x.k) x.P.a₀ q).Nonempty :=
  RankTwo.nonempty_gaussTwo x.numbers.a₀ q

/-- The oracles of Section 17 and Example 18.6 of paper 1, for every sound rule that chooses the powers of two. -/
theorem nonempty_par [Facts] [Apps] [Pow2Rule] [Pow2Rule.Sound] (k δ : ℕ) (η : ℚ) (q) :
    (gaussTwo (E := EN k) (Approx.par k δ η).a₀ q).Nonempty :=
  RankTwo.nonempty_gaussTwo (RankTwo.near_a0 Nat.one_le_two_pow) q

/-- The answers in `Rank2.Stages.finite`. -/
theorem nonempty_returned [Facts] [Apps] [Pow2Rule] (U : LatData (EN 0) (Fin 2)) (η : ℚ) (q) :
    (Laws.on (fun q a => (∃ b, (Approx.calls U η q).Out ⊤ b) → (Approx.calls U η q).Out ⊤ a) q).Nonempty := by
  have answer : ∃ a, (∃ b, (Approx.calls U η q).Out ⊤ b) → (Approx.calls U η q).Out ⊤ a := by
    by_cases returns : ∃ b, (Approx.calls U η q).Out ⊤ b
    · exact returns.imp fun _ out _ => out
    · obtain q | q := q
      exacts [⟨.inl q.2.1, (returns · |>.elim)⟩, ⟨(Approx.kitOf U η).blank q.1, (returns · |>.elim)⟩]
  obtain ⟨a, allowed⟩ := answer
  exact ⟨.pure a, fun b hb => PMF.eq_of_mem_support_pure hb ▸ allowed⟩

end QL.Consistency

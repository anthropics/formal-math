/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Limits.Price
import QL.Given.Programs.Basic

/-! # Programs with a bound for the running time end -/

public section

namespace QL.Consistency

open Crypto Common P03.Limits Filter Tape
open scoped ENNReal

open _root_.Classical in
/-- The notion `Algorithm.Ends` in the statements of Proposition 13.2 of paper 3 covers the programs with a bound for
the running time whose lists of queries lie in `E`: what they write has a law. -/
theorem ends_of_runs {I α γ : Type} {O : I → Type} [Enc I] [∀ y, Enc (O y)] [Enc α] [Enc γ] [Enc.Injective γ]
    {L : OracleClass I O} {E : List I → Prop} {P : PolyOracleProgram} {u κ : ℕ} {z : α} {input : List Word}
    {μ : PMF (Option γ)} {ok Q} (runs : P.Runs u z L ok Q (· = μ)) (asks : P.Asks u z L E) (gives : Gives κ input z) :
    Algorithm.Ends ⟨P.prog, input, fun _ => [κ, u], fun _ => P.width κ u, fun _ => P.width κ u, fun _ => Common.said⟩
      L E μ := by
  refine ⟨runs.total, fun oracles all y => tendsto_const_nhds.congr' ?_⟩
  let K := oracles (P.width κ u)
  have obeys : Obeys K L := all _
  have halts := runs.halts κ input gives
  let tree (T) := P.prog.output (oracleAndCoin (P.width κ u)).qsig [κ, u] 0 T input (P.width κ u)
  let written (T) : PMF (Option γ) := ((lawOf K.law (tree T) []).map Prod.fst).map (·.bind Common.said)
  let good (y : Option γ) (r : BitVec (P.width κ u)) (t : Transcript (oracleAndCoin (P.width κ u))) : ℝ≥0∞ :=
    @ite _ (QueriesIn E t.base.log ∧ Common.said r = y) (propDecidable _) 1 0
  have inTime (f : BitVec (P.width κ u) → Transcript (oracleAndCoin (P.width κ u)) → ℝ≥0∞) :
      (K.law.mean P.prog [κ, u] (P.time κ u) input fun r => f r.out r.side) =
        ∑' e, lawOf K.law (tree (P.time κ u)) [] e * e.1.elim 0 (f · e.2) :=
    (mean_output halts.1 halts.timely f).trans (worth_eq_lawOf (Prog.Classical.output halts.1 ..) ..)
  have law : written (P.time κ u) = μ := by
    obtain ⟨_, rfl, output⟩ := runs.output κ input gives K obeys
    refine PMF.ext_some fun y => (ProgramTable.map_said ..).trans ?_
    rw [PMF.tsum_map_mul, ← output]
    exact (inTime fun r _ => if Says r y then 1 else 0).symm
  have upper (T y) : (K.law.mean P.prog [κ, u] T input fun r => good y r.out r.side) ≤ written T y := by
    refine (mean_le_output (good y)).trans ((worth_eq_lawOf (Prog.Classical.output halts.1 ..) ..).trans_le ?_)
    simp only [written, PMF.map_comp, PMF.map_apply]
    refine ENNReal.tsum_le_tsum ?_
    rintro ⟨_ | r, t⟩
    · simp
    · by_cases QueriesIn E t.base.log <;> by_cases y = Common.said r <;> simp [good, tree, eq_comm (b := y), *]
  have lower (y) : μ y ≤ K.law.mean P.prog [κ, u] (P.time κ u) input fun r => good y r.out r.side := by
    have sure := (asks κ input gives K obeys).ge.trans_eq (inTime fun _ t => if QueriesIn E t.base.log then 1 else 0)
    rw [inTime (good y)]
    simp only [← law, written, PMF.map_comp, PMF.map_apply]
    refine ENNReal.tsum_le_tsum fun e => ?_
    by_cases possible : e ∈ (lawOf K.law (tree (P.time κ u)) []).support
    · obtain ⟨_, t⟩ := e
      obtain ⟨r, rfl, queries⟩ := PMF.exists_of_one_le_tsum sure possible
      by_cases y = Common.said r <;> simp [good, eq_comm (b := y), *]
    · simp [(PMF.apply_eq_zero_iff ..).2 possible]
  filter_upwards [eventually_ge_atTop (P.time κ u)] with T later
  have between (y) : μ y ≤ K.law.mean P.prog [κ, u] T input fun r => good y r.out r.side := by
    refine (lower y).trans ?_
    rw [OracleLaw.mean_eq_avg halts.1, OracleLaw.mean_eq_avg halts.1]
    exact avg_mono_time later fun r _ t => good y r t
  have same : written T = μ := PMF.eq_of_le fun y => (between y).trans (upper T y)
  exact (between y).antisymm (same ▸ upper T y)

end QL.Consistency

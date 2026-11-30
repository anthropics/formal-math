/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Letters
public import QL.Tactic.Small

/-! # Oracles that answer bit by bit, after a history -/

public section

open scoped ENNReal

namespace QL.Common

open Crypto Letter

variable {I α : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] {L : OracleClass I O} {u : I → ℕ}

section
variable {K : AnswerLaw 64} {t₀ : Transcript (oracleAndCoin 64)}

private theorem chance_append (t : Transcript (oracleAndCoin 64)) :
    K.law.chance (t ++ t₀) = K.law.chance t₀ * (AnswerLaw.law fun t => K (t ++ t₀)).chance t := by
  induction t with
  | nil => exact (mul_one _).symm
  | cons e t ih =>
    obtain ⟨_ | _ | ⟨⟨⟩⟩, q, a⟩ := e <;> exact (congrArg (· * _) ih).trans (mul_assoc ..)

theorem Letter.log_append (t : Transcript (oracleAndCoin 64)) : (t ++ t₀).base.log = t.base.log ++ t₀.base.log := by
  simp only [Transcript.base, Transcript.log, List.filterMap_append]

theorem Letter.desk_append {log log₀ : List (BitVec 64 × BitVec 64)} (clear : pending log₀ = ([], [])) :
    pending (log ++ log₀) = pending log := by
  induction log with
  | nil => exact clear
  | cons e log ih => simp only [List.cons_append, pending, ih]

private theorem kept_of_append {log log₀ : List (BitVec 64 × BitVec 64)} (clear : pending log₀ = ([], []))
    (kept : AnswersFit L u (log ++ log₀)) : AnswersFit L u log := fun e earlier x ⟨later, e'⟩ fetch asked => by
  simpa only [desk_append clear] using
    kept e (earlier ++ log₀) x ⟨later, by rw [← e', List.append_assoc]; rfl⟩ fetch (by rwa [desk_append clear])

private theorem spells_append (l : List Bool) (t : Transcript (oracleAndCoin 64)) :
    answerProbability (fun t => K (t ++ t₀)) t l = answerProbability K (t ++ t₀) l := by
  induction l generalizing t with
  | nil => rfl
  | cons b l ih => simp only [answerProbability, ih, List.cons_append]

end

section
variable {Ω : Type} {ar : Arity Ω Empty} {K : OracleLaw ar} {t₀ : Transcript ar}

/-- The exchanges that are repeated are certain. -/
private theorem chance_repeated {t : Transcript ar} (part : t <:+ t₀) : (K.afterRepeating t₀).chance t = 1 := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨o, q, a⟩ := e
    have some : ∃ a, ⟨o, q, a⟩ :: t <:+ t₀ := ⟨a, part⟩
    have same := (List.suffix_of_suffix_length_le some.choose_spec part le_rfl).eq_of_length rfl
    rw [OracleLaw.chance, ih ((List.suffix_cons ..).trans part), OracleLaw.afterRepeating, dite_eq_left some, one_mul,
      show some.choose = a by simpa using same, PMF.pure_apply_self]

private theorem chance_afterRepeating (t : Transcript ar) : (K.afterRepeating t₀).chance (t ++ t₀) = K.chance t := by
  induction t with
  | nil => exact chance_repeated List.suffix_rfl
  | cons e t ih =>
    obtain ⟨o, q, a⟩ := e
    have late : ¬∃ a, ⟨o, q, a⟩ :: (t ++ t₀) <:+ t₀ := fun ⟨_, part⟩ => by simpa using part.length_le
    rw [List.cons_append, OracleLaw.chance, ih, OracleLaw.afterRepeating, dite_eq_right late]
    simp [OracleLaw.chance]

end

/-- PAPER. P01 Definition 9.7 and Convention 17.8, «conditionally on its history», for probabilities and steps, of calls
and of parts of a run. -/
theorem conditionallyOnHistory : P01.ConditionallyOnHistory L u := by
  intro K ⟨speaks, kept⟩ t₀ possible ended
  let later : AnswerLaw 64 := fun t => K (t ++ t₀)
  have whole {t} (occurs : later.law.chance t ≠ 0) : K.law.chance (t ++ t₀) ≠ 0 :=
    chance_append t ▸ mul_ne_zero possible occurs
  refine ⟨⟨⟨fun t occurs => (speaks.1 _ (whole occurs)).imp fun _ all => ?_, fun t y now => ?_⟩, fun t occurs => ?_⟩,
    fun P ps T input m f => ?_⟩
  · exact kept_of_append ended (log_append t ▸ all)
  · simpa only [spells_append] using speaks.2 (t ++ t₀) y (by rwa [log_append, desk_append ended])
  · exact kept_of_append ended (log_append t ▸ kept _ (whole occurs))
  simp only [OracleLaw.mean]
  split
  swap
  · exact (mul_zero _).symm
  refine (tsum_congr fun t => ?_).trans ENNReal.tsum_mul_left
  by_cases begun : t₀ <:+ t
  · obtain ⟨t, rfl⟩ := begun
    rw [chance_append, chance_afterRepeating, mul_assoc]
  · have none (O) : ∀ r ∈ runsWith P ps T input O m, ¬(r.side = t ∧ t₀ <:+ r.side) := fun _ _ h => begun (h.1 ▸ h.2)
    simp +contextual [← ite_and, List.map_congr_left fun r hr => ite_eq_right (none _ r hr)]

/-- The steps of a call: the bound holds for a run of `P` that begins after a possible history `t₀` in which all
messages have ended. -/
theorem VegasByLetters.after {P : Prog (Adjoin (Adjoin Empty)) Empty} {x : α} {N : ℝ≥0∞}
    (vegas : VegasByLetters P x L u N) {K : AnswerLaw (64 * 1)} (speaks : AnswersByLetters K L)
    (kept : ∀ t, K.law.chance t ≠ 0 → AnswersFit L u t.base.log) {t₀ : Transcript (oracleAndCoin (64 * 1))}
    (possible : K.law.chance t₀ ≠ 0) (ended : pending t₀.base.log = ([], [])) :
    (AnswerLaw.law fun t => K (t ++ t₀)).LasVegas P [(wordsOf x).length] (wordsOf x) N :=
  have later := (conditionallyOnHistory K ⟨speaks, kept⟩ t₀ possible ended).1
  vegas _ later.1 later.2

end QL.Common

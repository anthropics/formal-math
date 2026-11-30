/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Lemmas.Trusted.Faster
public import QL.P01.Claims.Programs.Stopped
import QL.P01.Claims.Programs.WithOracle
import QL.P01.MaxSlope.Exist
import QL.P01.Witness.Modules
public import QLStatement.P01.Lemmas.AppendixD.Spaced

/-! # Paper 1: the hypotheses on oracles can be met

Corollary 9.11, Definition 17.7, Remark 23.8 and Lemma D.5. -/

public section

namespace QL.Consistency

open ModuleLattices Part3 Machine _root_.QL.RankTwo
open scoped NNReal

/-- Corollary 9.11: the text that asks for the filtration of one module lattice. -/
theorem returnsAfter_ask {x : FiltQuery} (hx : filtrationProblem.IsInstance x) :
    ReturnsAsking (.ask x) 1 (filtrationOf x.q.G) := by
  refine fun f hf => ⟨?_, ((sol_iff hx.1).1 (hf x hx)).symm, fun n r hr => ?_⟩
  · rw [Alg.expected_eq_wp]
    simp [Alg.wp, Fn.restrict, Laws.fn]
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨le_rfl, List.forall_mem_singleton.2 hx⟩

/-- Corollary 9.11: the oracle that answers with the filtration and a certificate has zero error. -/
theorem exists_zeroError [Sampler.Supplier] (T : Stopping) : ∃ O, @ZeroError _ (settings T) O := by
  obtain ⟨C, certificate⟩ := exists_certificate_of_duality
  have answer (x : FiltQuery) : ∃ o : certSig.Answer x, filtrationProblem.IsInstance x →
      ∃ r, o = some r ∧ (verifying (S := noInterface) ⟨x, r⟩).Out ⊤ true := by
    by_cases hx : filtrationProblem.IsInstance x
    · obtain ⟨π, -, accepted⟩ := certificate ⟨x, hx⟩ _ le_rfl
      exact ⟨_, fun _ => ⟨(_, π), rfl, Answered.Passes.accepted (e := ⟨x, _, π⟩) ⟨hx.1, hx.2, accepted⟩⟩⟩
    · exact ⟨none, fun h => (hx h).elim⟩
  choose o ho using answer
  refine ⟨fun _ x => .pure (o x), fun _ x hx => ?_⟩
  obtain ⟨r, e, out⟩ := ho x hx
  exact ⟨by simp [e], fun r' occurs => Option.some.inj ((PMF.eq_of_mem_support_pure occurs).trans e) ▸ out⟩

/-- Definition 17.7: the zero form is a wrong answer. -/
theorem not_correct_zero {k : ℕ} {a₀ : ℚ} {q : Query (EN k)} : ¬q.Correct a₀ (.inl 0) := fun form => by
  obtain ⟨v⟩ : Nonempty (Place (EN k)) := inferInstance
  have lower := smul_totLe_iff.1 form.lower v
  have pos := ((totPos_gram q.r_pos q.t v).smul (show (0 : ℝ) < (1 / 3 : ℚ) by norm_num)).diag_pos (i := 0)
  have nonpos := (Matrix.le_iff.1 lower).diag_nonneg (i := 0)
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.zero_apply, map_zero, zero_sub, neg_nonneg] at nonpos
  exact nonpos.not_gt pos

/-- Lemma D.5: before the first exchange no call is counted, so that the steps up to it are bounded. -/
theorem segment_nil [Facts] [Apps] (Λ : ModuleLattice) : Segment Λ [] 0 :=
  ⟨[], none, .start (D := Display.grouped _) ⟨fun _ => .inl ⟨rfl, rfl⟩, fun _ => rfl⟩ _, rfl, rfl⟩

/-- Lemma D.5: a generation of `n` random bits counts once, and shows `n` exchanges with the coin. -/
theorem grouped_coins {n : ℕ} {calls bits} (run : (coins n).Shown spokenDisplay.grouped calls (some bits)) :
    calls.length = 1 ∧ (exchanges (calls.flatten.map (·.1))).length = n := by
  obtain ⟨-, ⟨⟩⟩ | ⟨_, rfl, first, l, rfl, idle, xs, seen, -, read⟩ := run
  have silent : exchanges (first.map (·.1)) = [] := List.filterMap_eq_nil_iff.2 (List.forall_mem_map.2 fun s hs => by
    obtain ⟨_, _, act | act⟩ := idle s hs <;> rw [act])
  have count : xs.length = n := by simpa using congrArg List.length (read _ rfl)
  refine ⟨rfl, ?_⟩
  rw [List.flatten_singleton, List.map_append, exchanges, List.filterMap_append, ← exchanges, silent, seen]
  simpa [List.filterMap_map] using count

/-- Remark 23.8: the program of Proposition 23.5 is a rank-two algorithm, for all lengths `β'` of the inputs. -/
theorem solvesPlanes_of_answerer {F cs C} (h : Answerer F cs C) (k β' : ℕ) :
    ∃ T : ℝ≥0, SolvesPlanes F cs k β' ((2 * 2 ^ k) ^ C) ((2 * 2 ^ k * (2 * β')) ^ C) T :=
  have ⟨_, brief⟩ := exists_shortAnswers
  ⟨Real.toNNReal _, fun q short => Samples.solves (Samples.mono (h k q (2 * β') ((BitsLe.le (q.data, q.x)).trans
    (Nat.mul_le_mul_left 2 ((leafCount_le_length_bitsOf q).trans short))))
    (fun _ correct => correct _ (mod_cast (isA0_a0 k).le)) le_rfl le_rfl le_rfl) (brief.bitSize_lt q)⟩

/-- The hypothesis on `B` in `FasterFind`, for every module lattice and all large constants `C`. -/
theorem solvesPlanes_mStar {F cs C₀} (h : Answerer F cs C₀) : ∀ C ≥ 3 * C₀ + 1, ∀ Λ : ModuleLattice,
    let m := samplingRank C Λ.n Λ.k
    ∃ t : ℝ≥0, 1 ≤ t ∧ SolvesPlanes F cs (halfLog Λ.n) m m (m ^ C) t := by
  intro C large Λ m
  obtain ⟨T, solves⟩ := solvesPlanes_of_answerer h (halfLog Λ.n) m
  have degree : 2 * 2 ^ halfLog Λ.n ≤ m := (pow_one _).ge.trans (pow_le_mStar Λ (by omega))
  have two : 2 ≤ m := (Nat.le_mul_of_pos_right 2 (Nat.two_pow_pos _)).trans degree
  refine ⟨max 1 T, le_max_left .., fun q short => (solves q short).mono (pow_le_mStar Λ (by omega)) ?_
    (mod_cast le_max_right ..)⟩
  calc _ ≤ (m * (m * m)) ^ C₀ := by gcongr
    _ = m ^ (3 * C₀) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

end QL.Consistency

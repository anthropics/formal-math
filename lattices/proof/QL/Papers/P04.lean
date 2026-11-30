/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P04
public import PaperDetails.P04
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Model.Crypto
public import QLStatement.Base.Math.Ring
import QL.Algo.Lattice.Basis.Solve
import QL.P04.Coarse.Coarse
import QL.P04.Intro
import QL.P04.Witness
import QL.P04.End.Moduli
import QL.P04.End.Regev
import QL.Prob.Test.Solvers
public import PaperDetails.Common.GapSPP

/-! The statements of `PaperDefs.P04` and `PaperDetails.P04` on programs follow from the end theorems of paper 4 by
leaving out the clauses on recorded steps. Theorems 6.3, 7.15 and Remark 7.17 hold for all estimates with values in
`[0, 1]` that satisfy (5.1) (`fine_real`, `coarse_real`, `dense_real`); here these are the estimates of
Definition 5.3. -/

namespace QL.P04

open Crypto Common Real Filter End
open Euclid (successiveMinimum minNormalizedDet)

namespace Parameters

variable (x : Parameters)

/-- The same numbers in the form of the end theorems. -/
private def numbers : Numbers := ⟨x.n, x.q, x.k, x.m, x.p, x.αSquared, x.modulus⟩

private theorem basic : x.numbers.Basic :=
  have ⟨levels, samples, advantage⟩ := x.positive
  ⟨x.rank, levels, samples, advantage, x.rate.1, x.rate.2, x.width⟩

variable {x} {P : BitwiseOracleProgram} {C : ℕ} {time : ℝ} {basis : RatMatrix x.n x.n} {d : ℚ}

/-- The time that the statement grants is allowed to the program. -/
private abbrev Enough (x : Parameters) (P : BitwiseOracleProgram) (C : ℕ) (time : ℝ) : Prop :=
  ∀ (y : RatMatrix x.n x.n × ℚ) (steps : ℕ),
  time ^ C * (bitSize (x.numbers.data, y) + 2) ^ C ≤ steps → P.Allows time (x.numbers.data, y) x.numbers.words steps

private theorem enough {K : Numbers → Prop} {u : Numbers → ℝ} (h : TimeAtMost P C K u) (mem : K x.numbers) :
    x.Enough P C (u x.numbers) :=
  fun y steps late => h _ x.basic mem y steps (by rw [rpow_natCast, rpow_natCast]; exact late)

private theorem answers {test : LWETest (x.k * x.n) x.m x.q} {answer : Bool} {r : ℝ} (enough : x.Enough P C time)
    {Φ : PMF (Option Bool) → Prop} (runs : P.Runs time (x.numbers.data, basis, d) x.numbers.words (asOracle test) Φ)
    (likely : ∀ μ, Φ μ → r ≤ μ.prob {o | o = some answer}) : x.Answers P.prog C time basis d test answer r := by
  intro steps late oracle obeys
  obtain ⟨-, -, output⟩ := runs
  obtain ⟨μ, good, law⟩ := output steps (enough (basis, d) steps late) oracle obeys
  refine (ENNReal.ofReal_le_ofReal ((likely μ good).trans_eq (PMF.pr_singleton ..))).trans ?_
  exact (ENNReal.ofReal_toReal (μ.apply_ne_top _)).le.trans (law answer).ge

private theorem decides {yes no} {r₁ r₂ : ℝ} (enough : x.Enough P C time) (h : x.numbers.Decides P time yes no r₁ r₂) :
    x.DecidesOneSided P.prog C time yes no r₁ r₂ := fun basis d independent pos =>
  ⟨fun steps late => (h (fun _ => .pure none) basis d independent pos).1 steps (enough (basis, d) steps late),
    fun test => ⟨fun holds => answers enough (h (.ofTest test) basis d independent pos) fun _ law => law.1 holds,
      fun holds good => answers enough (h (.ofTest test) basis d independent pos) fun _ law =>
        law.2 holds (good.trans_eq (RandomFunction.testAdvantage_eq ..))⟩⟩

/-- More time is granted and a narrower second case is promised. -/
private theorem DecidesOneSided.mono {program D yes no no'} {r₁ r₂ : ℝ}
    (h : x.DecidesOneSided program C time yes no r₁ r₂) (le : C ≤ D) (one_le : 1 ≤ time)
    (far : ∀ L d, 0 < d → no' L d → no L d) : x.DecidesOneSided program D time yes no' r₁ r₂ :=
      fun basis d independent pos => by
  have later : x.timeBound C time basis d ≤ x.timeBound D time basis d := by
    have length : (1 : ℝ) ≤ bitSize (x.input basis d) + 2 := le_add_of_nonneg_of_le (Nat.cast_nonneg _) one_le_two
    unfold timeBound
    gcongr
  obtain ⟨halts, answers⟩ := h basis d independent pos
  exact ⟨fun steps late => halts steps (later.trans late), fun test =>
    ⟨fun holds steps late => (answers test).1 holds steps (later.trans late),
      fun holds good steps late => (answers test).2 (far _ _ (mod_cast pos) holds) good steps (later.trans late)⟩⟩

private theorem inPlaceOf {test : LWETest (x.k * x.n) x.m x.q} {S} {algorithm : Alg S Bool} {allowed N}
    (enough : x.Enough P C time) (h : x.numbers.InPlaceOf P time basis d (.ofTest test) algorithm allowed N) :
    x.InPlaceOf P.prog C time basis d test algorithm allowed N :=
  have ⟨K, answered, few, runs⟩ := h
  ⟨K, answered, few, fun answer => answers enough runs fun _ law => (law answer).ge⟩

private theorem implementsFirst {lg sharp} (enough : x.Enough P C time)
    (right : x.numbers.Decides P time (fun L d => minNormalizedDet L ≤ d)
      (fun L d => (x.par lg sharp).γ * d < minNormalizedDet L) 0.9 0.9)
    (h : x.numbers.InPlaceOfFine x.basic P time lg sharp) : x.ImplementsFirst P.prog C time lg sharp :=
  ⟨decides enough right, fun basis d independent pos =>
    have ⟨ch, pick, fine, law⟩ := h basis d independent pos
    ⟨ch, pick, fine, fun _ => inPlaceOf enough (law _)⟩⟩

private theorem implementsSecond {lg sharp} (enough : x.Enough P C time)
    (right : x.numbers.Decides P time (fun L d => successiveMinimum L 1 ≤ d)
      (fun L d => (x.par lg sharp).γ * d < minNormalizedDet L) 0.9 0.8)
    (dense : BostMultiplicativity → x.numbers.Decides P time (fun L d => minNormalizedDet L ≤ d)
      (fun L d => (x.par lg sharp).γ * d < minNormalizedDet L) 0.9 0.8)
    (h : x.numbers.InPlaceOfCoarse x.basic P time lg sharp) : x.ImplementsSecond P.prog C time lg sharp :=
  ⟨decides enough right, fun multiplicative => decides enough (dense multiplicative), fun basis d independent pos =>
    have ⟨ch, pick, third, coarse, law⟩ := h basis d independent pos
    ⟨ch, pick, third, coarse, fun _ => inPlaceOf enough (law _)⟩⟩

/-- The form of Theorem 1.2. -/
private theorem decides_bySecond {T₀ sharp} {follows : Prop} (enough : x.Enough P C time)
    (h : x.numbers.DecidesMin P time C T₀ ∧ follows ∧ x.numbers.ByCoarse x.basic P time C T₀ sharp) :
    x.DecidesOneSided P.prog C time (fun L d => successiveMinimum L 1 ≤ d)
      (fun L d => C * √x.n * x.factor T₀ * d < successiveMinimum L 1) (2 / 3) (2 / 3) ∧
    x.BySecond P.prog C time T₀ sharp :=
  ⟨decides enough h.1, fun lg kind rank =>
    have ⟨factor, right, dense, inPlace⟩ := h.2.2 lg kind rank
    ⟨factor, implementsSecond enough right dense inPlace⟩⟩

/-- The form of Theorem 1.3. -/
private theorem decides_byFirst {T₀ sharp} {follows : Prop} (enough : x.Enough P C time)
    (h : x.numbers.DecidesDet P time C T₀ ∧ follows ∧ x.numbers.ByFine x.basic P time C T₀ sharp) :
    x.DecidesOneSided P.prog C time (fun L d => minNormalizedDet L ≤ d)
      (fun L d => C * x.factor T₀ * d < minNormalizedDet L) (2 / 3) (2 / 3) ∧ x.ByFirst P.prog C time T₀ sharp :=
  ⟨decides enough h.1, fun lg kind rank =>
    have ⟨factor, right, inPlace⟩ := h.2.2 lg kind rank
    ⟨factor, implementsFirst enough right inPlace⟩⟩

private theorem enough_implementation {lg : ℕ} (ok : (x.par lg).Ok) :
    x.Enough P (11 * P.timeExponent) ((x.par lg).ms + 2 ^ lg) := by
  have time := timeAtMost_of_ok P (x := x.numbers) (h := x.basic) ok
  rw [← Nat.cast_ofNat, ← Nat.cast_mul] at time
  exact enough time rfl

private theorem decides_told {P : PolyOracleProgram} {u yes no} (h : x.numbers.DecidesTold P u yes no) :
    x.Decides P u yes no :=
  fun test good basis d independent pos =>
    h basis d independent pos (.ofTest test) (good.trans_eq (RandomFunction.testAdvantage_eq ..))

private theorem Bounded.ceil {c : ℝ} (h : x.Bounded c) : x.numbers.Bounded (⌈c⌉₊ : ℕ) :=
  .mono x.basic h (Nat.le_ceil c)

end Parameters

public theorem theorem_1_2_detailed : Theorem_1_2_detailed := fun c _ => by
  obtain ⟨s, C, main⟩ := thm_main ⌈c⌉₊ false
  obtain ⟨decides, time⟩ := (main c (Nat.le_ceil c)).oneNumber (Nat.le_ceil c)
  exact ⟨_, _, fun x bounded =>
    Parameters.decides_bySecond (Parameters.enough time bounded) (decides _ x.basic bounded)⟩

public theorem theorem_1_3_detailed : Theorem_1_3_detailed := fun c _ => by
  obtain ⟨s, C, easy⟩ := thm_easy ⌈c⌉₊ false
  obtain ⟨decides, time⟩ := (easy c (Nat.le_ceil c)).oneNumber (Nat.le_ceil c)
  exact ⟨_, _, fun x bounded => Parameters.decides_byFirst (Parameters.enough time bounded) (decides _ x.basic bounded)⟩

public theorem theorem_1_2 : Theorem_1_2 := fun c _ =>
  have ⟨s, C, decides, _⟩ := told_main ⌈c⌉₊
  ⟨s.oalg, C, fun x bounded => Parameters.decides_told (decides _ x.basic bounded.ceil).1⟩

public theorem theorem_1_3 : Theorem_1_3 := fun c _ =>
  have ⟨s, C, decides⟩ := told_easy ⌈c⌉₊
  ⟨s.oalg, C, fun x bounded => Parameters.decides_told (decides _ x.basic bounded.ceil).1⟩

public theorem statement_toldNumber : Statement_toldNumber := fun n large k => by
  refine ⟨le_told n k, ?_⟩
  have : (Nat.clog 2 n : ℝ) ≤ log n ^ 8 := by
    obtain rfl | four := large.eq_or_lt
    · rw [show Nat.clog 2 3 = 2 by decide, Nat.cast_ofNat, Nat.cast_ofNat]
      grw [← log_three_gt_d9]
      norm_num
    · have wide : 1.38 ≤ log n := by logs [Nat.succ_le_of_lt four]
      have near : (Nat.clog 2 n : ℝ) ≤ 3 * log n := by logs [large]
      have power : 3 ≤ log n ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) wide 7)
      grw [near, power, ← pow_succ]
  rw [mul_pow, ← pow_mul, mul_comm k, pow_mul]
  push_cast
  gcongr
  exact le_self_pow₀ (by num) (by norm_num)

public theorem statement_secondReduction : Statement_secondReduction := fun c _ =>
  have ⟨s, C, _, decides⟩ := told_main ⌈c⌉₊
  ⟨s.oalg, C, fun x bounded => Parameters.decides_told (decides _ x.basic bounded.ceil).1⟩

public theorem statement_secondReduction_detailed : Statement_secondReduction_detailed := fun c one_le => by
  obtain ⟨program, C, detailed⟩ := theorem_1_2_detailed c one_le
  refine ⟨program, max C (C₁ * (1000 * (160 * ⌈c⌉₊ + 241))), fun x bounded large => ?_⟩
  obtain ⟨factor, decides, -⟩ := (detailed x bounded).2 (x.numbers.coarse x.basic).lg rfl
    (Numbers.largeRank_coarse x.basic bounded.ceil (le_max_right ..) large)
  rw [mul_right_comm, mul_comm _ √x.n] at factor
  have root : 0 < √x.n := sqrt_pos.2 (mod_cast x.rank.trans_lt' (by norm_num))
  refine decides.mono (le_max_left ..)
    (one_le_mul_of_one_le_of_one_le (mod_cast x.basic.one_le_n) (one_le_pow₀ (one_le_log (mod_cast x.rank))))
    fun L d pos far => lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ pos.le) far
  exact (le_of_mul_le_mul_left factor root).trans (mul_le_mul_of_nonneg_right (mod_cast le_max_left ..)
    (zero_le_one.trans (Numbers.one_le_factor x.basic (Numbers.one_le_add x.basic _))))

public theorem theorem_1_2_sharper : Theorem_1_2_sharper := fun c _ => by
  obtain ⟨s, C, main⟩ := thm_main ⌈c⌉₊ true
  obtain ⟨decides, time⟩ := (main c (Nat.le_ceil c)).oneNumber (Nat.le_ceil c)
  exact ⟨_, _, fun x bounded =>
    Parameters.decides_bySecond (Parameters.enough time bounded) (decides _ x.basic bounded)⟩

public theorem theorem_1_3_sharper : Theorem_1_3_sharper := fun c _ => by
  obtain ⟨s, C, easy⟩ := thm_easy ⌈c⌉₊ true
  obtain ⟨decides, time⟩ := (easy c (Nat.le_ceil c)).oneNumber (Nat.le_ceil c)
  exact ⟨_, _, fun x bounded => Parameters.decides_byFirst (Parameters.enough time bounded) (decides _ x.basic bounded)⟩

public theorem theorem_1_2_general : Theorem_1_2_general := by
  obtain ⟨s, C, main⟩ := general_main
  obtain ⟨decides, time⟩ := main.oneNumber
  exact ⟨_, _, fun x => Parameters.decides_bySecond (Parameters.enough time trivial) (decides _ x.basic)⟩

public theorem theorem_1_3_general : Theorem_1_3_general := by
  obtain ⟨s, C, easy⟩ := general_easy
  obtain ⟨decides, time⟩ := easy.oneNumber
  exact ⟨_, _, fun x => Parameters.decides_byFirst (Parameters.enough time trivial) (decides _ x.basic)⟩

public theorem choicesExist : ChoicesExist := exists_choices

public theorem theorem_6_3 : Theorem_6_3 := fun P test => by
  simpa only [Par.Good, adv_oracle, LWETest.advantage, RandomFunction.testAdvantage_test] using
    fine_real (O := P.oracle test) Par.Ok.estimateLaw_mem

public theorem theorem_7_15 : Theorem_7_15 := fun P test => by
  simpa only [Par.Good, adv_oracle, LWETest.advantage, RandomFunction.testAdvantage_test] using
    coarse_real (O := P.oracle test) Par.Ok.estimateLaw_mem

public theorem theorem_7_15_densest : Theorem_7_15_densest := fun multiplicative _ _ _ =>
  dense_real Par.Ok.estimateLaw_mem multiplicative

public theorem proposition_A_1_first : Proposition_A_1_first := by
  obtain ⟨s, machine⟩ := implements_fine
  refine ⟨(asker s).prog, 11 * (asker s).timeExponent, fun x lg kind rank => ?_⟩
  have enough := Parameters.enough_implementation (P := asker s) (kind.ok x.width rank)
  obtain ⟨decides, -, -, inPlace⟩ := machine _ x.basic lg kind rank
  exact Parameters.implementsFirst enough decides inPlace

public theorem proposition_A_1_second : Proposition_A_1_second := by
  obtain ⟨s, machine, dense⟩ := implements_coarse
  refine ⟨(asker s).prog, 11 * (asker s).timeExponent, fun x lg kind rank => ?_⟩
  have enough := Parameters.enough_implementation (P := asker s) (Par.Coarse.ok kind x.width rank)
  obtain ⟨decides, -, -, inPlace⟩ := machine _ x.basic lg kind rank
  exact Parameters.implementsSecond enough decides (dense · _ x.basic lg kind rank) inPlace

public theorem corollary_8_4_detailed : Corollary_8_4_detailed := fun c _ => by
  obtain ⟨s, s', C, both⟩ := cor_spp ⌈c⌉₊
  obtain ⟨easy, smoothing⟩ := both c (Nat.le_ceil c)
  obtain ⟨⟨first, time⟩, second, time'⟩ := smoothing.oneNumber easy (Nat.le_ceil c)
  refine ⟨_, (asker s').prog, _, fun x bounded => and_assoc.1 ⟨Parameters.decides_byFirst
    (Parameters.enough time bounded) (first _ x.basic bounded), fun basis d independent pos =>
      ⟨fun steps late => ?_, fun ε lower upper test good => ?_⟩⟩⟩
  · exact ((smoothing _ x.basic bounded).1 basis d independent pos).1 steps
      (Parameters.enough time' bounded _ steps late)
  have runs := second _ x.basic bounded ε lower upper (.ofTest test)
    (good.trans_eq (RandomFunction.testAdvantage_eq ..)) (basis, d)
  refine ⟨fun small => ?_, fun large => ?_⟩
  · refine Parameters.answers (Parameters.enough time' bounded) (runs (.inl ⟨independent, pos, small⟩)) fun μ wins => ?_
    refine wins.trans (PMF.pr_mono _ ?_)
    rintro _ ⟨b, rfl, answer⟩
    exact congrArg some (answer.1 ⟨independent, pos, small⟩)
  · refine Parameters.answers (Parameters.enough time' bounded) (runs (.inr ⟨independent, pos, large⟩)) fun μ wins => ?_
    refine wins.trans (PMF.pr_mono _ ?_)
    rintro _ ⟨b, rfl, answer⟩
    exact congrArg some (answer.2 ⟨independent, pos, large⟩)

public theorem corollary_8_4 : Corollary_8_4 := fun c _ =>
  have ⟨s, C, decides⟩ := told_spp ⌈c⌉₊
  ⟨s.oalg, C, fun x bounded ε lower upper =>
    Parameters.decides_told ((decides _ x.basic bounded.ceil).1 ε lower upper)⟩

/-- Not vacuous: for every `k` and all large `n` there are numbers that meet all hypotheses, and a test with advantage
at least `1/p`. For instances, moduli and adversaries see `End.exists_no`, `End.moduliExist`, `adversariesExist`. -/
public theorem exists_parameters (k : ℕ) (positive : 1 ≤ k) : ∀ᶠ n in atTop, ∃ x : Parameters, x.n = n ∧ x.k = k ∧
    x.Bounded 3 ∧ (∃ lg, (x.par lg).Fine ∧ (x.par lg).LargeRank) ∧ (∃ lg, (x.par lg).Coarse ∧ (x.par lg).LargeRank) ∧
    ∃ test, x.Distinguishes test := by
  refine (testsExist k positive).mono fun n ⟨y, h, rank, levels, bounded, fine, coarse, test⟩ => ?_
  let x : Parameters := ⟨y.n, y.q, y.k, y.m, y.p, y.a, h.n, y.two_le_q, ⟨h.k, h.m, h.p⟩, ⟨h.pos, h.lt⟩, h.modulus⟩
  exact ⟨x, rank, levels, bounded, ⟨(y.fine h).lg, rfl, fine⟩, ⟨(y.coarse h).lg, rfl, coarse⟩,
    test.elim fun 𝒪 good => ⟨𝒪.test, good.trans_eq (𝒪.testAdvantage_test ..).symm⟩⟩

/-- An algorithm without oracle runs with the test that has no queries. -/
private theorem solvesGapSVP {P : PolyOracleProgram} {n : ℕ} {γ : ℝ} {test : Empty → PMF Bool}
    (h : SolvesAlone P n γ) : SolvesGapSVP P n γ test := fun basis d independent pos =>
  have runs := h (basis, d) independent pos
  have empty (l : List Empty) : l = [] := l.casesOn rfl nofun
  ⟨runs.halts, ⟨nofun⟩, fun κ input given K _ => by simpa [empty] using runs.calls κ input given K nofun,
    fun κ input given K _ => runs.output κ input given K nofun⟩

private theorem encryptionFrom {c : ℝ} {k : ℕ → ℕ} {factor : ℕ → ℝ} {T : Texts} {C n₀ : ℕ} (correct : Correct k)
    (secure : ∀ V t r (A : Adversary k), A.RunBy V t r →
      ∃ P : PolyOracleProgram, A.Yields V t r P T ⌈c⌉₊ n₀ fun n => C * factor n)
    (box : ∃ P, SecureBox T P n₀ k c fun n => C * factor n) : EncryptionFromGapSVP c k factor := by
  obtain ⟨reduction, quick, reduces⟩ := box
  refine ⟨correct.1, C, fun adversary => ?_, reduction, fun n basis d => quick n (basis, d),
    (eventually_ge_atTop n₀).mono fun n large adversary wins basis d =>
      (reduces n large).2 (.ofTest adversary) (by simpa only [RandomFunction.ofTest, PMF.map_comp,
        show (· == some true) ∘ some = id from funext (by decide), PMF.map_id] using! wins) (basis, d)⟩
  rintro ⟨V, t, r, efficient⟩
  obtain ⟨P, yields⟩ := secure V t r adversary efficient
  obtain ⟨halts, solves⟩ := yields c rfl
  exact ⟨P, fun n basis d => halts n (basis, d),
    (eventually_ge_atTop n₀).mono fun n large wins => solvesGapSVP ((solves n large).2 wins)⟩

public theorem corollary_1_4a : Corollary_1_4a := fun c _ k positive => by
  refine encryptionFrom (T := mainText false) (C := cFixed ⌈c⌉₊ k) (n₀ := encStart ⌈c⌉₊ k) (wrong_le positive).1
    (fun V t r A runs => ?_) ?_
  · obtain ⟨s, yields⟩ := cor_enc_fixed ⌈c⌉₊ k positive runs
    exact ⟨s.oalg, by simpa only [mul_assoc] using yields⟩
  · obtain ⟨s, box⟩ := table_fixed ⌈c⌉₊ k positive
    exact ⟨s.oalg, by simpa only [TableFixed, mul_assoc] using box c rfl⟩

public theorem corollary_1_4b : Corollary_1_4b := fun c _ c₀ positive => by
  refine ⟨growing_isTheta positive, encryptionFrom (k := growing c₀) (T := mainText false) (C := cGrowing ⌈c⌉₊ c₀)
    (n₀ := encStart ⌈c⌉₊ c₀) (wrong_le positive).2 (fun V t r A runs => ?_) ?_⟩
  · obtain ⟨s, yields⟩ := cor_enc_growing ⌈c⌉₊ c₀ positive false runs
    exact ⟨s.oalg, by simpa only [mul_assoc, Bool.cond_false] using yields⟩
  · obtain ⟨s, box⟩ := table_growing ⌈c⌉₊ c₀ positive false
    exact ⟨s.oalg, by simpa only [TableGrowing, mul_assoc, Bool.cond_false] using box c rfl⟩

public theorem corollary_1_4b_sharper : Corollary_1_4b_sharper := fun c _ c₀ positive => by
  refine encryptionFrom (k := growing c₀) (T := mainText true) (C := cGrowing ⌈c⌉₊ c₀) (n₀ := encStart ⌈c⌉₊ c₀)
    (wrong_le positive).2 (fun V t r A runs => ?_) ?_
  · obtain ⟨s, yields⟩ := cor_enc_growing ⌈c⌉₊ c₀ positive true runs
    exact ⟨s.oalg, by simpa only [mul_assoc, Bool.cond_true] using yields⟩
  · obtain ⟨s, box⟩ := table_growing ⌈c⌉₊ c₀ positive true
    exact ⟨s.oalg, by simpa only [TableGrowing, mul_assoc, Bool.cond_true] using box c rfl⟩

public theorem corollary_8_3 : Corollary_8_3 := fun c pos c' _ c₀ positive => by
  refine ⟨Moduli.const ⌈c⌉₊ ⌈c'⌉₊ c₀, fun q m _ b ⟨U, s, computed⟩ fits => ?_⟩
  obtain ⟨P, halts, solves⟩ := cor_moduli _ _ c₀ positive (a' := c') pos rfl rfl computed
  refine ⟨P.oalg, fun n basis d => halts n (basis, d), ?_⟩
  filter_upwards [fits, eventually_ge_atTop (Moduli.start ⌈c⌉₊ ⌈c'⌉₊ c₀)] with n ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ large
  exact fun test good basis d => (solves n large ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩).2 (.ofTest test)
    (good.trans_eq (RandomFunction.testAdvantage_eq ..)) (basis, d)

public theorem abstract_polynomialModuli : Abstract_polynomialModuli := fun c δ c₀ pos hδ large => by
  have positive : 1 ≤ c₀ := Nat.cast_pos.1 ((div_pos (by linarith) hδ).trans large)
  refine ⟨dim_isTheta positive, fun c' nonneg q m _ b computed fits => ?_⟩
  obtain ⟨C, hard⟩ := corollary_8_3 c pos c' nonneg c₀ positive
  obtain ⟨P, halts, solves⟩ := hard q m b computed fits
  refine ⟨P, halts, ?_⟩
  filter_upwards [solves, moduli_factor_le C pos hδ large] with n solves le test advantage basis d independent pos
  exact (solves test advantage basis d independent pos).imp fun _ => (GapAnswered.mono (y := (basis, d)) · le pos)

end QL.P04

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.GateSets.Extend
public import QLStatement.P02.Lemmas.Coins
import QL.Lattice.Smoothing.Closure
import QL.Quantum.Built.Tables
import QL.P02.PartOne.End
import QL.P02.PartOne.ModuleEnd
import QL.P02.Inner.Coins
import QL.P02.Sis.Trial
import QL.P02.CoinsTime.ModuleText
public import QL.P02.PartThree.Inner.Step
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Bounds

/-! # Paper 2: the hypotheses on decoders, distinguishers and trials can be met -/

public section

/-! ## Theorem 10.2, Proposition 22.2 and the remark after Problem 23.2 -/

namespace QL.P02.End

open Common Filter Matrix Real

/-- `ℤ^n` is a module lattice as in `Modules`, `ModulesOfLowerRank` and `SmallRanks`. -/
theorem isModule_one (N n : ℕ) : HasIndependentColumns (1 : RatMatrix n n) ∧ IsModuleLattice N (1 : RatMatrix n n) := by
  refine ⟨linearIndependent_cols_iff_isUnit.2 isUnit_one, fun j => ?_⟩
  have integral (i) : ∃ z : ℤ, xMatrix N n i j = z := by
    simp only [xMatrix, of_apply]
    split_ifs
    exacts [⟨-1, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩]
  choose z hz using integral
  refine Euclid.mem_spannedLattice.2 ⟨z, ?_⟩
  ext i
  simp [one_apply, hz, mulVec, dotProduct, apply_ite]

/-- The hypotheses of `ShortFromCircuit`, for every basis of rank at least `16`. -/
theorem exists_decoding_circuit {G : Type} [Gates G] [Gates.Matrices G] [Enc G]
    (ι : Gates.Inclusion Crypto.Gate G) {d : ℕ} {B : List (QVec d)} (h : Indep B) (rank : 16 ≤ B.length) :
    ∃ (s : ℚ) (l : ℕ) (C : Common.QuantumCircuit G),
      C.WellFormed ∧ Decodes (rowsOf B)ᵀ s l (Form.given (C := C)).orc := by
  obtain ⟨s, l, f, decodes⟩ := exists_decodes h (by omega)
  have := ι.tabular
  obtain ⟨C, wf, law⟩ := Common.QuantumCircuit.exists_orc G f
  exact ⟨s, l, C, wf, (show (Form.given (C := C)).orc = _ from law) ▸ decodes⟩

/-- The logarithm in the bound on `ε` in Proposition 22.2 is positive. -/
private theorem log_pos_of_mem {m α δ : ℝ} (hm : 1 ≤ m) (hα : 0 < α ∧ α < 1) (hδ : 0 < δ ∧ δ ≤ 1) :
    0 < log (√2 * (2 * √(log (4 * m / (δ * α)))) / α) := by
  logs [4 ≤ 4 * m / (δ * α), 1 ≤ log (4 * m / (δ * α))]

/-- The hypotheses of `ShortOrOrthogonal` (a), for every basis and every `ϱ` in dimension `n ≥ 16`. -/
theorem exists_shortNumbers {𝒢 : GateSet} (std : 𝒢.Standard) {n r : ℕ} (hn : 16 ≤ n) {B : RatMatrix n r}
    (basis : HasIndependentColumns B) (rank : 1 ≤ r ∧ r ≤ n) {ϱ : ℚ} (pos : 0 < ϱ) :
    ∃ (I : Lwe) (ε : ℚ) (C : Common.QuantumCircuit 𝒢.Gate),
      ShortNumbers I n r B ε (1 / 2) ϱ ∧ C.WellFormed ∧ I.Distinguishes (Form.given (C := C)).test := by
  obtain ⟨I, C, tests, h, ⟨wf, given⟩, -⟩ := exists_given std hn
  have m_pos : (1 : ℝ) ≤ I.m := mod_cast h.m_pos
  have := log_pos_of_mem m_pos (α := I.α) (δ := I.δ) (mod_cast h.α_mem) (mod_cast h.δ_mem)
  obtain ⟨ε, ε_pos, ε_lt⟩ := exists_rat_btwn (show 0 < 3 / 8 * (I.δ : ℝ) /
    (2 * 10 ^ 5 * n ^ 3 * I.m * log (√2 * (2 * √(log (4 * I.m / (I.δ * I.α)))) / I.α)) by positivity)
  exact ⟨I, ε, C, ⟨h.two_le, h.m_pos, h.q_ge, h.α_mem, h.δ_mem, h.rate, ⟨mod_cast ε_pos, ε_lt.le⟩, by norm_num,
    ⟨rank.1, rank.2.trans h.le_k⟩, basis, pos⟩, wf, by simpa only [tests, Bool.cond_false] using given⟩

/-- The hypotheses of `ShortOrOrthogonal` (b), for every constant and all large `n`: the lattice is `ℤ`, far below its
smoothing parameter. -/
theorem eventually_rough (G : Type) [Gates G] (c : ℕ) : ∀ᶠ n in atTop, ∃ (I : Lwe) (B : RatMatrix n 1) (ε ϱ : ℚ)
    (C : Common.QuantumCircuit G), ShortNumbers I n 1 B ε (1 / 2) ϱ ∧ C.WellFormed ∧ Rough c I B ε ϱ C := by
  have slow : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x ≤ 8 * n → c * log (x * (2 * 10 ^ 7 * n ^ 3)) ≤ n := by asymp
  filter_upwards [slow, eventually_ge_atTop (2 * 10 ^ 8)] with n slow large
  have : NeZero n := ⟨by omega⟩
  have : NeZero (4 * n) := ⟨by omega⟩
  let B : RatMatrix n 1 := .of fun i _ => if i = 0 then 1 else 0
  have unit (j : Fin 1) : ‖toSpace (B.col j)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, sqrt_eq_one]
    simp [toSpace, B, apply_ite]
  have basis : HasIndependentColumns B := linearIndependent_unique_iff.2 fun zero => by simpa [B] using congrFun zero 0
  have pos := log_pos_of_mem (m := 1) (α := 1 / 2) (δ := 1) le_rfl (by norm_num) (by norm_num)
  have bound : log (√2 * (2 * √(log (4 * 1 / (1 * (1 / 2))))) / (1 / 2)) ≤ 24 := by interval
  have tiny : ((1 / (2 * 10 ^ 7 * n ^ 3) : ℚ) : ℝ) ≤ 1 / 12 := by logs
  refine ⟨⟨false, n, 1, 4 * n, 0, 1 / 2, 1⟩, B, 1 / (2 * 10 ^ 7 * n ^ 3), 1 / (4 * n), ⟨n, 0, 0, []⟩,
    ⟨by omega, le_rfl, by dsimp only; omega, by norm_num, by norm_num, ?_, ⟨by positivity, ?_⟩, by norm_num,
      ⟨le_rfl, by dsimp only; omega⟩, basis, by positivity⟩, ⟨nofun, .nil⟩, by simp, ?_, ?_⟩
  · logs
  · push_cast
    logs
  · have short : Euclid.maxGramSchmidtNorm (fun j => toSpace (B.col j)) ≤ 1 :=
      Euclid.maxGramSchmidtNorm_le_of_norm_le zero_le_one fun j => (unit j).le
    have base := Euclid.maxGramSchmidtNorm_nonneg fun j => toSpace (B.col j)
    generalize Euclid.maxGramSchmidtNorm (fun j => toSpace (B.col j)) = g at short base ⊢
    have digits : logb 2 (4 + g / (1 / (4 * n))) ∈ Set.Icc (1 : ℝ) (8 * n) := ⟨by logs, by logs⟩
    push_cast
    rw [div_div_eq_mul_div (logb _ _), div_one]
    exact slow _ digits.1 digits.2
  · have line : latticeOf B = Submodule.span ℤ {toSpace (B.col 0)} := congrArg _ (Set.range_unique)
    have small : (0 : ℝ) < ((1 / (2 * 10 ^ 7 * n ^ 3) : ℚ) : ℝ) := by positivity
    rw [line, Euclid.isSmooth_line small (by linarith) (by positivity) (norm_ne_zero_iff.1 (by simp [unit])), unit,
      mul_one, not_le]
    exact lt_of_lt_of_le (by logs) (one_le_etaZ small tiny)

end QL.P02.End

/-! ## The propositions on trials -/

namespace QL.P02

open Common End Real MeasureTheory

/-- Every basis belongs to a pair on which trials are run. -/
theorem exists_trialPair {n : ℕ} {B : List (QVec n)} (ne : B ≠ []) (indep : Indep B) (b : ℚ) : ∃ s, TrialPair b B s :=
  (exists_rat_gt _).imp fun _ lt => ⟨ne, indep, lt.le⟩

/-- The hypotheses of `isStrong_strial`, `SisCoins` (for `δ' = 1`), `isStrong_utrial`, `UnitCoins` (for
`δ' = 1/(2 m ⌊β⌋)`), `IsCombining.ctrial` and `CombiningCoins`, in every dimension, with `β = √m` and
`q ≥ C β √(n lg n)`. -/
theorem exists_sisTrial {n C : ℕ} (hn : 2 ≤ n) (hC : 3 ≤ C) :
    ∃ (m q : ℕ) (_ : NeZero m) (_ : NeZero q) (b : ℚ) (𝒪 : SisOrc n m q),
    Drawable n b q ∧ C * √m * √(n * logb 2 n) ≤ q ∧ b ≤ 2 * √m * √n ∧ 𝒪.success (SIS n m q √m) (uniformLaw _) = 1 ∧
    (∀ δ' : ℚ, 0 < δ' → δ' ≤ 1 → ∃ ε η : ℚ, Params n m √m ε δ' b (3 / 2) η) ∧
    let δ₀ : ℚ := 1 / (2 * m * ⌊√m⌋)
    0 < δ₀ ∧ δ₀ ≤ 1 ∧ (∃ K : Input n (fun _ : Fin m => q) → _, CombiningLaw 1 √m q 1 δ₀ K) ∧
      ∃ l 𝒪', GivesCombining (n := n) (q := fun _ : Fin m => q) 1 √m q 1 δ₀ l 𝒪' := by
  obtain ⟨m, k, pos, few, large⟩ := exists_numbers C n
  have : NeZero m := ⟨by omega⟩
  have numbers : RootNumbers C n m (2 ^ k) m 1 := ⟨hn, pos, pos, one_pos, le_rfl, large⟩
  obtain ⟨𝒪, solves⟩ : ∃ 𝒪 : SisOrc n m (2 ^ k), 𝒪.success (SIS n m (2 ^ k) √m) (uniformLaw _) = 1 :=
    exists_sisOracle few (fun z _ small => by simpa using sqrt_sum_sq_le small) _
  have root : 1 ≤ √m := one_le_sqrt.2 (mod_cast pos)
  have floor : (1 : ℚ) ≤ ⌊√m⌋ := mod_cast Int.le_floor.2 (mod_cast root)
  have many : (1 : ℚ) ≤ m := mod_cast pos
  have law : CombiningLaw 1 √m (2 ^ k : ℕ) 1 (1 / (2 * m * ⌊√m⌋) : ℚ) _ :=
    ⟨_, inferInstance, _, _, _, by simpa using isCombining_unitKernel root one_pos solves.ge, rfl⟩
  exact ⟨m, 2 ^ k, this, inferInstance, _, 𝒪, numbers.klein hC, large,
    numbers.root_le.trans (by gcongr; norm_num), solves,
    fun δ' pos le => ⟨_, _, numbers.params pos le (e := 20) le_rfl⟩, by positivity,
    (div_le_one (by positivity)).2 (by nlinarith), ⟨_, law⟩, law.exists_gives⟩

/-- The hypotheses of `Modules` (Theorem 10.2) on the numbers and the oracle, for every constant and `δ = 1`. -/
theorem exists_modulesInput (C : ℕ) {a d : ℕ} (hC : 1 ≤ C) (hn : 2 ≤ 2 ^ a * d) : let n := 2 ^ a * d
    ∃ (m k : ℕ) (𝒪 : MsisOrc (2 ^ a) d m (2 ^ k)), let q : ℕ := 2 ^ k; let bsq : ℕ := m * 2 ^ a
      k ≠ 0 ∧ 1 ≤ m ∧ IsPrimePow q ∧ 1 ≤ bsq ∧ C * √bsq * √(n * logb 2 n) ≤ q ∧
        𝒪.success (ModuleSIS (2 ^ a) d m q √bsq) (uniformLaw _) = 1 := by
  intro n
  obtain ⟨m, k, pos, few, large⟩ := exists_numbers (C * 2 ^ a) n
  have wide : C * √(m * 2 ^ a : ℕ) * √(n * logb 2 n) ≤ (2 ^ k : ℕ) := by logs
  have power : k ≠ 0 := fun zero => wide.not_gt (by logs [zero, show 2 ≤ n from hn])
  obtain ⟨𝒪, solves⟩ := exists_msisOracle (N := 2 ^ a) (d := d)
    (few.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right m (Nat.two_pow_pos a)))) (uniformLaw _)
  exact ⟨m, k, 𝒪, power, pos, Nat.prime_two.isPrimePow.pow power, Nat.mul_pos pos (Nat.two_pow_pos a), wide, solves⟩

/-- The hypotheses of `MsisNumbers.isStrong` and `ModuleCoins`, for all `N = 2^a` and `d`, with `β = √(m N)`, a power
of two `q` and the lattice `ℤ^n`. -/
theorem exists_moduleTrial {a d : ℕ} (hn : 2 ≤ 2 ^ a * d) : let n := 2 ^ a * d
    ∃ (m q : ℕ) (_ : NeZero q) (ε b η : ℚ) (𝒪 : MsisOrc (2 ^ a) d m q) (B : List (QVec n)) (s : ℚ),
      MsisNumbers a d m 2 q √(m * 2 ^ a : ℕ) 1 ε b (3 / 2) η ∧ Drawable n b q ∧
      𝒪.success (ModuleSIS (2 ^ a) d m q √(m * 2 ^ a : ℕ)) (uniformLaw _) = 1 ∧ TrialPair b B s ∧
      IsMod (xMatrix (2 ^ a) n) (latL B) := by
  intro n
  obtain ⟨m, k, 𝒪, power, pos, primePow, size, wide, solves⟩ := exists_modulesInput cMod (by decide) hn
  have numbers : ModNumbers a d m (2 ^ k) (m * 2 ^ a) 1 := ⟨⟨hn, pos, size, one_pos, le_rfl, wide⟩, primePow⟩
  obtain ⟨basis, module⟩ := End.isModule_one (2 ^ a) n
  obtain ⟨s, pair⟩ :=
    exists_trialPair (B := cols (1 : RatMatrix n n)) (List.ne_nil_of_length_pos (by simp [cols]; omega))
    (indep_cols.2 basis) (rootApx (m * 2 ^ a * n))
  exact ⟨m, 2 ^ k, inferInstance, _, _, _, 𝒪, _, s,
    by simpa only [primeOf_pow Nat.prime_two power.bot_lt, Rat.cast_one] using numbers.numbers,
    numbers.klein (by decide), solves, by simpa [n] using pair, isMod_two_pow module⟩

/-- A standard Gaussian point is conditionally Gaussian along every lattice, on the whole space. -/
theorem condGaussOn_gaussianMeasure {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (N : Submodule ℤ V) : CondGaussOn (gaussianMeasure V 1) id .univ N :=
  ⟨volume, fun y _ => map_add_right_eq_self _ y, by simp [gaussMeasure_eq_withDensity one_pos]⟩

end QL.P02

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Sivp.FromSis
import QL.Analysis.Asymp.Tactic.Rules
public import QL.P03.Ranks.Text
import QL.Analysis.Asymp.Limits
import QL.Prob.Test.Solvers
import QL.Lattice.Lwe.SIS
import QL.P03.Sivp.FromSvp
import QL.Num.Logs.Basic

/-! # Paper 3, Part 2: the hypotheses of the end theorems can be satisfied

A table of solutions of SIS succeeds with probability `2/3`, and Corollary 18.10 (a) makes a distinguisher for LWE
of it. -/

public section

namespace QL.P03

open QL.Common Real Filter

variable {k m q n σ : ℕ} {ξ β C K : ℝ} {α : ℚ} {a : LweArgs} (G : Type) [Gates G] [Gates.Matrices G]
  [Gates.Lawful G] [Enc G] [Gates.Kitted G]

/-! ## Circuits -/

private theorem total_SIS [NeZero q] (many : q ^ k < 2 ^ m) (hβ : √m ≤ β) : (SIS k m q β).Total := fun A _ => by
  obtain ⟨z, small, relation⟩ := SISIn.exists_sol (b := 1) many A
  refine ⟨z, SIS.sol_iff.2 ⟨le_trans (sqrt_le_sqrt ?_) hβ, relation⟩⟩
  refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans_eq (by simp)
  rw [sq_le_one_iff_abs_le_one]
  exact_mod_cast small j

theorem exists_solvesSIS_total (hk : 1 ≤ k) (hq : 2 ≤ q) (many : q ^ k < 2 ^ m) (hβ : √m ≤ β)
    (le_α : 1 / (5 * β) ≤ α) (α_le : α ≤ 1 / (4 * β)) : ∃ V : QuantumCircuit G, SolvesSIS k m q β α (2 / 3) V := by
  have : NeZero q := ⟨by omega⟩
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun eq => by simp [eq, NeZero.ne q] at many
  have one_le : 1 ≤ β := (one_le_sqrt.2 (mod_cast hm)).trans hβ
  obtain ⟨V, -, wf, solves⟩ :=
    exists_solvesUpTo G (total_SIS many hβ) (Finset.univ.sup fun x : Matrix (Fin k) (Fin m) (ZMod q) => bitSize x)
  refine ⟨V, hk, hm, hq, one_le, by norm_num, by norm_num, le_α, α_le, wf, ‹_›, ?_⟩
  push_cast
  exact RandomFunction.Solves.le_success
    (h := fun x hx => solves x hx (Finset.le_sup (f := bitSize) (Finset.mem_univ x)))
    (hν := fun _ _ => trivial)

variable {G} in
theorem SolvesSIS.exists_broken {δ} {V : QuantumCircuit G} (h : SolvesSIS k m q β α δ V) :
    ∃ V : QuantumCircuit G, (sisArgs cSis k m q α δ).Broken V :=
  have ⟨_, _, _, _, _, H⟩ := exists_distinguisherFromSIS G
  ⟨_, (H _ _ _ _ _ _ _ h).2.1⟩

/-! ## Numbers -/

/-- Parameters that lie in all ranges; `σ` is the constant before the square root. -/
structure Ample (a : LweArgs) (C : ℝ) (n σ : ℕ) : Prop where
  valid : a.Valid
  dim : n + σ * n ≤ (a.k : ℝ)
  rate : C * n ^ 4 * (n * a.m / a.δ) ≤ a.α * a.q

namespace Ample

private theorem le_bigQ (hC : 1 ≤ C) (hn : 2 ≤ n) : C * n * √(a.ell n) ≤ a.bigQ C n := by
  logs [LweArgs.bigQ, 1 / 2 ≤ log n]

variable (h : Ample a C n σ) (hC : 1 ≤ C) (hn : 2 ≤ n)
include h

private theorem add_sqrt_le : n + σ * √n ≤ a.k := by
  grw [sqrt_natCast_le n]
  exact h.dim

private theorem rank_le (hξ : 1 ≤ ξ) {x l : ℝ} (hx : 1 < x) (hl : logb 2 x ≤ l) :
    n ≤ ξ * (a.k * l / logb 2 x - σ * √n) := by
  have le_div : a.k ≤ a.k * l / logb 2 x := (le_div_iff₀ (logb_pos one_lt_two hx)).2 (by gcongr)
  nlinarith [n.cast_nonneg (α := ℝ), h.add_sqrt_le]

include hC hn

private theorem one_lt_div : 1 < C * n * √(a.ell n) / a.α := by
  have ell_pos := h.valid.ell_pos hn
  logs [h.valid.log_two_le_ell hn, h.valid.α_mem.1, h.valid.α_mem.2, 0.5 ≤ a.ell n]

private theorem mul_bigQ_le : n * a.bigQ C n ≤ a.α * a.q := by
  obtain ⟨-, one_le_m, -, -, -, δ_pos, δ_le⟩ := h.valid
  have ell_le : a.ell n ≤ n * a.m / a.δ := log_le_self (by positivity)
  exact le_trans (by logs [LweArgs.bigQ, h.valid.log_two_le_ell hn, 1 / 2 ≤ log n]) h.rate

private theorem div_le_div : C * n * √(a.ell n) / a.α ≤ a.bigQ C n / a.α :=
  div_le_div_of_nonneg_right (le_bigQ hC hn) h.valid.α_mem.1.le

private theorem inRange' (hξ : 1 ≤ ξ) : n < a.q ∧ a.InRange' ξ C n σ := by
  have one_lt : 1 < a.bigQ C n / a.α := (h.one_lt_div hC hn).trans_le (h.div_le_div hC hn)
  have le : a.bigQ C n / a.α ≤ a.q / n := by logs [h.mul_bigQ_le hC hn, h.valid.α_mem.1, h.valid.one_le_bigQ hn hC]
  exact ⟨by logs [one_lt.trans_le le], h.valid, hn, h.mul_bigQ_le hC hn, h.rank_le hξ one_lt (by logs)⟩

private theorem bigQ_le : a.bigQ C n ≤ a.α * a.q := by
  have nonneg : 0 ≤ a.bigQ C n := le_trans (by positivity) (le_bigQ hC hn)
  exact (le_mul_of_one_le_left nonneg (mod_cast one_le_two.trans hn)).trans (h.mul_bigQ_le hC hn)

variable {l : ℕ} (hq : a.q = 2 ^ l)
include hq

private theorem logb_le : logb 2 (a.bigQ C n / a.α) ≤ l := by
  logs [h.bigQ_le hC hn, h.valid.α_mem.1, h.valid.one_le_bigQ hn hC]

private theorem inRange (hξ : 1 ≤ ξ) : a.InRange ξ C n σ :=
  ⟨h.valid, hn, l, hq, h.bigQ_le hC hn,
    h.rank_le hξ ((h.one_lt_div hC hn).trans_le (h.div_le_div hC hn)) (h.logb_le hC hn hq)⟩

private theorem mul_logb_le : n * logb 2 (C * n * √(a.ell n) / a.α) ≤ a.k * l := by
  have one_lt := h.one_lt_div hC hn
  refine mul_le_mul ?_ ?_ (logb_nonneg one_lt_two one_lt.le) (Nat.cast_nonneg _)
  · exact le_trans (le_add_of_nonneg_right (by positivity)) h.dim
  · exact (logb_le_logb_of_le one_lt_two (one_pos.trans one_lt) (h.div_le_div hC hn)).trans (h.logb_le hC hn hq)

end Ample

/-- `m = k ⌈lg q⌉ + 1`, `β = m`, `α = 1/(4 m)`. -/
private theorem eventually_sis (hC : 1 ≤ C) (hn : 2 ≤ n) : ∀ᶠ q : ℕ in atTop, ∃ k m β α δ, ∃ V : QuantumCircuit G,
    SolvesSIS k m q β α δ V ∧ Ample (sisArgs cSis k m q α δ) C n σ := by
  obtain ⟨k, dim⟩ := exists_nat_ge (n + σ * n : ℝ)
  have k_pos : 1 ≤ k := by logs
  have growth : ∀ᶠ l : ℕ in atTop, (60 * C * n ^ 5 * (k + 1) ^ 2 * l ^ 2 : ℝ) ≤ 2 ^ l := by asymp
  filter_upwards [Nat.tendsto_clog.eventually growth, eventually_ge_atTop 2] with q large hq
  have q_le : q ≤ 2 ^ Nat.clog 2 q := Nat.le_pow_clog one_lt_two q
  have le_q : (2 : ℝ) ^ Nat.clog 2 q ≤ 2 * q := mod_cast (Nat.pow_clog_lt_mul one_lt_two (by omega)).le
  have l_pos : 0 < Nat.clog 2 q := Nat.clog_pos one_lt_two hq
  generalize Nat.clog 2 q = l at *
  obtain ⟨m, hm⟩ : ∃ m, m = k * l + 1 := ⟨_, rfl⟩
  have m_pos : 1 ≤ m := by omega
  have m_le : (m : ℝ) ≤ (k + 1) * l := mod_cast (by nlinarith)
  have many : q ^ k < 2 ^ m := by logs
  obtain ⟨V, solves⟩ := exists_solvesSIS_total G (α := 1 / (4 * m)) k_pos hq many (sqrt_natCast_le m) (by logs)
    (by simp)
  refine ⟨k, m, m, _, _, V, solves, ⟨k_pos, m_pos, hq, solves.pos, by logs [sisArgs], ?_, ?_⟩, dim, ?_⟩
  · norm_num [sisArgs, cSis]
  · norm_num [sisArgs, cSis]
  · simp only [sisArgs, cSis]
    logs

/-- `N = 2 k`, `q = 2^(4 k)`, `α = 2^(-3 k)`. -/
theorem invertRange_pow (hk : 128 ≤ k) (large : 2048 * (k : ℝ) ^ 2 ≤ 2 ^ k) :
    InvertRange (2 ^ 8) (2 * k) k (2 ^ (4 * k)) ⌈logb 2 (2 ^ 8 * (2 * k : ℕ) / (2⁻¹ ^ (3 * k) : ℚ))⌉₊
      (2⁻¹ ^ (3 * k) : ℚ) (2 ^ (0 : ℝ)) (1 / 4) := by
  have root : ((2 ^ (4 * k) : ℕ) : ℝ) ^ (k / (2 * k : ℕ) : ℝ) = (2 ^ k) ^ 2 := by logs
  have log_le : log ((2 * k : ℕ) / (1 / 4)) ≤ (2 * k : ℕ) / (1 / 4) := log_le_self (by positivity)
  refine ⟨by logs, ⟨by omega, by logs⟩, ⟨Nat.le_self_pow (by omega) 2, root ▸ by logs, ?_⟩,
    ⟨by positivity, by simp, by norm_num⟩, ?_, Nat.le_ceil _⟩
  · rw [logb_cast_two_pow]
    logs
  · rw [root]
    logs [1 ≤ log ((2 * k : ℕ) / (1 / 4))]

private theorem exists_solver (hC : 1 ≤ C) : ∃ (a : LweArgs) (l : ℕ) (V : QuantumCircuit G),
    a.solver = true ∧ a.q = 2 ^ l ∧ Ample a C n σ ∧ a.Broken V := by
  have eventually : ∀ᶠ k : ℕ in atTop,
      n + σ * n ≤ (k : ℝ) ∧ 128 ≤ k ∧ 4 * C * n ^ 5 * (k : ℝ) ^ 2 ≤ 2 ^ k ∧ 2048 * (k : ℝ) ^ 2 ≤ 2 ^ k := by asymp
  obtain ⟨k, dim, hk, rate, large⟩ := eventually.exists
  obtain ⟨V, broken⟩ := (invertRange_pow hk large).exists_broken G le_rfl
  have α_lt : (2⁻¹ : ℚ) ^ (3 * k) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have k_pos : 1 ≤ k := by omega
  refine ⟨_, 4 * k, V, rfl, rfl, ⟨⟨k_pos, k_pos.trans (Nat.le_mul_of_pos_left _ two_pos),
    Nat.le_self_pow (by omega) 2, by positivity, α_lt, by norm_num, by norm_num⟩, dim, ?_⟩, broken⟩
  logs

private theorem exists_sis (hC : 1 ≤ C) (hn : 2 ≤ n) : ∃ l k m β α δ, ∃ V : QuantumCircuit G,
    SolvesSIS k m (2 ^ l) β α δ V ∧ Ample (sisArgs cSis k m (2 ^ l) α δ) C n σ :=
  ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (eventually_sis G hC hn)).exists

private theorem exists_ample (hC : 1 ≤ C) (hn : 2 ≤ n) (s : Bool) : ∃ (a : LweArgs) (l : ℕ) (V : QuantumCircuit G),
    a.solver = s ∧ a.q = 2 ^ l ∧ Ample a C n σ ∧ a.Broken V := by
  cases s
  · obtain ⟨l, _, _, _, _, _, _, solves, ample⟩ := exists_sis G hC hn
    obtain ⟨V, broken⟩ := solves.exists_broken
    exact ⟨_, l, V, rfl, rfl, ample, broken⟩
  · exact exists_solver G hC

/-! ## Sections 15, 16 and 18 -/

/-- Witness for Theorem B and Lemma 18.8, in every rank `n ≥ 2`, for solvers and for distinguishers. -/
theorem exists_inRange (hξ : 1 ≤ ξ) (hC : 1 ≤ C) (hn : 2 ≤ n) (s : Bool) :
    ∃ (a : LweArgs) (V : QuantumCircuit G), a.solver = s ∧ a.InRange ξ C n σ ∧ a.Broken V :=
  have ⟨a, _, V, kind, power, ample, broken⟩ := exists_ample G hC hn s
  ⟨a, V, kind, ample.inRange hC hn power hξ, broken⟩

/-- Witness: the hypotheses of Proposition 16.5 can be met. -/
theorem exists_minimaRange (hC : 1 ≤ C) (hn : 2 ≤ n) (s : Bool) : ∃ (a : LweArgs) (l : ℕ) (V : QuantumCircuit G),
    a.solver = s ∧ a.Valid ∧ a.q = 2 ^ l ∧ C * n * √(a.ell n) ≤ a.α * a.q ∧
      n * logb 2 (C * n * √(a.ell n) / a.α) ≤ a.k * l ∧ a.Broken V := by
  obtain ⟨a, l, V, kind, power, ample, broken⟩ := exists_ample G (σ := 0) hC hn s
  exact ⟨a, l, V, kind, ample.valid, power, (Ample.le_bigQ hC hn).trans (ample.bigQ_le hC hn),
    ample.mul_logb_le hC hn power, broken⟩

/-- Witness: the hypotheses of Theorem 16.3 can be met. -/
theorem exists_transferRange (hn : 2 ≤ n) : ∃ (a : LweArgs) (l : ℕ) (V : QuantumCircuit G),
    a.solver = false ∧ a.Valid ∧ a.q = 2 ^ l ∧ n < a.k * l ∧ a.Broken V := by
  obtain ⟨a, l, V, kind, power, ample, broken⟩ := exists_ample G (σ := 1) le_rfl hn false
  have modulus := ample.valid.two_le_q
  have dim : n + 1 * n ≤ a.k := mod_cast ample.dim
  have l_pos : 0 < l := Nat.pos_of_ne_zero fun eq => by simp [power, eq] at modulus
  exact ⟨a, l, V, kind, ample.valid, power, lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ l_pos), broken⟩

/-- Witness: every basis is part of an input of an algorithm as in Definition 15.2. -/
theorem exists_transfer_inst {g g' : ℝ} {A H : EReal} (hA : 0 ≤ A) (hH : 0 ≤ H) {B : RatMatrix n n}
    (hB : HasIndependentColumns B) :
    ∃ T, (Transfer g g' A H n).IsInstance (B, T) := by
  obtain ⟨T, hT⟩ := exists_nat_ge (max (maxGramSchmidtNorm fun j => toSpace (B.col j)) 1)
  obtain ⟨le_T, one_le⟩ := max_le_iff.1 hT
  have below {x : ℝ} (nonneg : 0 ≤ x) (le : x ≤ maxGramSchmidtNorm fun j => toSpace (B.col j)) :
      logb 2 x - logb 2 (T : ℚ) ≤ 0 := by
    rw [sub_nonpos, Rat.cast_natCast]
    obtain rfl | pos := nonneg.eq_or_lt
    · exact logb_zero.trans_le (logb_natCast_nonneg T)
    · exact logb_le_logb_of_le one_lt_two pos (le.trans le_T)
  refine ⟨T, hB, Nat.cast_pos.2 (Nat.one_le_cast.1 one_le), le_trans (EReal.coe_nonpos.2 ?_) hA,
    le_trans (EReal.coe_nonpos.2 ?_) hH⟩
  · refine Finset.sum_nonpos fun i _ => max_le (below (norm_nonneg _) ?_) le_rfl
    exact le_ciSup (f := fun i => ‖InnerProductSpace.gramSchmidt ℝ _ i‖) (Finite.bddAbove_range _) i
  · exact below (iSup_nonneg fun _ => norm_nonneg _) le_rfl

/-- Witness: the hypotheses of Remark 18.7, both claims, can be met for all large moduli. -/
theorem eventually_inRange' (hξ : 1 ≤ ξ) (hC : 1 ≤ C) (hn : 2 ≤ n) : ∀ᶠ q : ℕ in atTop,
    ∃ (a : LweArgs) (V : QuantumCircuit G), a.q = q ∧ a.solver = false ∧ n < a.q ∧ a.InRange' ξ C n σ ∧ a.Broken V := by
  filter_upwards [eventually_sis G (σ := σ) hC hn] with q ⟨_, _, _, _, _, _, solves, ample⟩
  obtain ⟨V, broken⟩ := solves.exists_broken
  obtain ⟨lt, range⟩ := ample.inRange' hC hn hξ
  exact ⟨_, V, rfl, rfl, lt, range, broken⟩

/-- Witness: the hypotheses of Corollary 18.10 (b) can be met. -/
theorem exists_sisRange {C₀ : ℕ} (hC₀ : 1 ≤ C₀) (hξ : 1 ≤ ξ) (hC : 1 ≤ C) (hn : 2 ≤ n) :
    ∃ k m q β α δ, ∃ V : QuantumCircuit G, SolvesSIS k m q β α δ V ∧ (sisArgs C₀ k m q α δ).InRange ξ C n σ := by
  obtain ⟨l, k, m, β, α, δ, V, solves, ⟨hk, hm, hq, α_pos, α_lt, -⟩, dim, rate⟩ :=
    exists_sis G (σ := σ) (one_le_mul_of_one_le_of_one_le hC (Nat.one_le_cast.2 hC₀)) hn
  have ⟨_, _, _, _, δ_pos, δ_le, _⟩ := solves
  have ample : Ample (sisArgs C₀ k m (2 ^ l) α δ) C n σ := by
    refine ⟨⟨hk, hm, hq, α_pos, α_lt, by simp only [sisArgs]; positivity, ?_⟩, dim, le_trans ?_ rate⟩
    · exact div_le_one_of_le₀ (δ_le.trans (mod_cast hC₀)) (Nat.cast_nonneg _)
    · simp only [sisArgs]
      logs [cSis]
  exact ⟨_, _, _, _, _, _, V, solves, ample.inRange hC hn rfl hξ⟩

/-! ## Section 20 -/

/-- `k = 2^j`, `q = 2^(2 i)`, `β = 2^i/4`, `α = 2^(-i)`. -/
private theorem exists_solvesSIS_pow {i j : ℕ} (le : j + 2 ≤ i) (samples : 2 ^ j * (2 * i) + 1 ≤ (2 ^ j) ^ 2) :
    ∃ V : QuantumCircuit G, SolvesSIS (2 ^ j) (2 ^ j * (2 * i) + 1) (2 ^ (2 * i)) (2 ^ i / 4) (2⁻¹ ^ i) (2 / 3) V := by
  refine exists_solvesSIS_total G Nat.one_le_two_pow (Nat.le_self_pow (by omega) 2) ?_ (by logs) (by logs) (by logs)
  rw [← pow_mul']
  exact Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)

/-- Witness for Theorem 20.1 (a): a distinguisher; the proof of `exists_inRanks` uses a solver. -/
theorem exists_inRanks_test (hK : 2 ≤ K) (c : ℕ) :
    ∃ (a : LweArgs) (n : ℕ) (V : QuantumCircuit G), a.solver = false ∧ a.InRanks K c n ∧ a.Broken V := by
  obtain ⟨j, two_le, small⟩ := exists_two_mul_lt_two_pow (c + 2)
  have one_le : 1 ≤ K := one_le_two.trans hK
  have four_le : 4 ≤ 2 ^ j := Nat.pow_le_pow_right two_pos two_le
  have samples : 2 ^ j * (2 * (c + 2) * j) + 1 ≤ (2 ^ j) ^ 2 := by nlinarith
  obtain ⟨V, solves⟩ := exists_solvesSIS_pow G (i := (c + 2) * j) (by nlinarith) (mul_assoc 2 _ j ▸ samples)
  rw [← mul_assoc 2] at solves
  obtain ⟨W, broken⟩ := solves.exists_broken
  have sq_le : (((2 ^ j) ^ 2 : ℕ) : ℝ) ≤ (2 ^ j : ℕ) ^ K := by logs
  have success : ((2 ^ j : ℕ) : ℝ) ^ (-K) ≤ (2 / 3 / cSis : ℚ) := by logs [cSis]
  refine ⟨_, 4 * 2 ^ j, W, rfl, LweArgs.InRanks.mono ?_ one_le le_rfl (Nat.le_add_right c 2), broken⟩
  exact inRanks_pow (by omega) (by omega) one_le small.le (Nat.le_add_left ..) ((Nat.cast_le.2 samples).trans sq_le)
    success (by norm_num [cSis])

end QL.P03

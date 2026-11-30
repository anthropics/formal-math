/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Ranks.Theorem
import QL.Analysis.Asymp.Tactic.Rules
import QL.P03.Sivp.FromSvp
import QL.Num.Logs.Basic

/-! # Paper 3, Sections 19 and 20: the hypotheses can be satisfied -/

public section

namespace QL.P03

open QL.Common Real Filter

variable {K ε : ℝ} {m n : ℕ} {a : LweArgs} (G : Type) [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G]
  [Gates.Kitted G]

theorem exists_solvesUpTo_SIVP (N b : ℕ) {f : ℝ} (hf : 0 ≤ f) :
    ∃ V : QuantumCircuit G, SolvesUpTo V (SIVP N (2 ^ f)) b :=
  (exists_solvesUpTo G (total_SIVP (one_le_rpow one_le_two hf)) b).imp fun _ h => h.2

/-- In the range of Lemma 19.3 there is a solver for LWE. -/
theorem InvertRange.exists_broken {N k q p : ℕ} {α : ℚ} {f : ℝ} (H : InvertRange (2 ^ 8) N k q p α (2 ^ f) (1 / 4))
    (hf : 0 ≤ f) : ∃ V : QuantumCircuit G, LweArgs.Broken ⟨k, N, q, p, α, 1 / 2, true⟩ V := by
  have : NeZero q := ⟨(two_pos.trans_le H.modulus.1).ne'⟩
  obtain ⟨V, hV⟩ := exists_solvesUpTo_SIVP G N (qarySize N q) hf
  obtain ⟨_, _⟩ := Gates.Kitted.exists_letters (G := G)
  let _ := HMode.all.gates G
  let _ := Phase.none
  obtain ⟨_, U, hU, -⟩ := (thrice_solve (ι := Unit) (fun _ => H) fun _ => le_rfl).exists_units (.const _)
  let w : Par Unit := ((), ⟨V.inputQubits⟩, ⟨V.outputQubits⟩)
  obtain ⟨-, _, finds⟩ := ByLwe.by (hU.post w _ trivial (hV.solver (Letters.env G)))
  refine ⟨(U w).circuit V, inferInstance, HUnit.WF.circuit (hU.wf w) hV.1, ?_⟩
  rw [HUnit.orc_circuit (hU.wf w) hV.1]
  exact finds

/-! ## Section 19 -/

/-- Theorem C and Lemma 19.3: `N = 256`, `k = 128`, `q = 1/α = 2^40`. -/
theorem exists_invertRange : InvertRange (2 ^ 8) 256 128 (2 ^ 40) 56 (2⁻¹ ^ 40) 1 (1 / 4) :=
  ⟨by norm_num, by norm_num, ⟨by norm_num, by logs, by logs⟩, by norm_num, by logs, by logs⟩

/-- Witness for Corollary 19.4: the same numbers. -/
theorem exists_rankRange : ∃ (k q p : ℕ) (α : ℝ), 1 ≤ k ∧ 2 ≤ q ∧ 0 < α ∧ α < 1 ∧
    let lq := logb 2 q
    let lα := logb 2 (1 / α)
    let N := ⌈2 * k * lq / lα⌉₊
    (2 ^ 8 : ℝ) ≤ N ∧ logb 2 (N * log N) + 18 ≤ lα ∧ lα ≤ lq ∧ lq ≤ 2 ^ N ∧ lα ^ 2 ≤ 2 * k * lq ∧
      logb 2 (2 ^ 8 * N / α) ≤ p := by
  have rank : (2 * (128 : ℕ) * (40 : ℕ) / (40 : ℕ) : ℝ) = (256 : ℕ) := by norm_num
  have noise : logb 2 ((256 : ℕ) * log (256 : ℕ)) ≤ (16 : ℕ) := by interval
  refine ⟨128, 2 ^ 40, 56, 1 / (2 ^ 40 : ℕ), by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  dsimp only
  rw [one_div_one_div, logb_cast_two_pow, rank, Nat.ceil_natCast]
  refine ⟨by norm_num, ?_, le_rfl, ?_, by norm_num, exists_invertRange.digits.trans_eq' (by norm_num)⟩
  · grw [noise]
    norm_num
  · exact exists_invertRange.modulus.2.2.trans_eq' (logb_cast_two_pow 40)

/-! ## Section 20 -/

theorem exists_two_mul_lt_two_pow (c : ℕ) : ∃ j, 2 ≤ j ∧ 2 * c * j < 2 ^ j := by
  exact Eventually.exists (f := atTop) (by asymp)

/-- Lemma 20.3. -/
theorem exists_roundRange (c : ℕ) :
    ∃ N f x f₀ x₀, ∃ V : QuantumCircuit G, RoundRange c N f x f₀ x₀ ∧ SolvesUpTo V (SIVP N (2 ^ f)) (N ^ c) := by
  obtain ⟨j, two_le, lt⟩ := exists_two_mul_lt_two_pow c
  obtain ⟨V, hV⟩ := exists_solvesUpTo_SIVP G (2 ^ j) ((2 ^ j) ^ c) (Nat.cast_nonneg (2 ^ j))
  refine ⟨_, _, 1, (2 ^ j : ℕ), 1, V, ⟨by nlinarith, ⟨?_, le_rfl⟩, by norm_num, by simp, by simp⟩, hV⟩
  rw [logb_cast_two_pow]
  exact_mod_cast (by nlinarith)

/-- Witness: the hypotheses of Proposition 20.4 can be met. -/
theorem exists_moveRange {κ : ℕ} (hκ : 1 ≤ κ) :
    ∃ N n g f, ∃ V : QuantumCircuit G, MoveRange κ N n g 1 f ∧ SolvesUpTo V (SIVP N (2 ^ f)) (N ^ cMove κ) := by
  generalize eq : cMove κ = c
  obtain ⟨V, hV⟩ := exists_solvesUpTo_SIVP G (2 ^ c) ((2 ^ c) ^ c) (Nat.cast_nonneg (c * c))
  have le_mul : 2 ^ c ≤ κ * 2 ^ c := Nat.le_mul_of_pos_left _ hκ
  refine ⟨_, 2 ^ c, c * c, _, V, ⟨eq ▸ c.lt_two_pow_self.le, ?_, le_mul, le_mul, ⟨le_rfl, by linarith⟩, ?_⟩, hV⟩
  · rw [eq, logb_cast_two_pow, Nat.cast_mul]
  · exact ⟨le_rfl, Nat.one_le_two_pow⟩

section
variable {j c : ℕ} (hj : 1 ≤ j) (hc : 1 ≤ c)

private theorem lgInv_pow (i : ℕ) : lgInv ((2⁻¹ ^ i : ℚ) : ℝ) = i := by simp [lgInv, logb_pow]

include hj hc

private theorem rankStar_pow : rankStar (2 ^ j) (2 ^ (2 * c * j)) ((2⁻¹ ^ (c * j) : ℚ) : ℝ) = (4 * 2 ^ j : ℕ) := by
  rw [rankStar, lgInv_pow, logb_cast_two_pow]
  push_cast
  field_simp
  ring

/-- `k = 2^j`, `q = k^(2 c)`, `α = k^(-c)`, `n = N_* = 4 k`. -/
theorem inRanks_pow {p : ℕ} {δ : ℚ} {s} (hK : 1 ≤ K) (small : 2 * c * j ≤ 2 ^ j) (hm : 1 ≤ m)
    (m_le : m ≤ ((2 ^ j : ℕ) : ℝ) ^ K) (le_δ : ((2 ^ j : ℕ) : ℝ) ^ (-K) ≤ δ) (δ_le : δ ≤ 1) :
    LweArgs.InRanks ⟨2 ^ j, m, 2 ^ (2 * c * j), p, 2⁻¹ ^ (c * j), δ, s⟩ K c (4 * 2 ^ j) where
  valid := ⟨Nat.one_le_two_pow, hm, Nat.le_self_pow (by positivity) 2, by positivity,
    pow_lt_one₀ (by norm_num) (by norm_num) (by positivity), Rat.cast_pos.1 (lt_of_lt_of_le (by positivity) le_δ), δ_le⟩
  dim := Nat.le_self_pow (by omega) 2
  samples := m_le
  power := ⟨_, rfl⟩
  success := le_δ
  noise := by logs [lgInv_pow (c * j)]
  le_modulus := by logs [lgInv_pow (c * j)]
  modulus_le := by
    rw [logb_cast_two_pow]
    logs
  le_rank := by logs [rankStar_pow hj hc]
  rank_le := by logs [rankStar_pow hj hc]

/-- The same with one sample and `δ = 1`. -/
private theorem inRanks_one (hK : 1 ≤ K) (small : 2 * c * j ≤ 2 ^ j) :
    LweArgs.InRanks ⟨2 ^ j, 1, 2 ^ (2 * c * j), 0, 2⁻¹ ^ (c * j), 1, true⟩ K c (4 * 2 ^ j) :=
  inRanks_pow hj hc hK small le_rfl (by logs) (by logs) le_rfl

end

/-- For these numbers there is a solver with `N_*` samples. -/
private theorem exists_broken_pow {κ c j : ℕ} (hκ : 2 ≤ κ) (red_le : cRed κ ≤ c) (c_pos : 1 ≤ c) (two_le : 2 ≤ j)
    (small : 2 * c * j < 2 ^ j) : ∃ (p : ℕ) (V : QuantumCircuit G),
      let a : LweArgs := ⟨2 ^ j, 4 * 2 ^ j, 2 ^ (2 * c * j), p, 2⁻¹ ^ (c * j), 1 / 2, true⟩
      a.InRanks κ c (4 * 2 ^ j) ∧ a.Broken V := by
  have one_le : (1 : ℝ) ≤ κ := mod_cast one_le_two.trans hκ
  have range (p) := inRanks_pow (p := p) (s := true) (m := 4 * 2 ^ j) (δ := 1 / 2) (one_le_two.trans two_le) c_pos
    one_le small.le (by logs) (by logs) (by logs) (by norm_num)
  have rank : 4 * 2 ^ j = ⌈rankStar (2 ^ j) (2 ^ (2 * c * j)) ((2⁻¹ ^ (c * j) : ℚ) : ℝ)⌉₊ := by
    rw [rankStar_pow (one_le_two.trans two_le) c_pos, Nat.ceil_natCast]
  have gap_nonneg : (0 : ℝ) ≤ 1 - 1 / κ := sub_nonneg.2 (div_le_one_of_le₀ one_le (by positivity))
  obtain ⟨V, broken⟩ := ((((range 0).mono one_le le_rfl red_le).big hκ).att_invertRange rank
    (Nat.le_ceil _)).exists_broken G (by positivity)
  exact ⟨_, V, range _, broken⟩

/-- Witness for Theorem 20.1 (a), for `K ≥ 2`. -/
theorem exists_inRanks {κ C : ℕ} (hκ : 2 ≤ κ) (hC : cRanks κ ≤ C) :
    ∃ (a : LweArgs) (n : ℕ) (V : QuantumCircuit G), a.InRanks κ C n ∧ a.Broken V := by
  obtain ⟨j, two_le, small⟩ := exists_two_mul_lt_two_pow C
  obtain ⟨p, V, h⟩ :=
    exists_broken_pow G hκ ((cRed_le_cRanks κ).trans hC) (by unfold cRanks at hC; omega) two_le small
  exact ⟨_, _, V, h⟩

/-- Witness for both directions of the equivalence in Section 14.1. -/
theorem exists_inEquivalence (hK : 1 ≤ K) (hε : ε ≤ 1) (c : ℕ) : ∃ (a : LweArgs) (n : ℕ) (V V' : QuantumCircuit G),
    InEquivalence K c a.k a.m a.q a.α n ∧ (a.k : ℝ) ^ (-(K + 1)) ≤ a.δ ∧ a.δ ≤ 1 ∧ a.Broken V ∧
      SolvesUpTo V' (SIVP n (2 ^ ((1 - ε) * slope a.k a.q a.α * n))) (a.k ^ c) := by
  obtain ⟨j, two_le, small⟩ := exists_two_mul_lt_two_pow (c + cRed 2 + 1)
  obtain ⟨p, V, wide, broken⟩ := exists_broken_pow G le_rfl (by omega) (by omega) two_le small
  have range := (inRanks_one (by omega) (by omega) hK small.le).mono hK le_rfl (show c ≤ _ by omega)
  have more := wide.mono (K' := K + 1) (by push_cast; linarith) (by push_cast; linarith) le_rfl
  obtain ⟨dim, -, -, α_pos, α_lt, -, δ_le⟩ := wide.valid
  refine ⟨_, _, V, (exists_solvesUpTo_SIVP G _ _ ?_).imp fun _ solves => ⟨⟨dim, α_pos, α_lt, range.power, range.noise,
    range.le_modulus, range.modulus_le, (rankStar_pow (by omega) (by omega)).le, more.samples, range.le_rank,
    range.rank_le⟩, more.success, δ_le, broken, solves⟩⟩
  exact mul_nonneg (mul_nonneg (by linarith) (slope_nonneg ..)) (Nat.cast_nonneg _)

/-- Witness: parameters at which Proposition 20.4 is compared with Theorem 21.2, for all large ranks. -/
theorem eventually_inMove (hK : 1 ≤ K) (c : ℕ) : ∀ᶠ N in atTop, InMove K c (N, (N + 1) / 2, N) := by asymp [InMove]

/-- Witness for Theorem 20.1 (b). -/
theorem exists_inRanks_sivp (hK : 1 ≤ K) (hε : ε ≤ 1) (c : ℕ) : ∃ (a : LweArgs) (n : ℕ) (V : QuantumCircuit G),
    a.InRanks K c n ∧ SolvesUpTo V (SIVP n (2 ^ ((1 - ε) * slope a.k a.q a.α * n))) (a.k ^ c) := by
  obtain ⟨j, two_le, small⟩ := exists_two_mul_lt_two_pow (c + 1)
  have range := (inRanks_one (by omega) (by omega) hK small.le).mono hK le_rfl (Nat.le_add_right ..)
  refine ⟨_, _, (exists_solvesUpTo_SIVP G _ _ ?_).imp fun _ solves => ⟨range, solves⟩⟩
  exact mul_nonneg (mul_nonneg (by linarith) (slope_nonneg ..)) (Nat.cast_nonneg _)

/-- Theorem 20.1 (c): half the dimension. -/
theorem LweArgs.InRanks.exists_target {c : ℕ} (h : a.InRanks K c n) (hK : 1 ≤ K) (hε : ε ≤ 1) :
    ∃ k' q' α', a.Target K ε k' q' α' := by
  obtain ⟨-, -, modulus, α_pos, α_lt, -⟩ := h.valid
  have dim := h.dim
  have margin : 0 ≤ c * logb 2 a.k := mul_nonneg c.cast_nonneg (logb_natCast_nonneg _)
  have lgInv_nonneg : 0 ≤ lgInv a.α := margin.trans h.noise
  have half : 0 < a.k / 2 ∧ 2 * (a.k / 2) ≤ a.k := by omega
  refine ⟨a.k / 2, a.q, a.α, by omega, modulus, ⟨α_pos, α_lt⟩, ⟨by linarith [h.le_modulus], h.modulus_le⟩,
    ⟨div_le_self lgInv_nonneg hK, le_mul_of_one_le_left lgInv_nonneg hK⟩, ?_⟩
  calc (1 + ε) * slope a.k a.q a.α ≤ 2 * slope a.k a.q a.α := by gcongr; linarith
    _ ≤ slope (a.k / 2) a.q a.α := by logs [slope]

end QL.P03

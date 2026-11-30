/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.PartThree.Input
import QL.P02.AverageCase.Remarks
import QL.P02.PartThree.Prime
import Mathlib.NumberTheory.Bertrand
import QL.Prob.Test.Solvers
import QL.P02.LweGap
import QL.Quantum.Built.Tables
import QL.Num.Logs.Basic
public import PaperDetails.P02.GapRank

/-! # Paper 2, Part 3: the hypotheses of the end theorems can be met; a consequence of Theorem C -/

public section

namespace QL.P02

open Common End Real
open Euclid (successiveMinimum)

variable {𝒢 : GateSet}

/-- A circuit solves GapSVP on the instances of bounded size. -/
theorem exists_gap_solver (std : 𝒢.Standard) (r a : ℕ) {γ : ℝ} (hγ : 1 ≤ γ) :
    ∃ C : Common.QuantumCircuit 𝒢.Gate, C.WellFormed ∧ ∀ x, (bitsOf x).length ≤ a → (GapSVP r γ).IsInstance x →
      2 / 3 ≤ (GapSVP r γ).wins x (C.decider x) := by
  have := std.kitted
  obtain ⟨C, wf, law⟩ :=
    QuantumCircuit.exists_test_upTo 𝒢.Gate a fun x : RatMatrix r r × ℚ =>
      decide (successiveMinimum (latticeOf x.1) 1 ≤ x.2)
  refine ⟨C, wf, fun x hx _ => ?_⟩
  have correct : (GapSVP r γ).IsSolution x (decide (successiveMinimum (latticeOf x.1) 1 ≤ x.2)) := by
    refine ⟨fun yes => decide_eq_true yes.2.2, fun ⟨_, pos, far⟩ => decide_eq_false (not_le.2 ?_)⟩
    exact (le_mul_of_one_le_left (mod_cast pos.le) hγ).trans_lt far
  rw [law x hx]
  refine le_trans ?_ ((PMF.pr_singleton _ (some (decide (successiveMinimum (latticeOf x.1) 1 ≤ x.2)))).ge.trans
    (PMF.pr_mono _ ?_))
  · simp [PMF.real]; norm_num
  · rintro _ rfl; exact ⟨_, rfl, correct⟩

/-- A witness: the hypotheses of Corollary 18.2 can be met, for every `f`, every `n ≥ 2` and every `γ ∈ [1, n^a]`. -/
theorem exists_gapGiven (std : 𝒢.Standard) (f a n : ℕ) (hn : 2 ≤ n) {γ : ℚ} (hγ : 1 ≤ γ) (hγ' : γ ≤ n ^ a) :
    ∃ (m : ℕ) (C : Common.QuantumCircuit 𝒢.Gate), GapAs f n m γ C (Form.given (C := C)).test := by
  obtain ⟨n₀, M, linear⟩ := gap_linear a
  obtain ⟨hm, -, conditions⟩ := linear n hn
  obtain ⟨γ_le, small⟩ := conditions γ hγ hγ'
  obtain ⟨C, wf, solves⟩ := exists_gap_solver std (gapRank a n₀ M n + 1)
    ((gapRank a n₀ M n + (bitsOf γ).length + 2) ^ f) (γ := γ) (mod_cast hγ)
  exact ⟨_, C, hn, hm, ⟨hγ, γ_le⟩, small, wf, solves⟩

/-- Under the hypotheses of Lemma 23.3 on the numbers there is a `1/4`-distinguisher. -/
theorem GapNumbers.exists_given {n m q : ℕ} [NeZero q] {γ α : ℚ} (h : GapNumbers n m q γ α) (std : 𝒢.Standard) :
    ∃ (p : ℕ) (C : Common.QuantumCircuit 𝒢.Gate), (⟨false, n, m, q, p, α, 1 / 4⟩ : Lwe).Given C .given := by
  obtain ⟨_, fits⟩ := std.exists_kit
  obtain ⟨letters, equipped⟩ := fits.equipped
  let callsAndGates := HMode.plain.gates 𝒢.Gate
  let withoutT := Phase.none
  obtain ⟨a, ha⟩ :=
    Finite.exists_le fun y : Query n m q (digitsOf 200 m α 0) => (bitsOf (gapBasis γ y, 0.98 / γ)).length
  obtain ⟨C, wf, hC⟩ := exists_gap_solver std (m + 1) a (γ := γ) (mod_cast h.γ_mem.1)
  obtain ⟨_, T, once, -, H⟩ := exists_gap_unit (Γ := .given fun _ : Unit => ()) (.of Poly.given.un_leafCount .sz)
    (.un_const C.inputQubits) (.un_const C.outputQubits) (.un_const n) (.un_const m) (.const q)
      (.un_const (digitsOf 200 m α 0)) (.const γ)
    (b := fun _ => gapBasis γ) (by poly [poly_gapBasis])
  have dist := H () (once.wf ()) (C.box wf C.blank (Letters.env 𝒢.Gate)) α h (mod_cast le_two_pow_digitsOf 200 ..)
    (gapBases_gapBasis (one_pos.trans_le h.γ_mem.1)) (by rw [QuantumCircuit.test_box]; exact fun y => hC _ (ha y))
  rw [← HUnit.test_circuit] at dist
  exact ⟨_, (T ()).circuit C, (once.wf ()).circuit wf, le_trans (by simp) dist⟩

section
variable {n m q : ℕ} (hn : 16 ≤ n) (hm : m = n * (n + 1))
include hn hm

/-- The numbers of the witness: `m = n (n + 1)`, a prime `q ∈ (2^n, 2^(n+1)]`, `γ = 1`, `α = 1/(2m)`. -/
theorem gapNumbers_witness (prime : q.Prime) (lo : 2 ^ n < q) (hi : q ≤ 2 * 2 ^ n) :
    GapNumbers n m q 1 (1 / (2 * m) : ℚ) := by
  subst hm
  have root : (q : ℝ) ^ (n / (n * (n + 1) : ℕ) : ℝ) ≤ 2 := by
    rw [show (n / (n * (n + 1) : ℕ) : ℝ) = (n + 1 : ℝ)⁻¹ by push_cast; field_simp]
    logs
  exact ⟨prime, by omega, max_le (Nat.le_mul_of_pos_right n n.succ_pos) (by logs), by logs, by logs,
    ⟨le_rfl, one_le_pow₀ (by norm_num)⟩, by positivity, by logs⟩

private theorem rate_witness (lo : 2 ^ n < q) : 2 * √n ≤ ((1 / (2 * m) : ℚ) : ℝ) * q := by
  subst hm
  logs

private theorem large_witness {c : ℕ} (hc : (14 * c) ^ 2 ≤ n) :
    c * log (n * m * log (2 / ((1 / (2 * m) : ℚ) : ℝ)) / ((1 / 4 : ℚ) : ℝ)) ≤ n := by
  subst hm
  have log_mem : log (2 / ((1 / (2 * (n * (n + 1) : ℕ)) : ℚ) : ℝ)) ∈ Set.Icc (1 : ℝ) (8 * n ^ 2) := ⟨by logs, by logs⟩
  generalize log (2 / _) = L at *
  calc c * log _ ≤ c * (14 * log √n) := by gcongr; logs
    _ ≤ 14 * c * √n := by logs [log_le_self (sqrt_nonneg (n : ℝ))]
    _ ≤ n := by logs

end

/-- The hypotheses of Theorems C and 18.1 and of Proposition 23.1 can be met, with `q ≥ 2^(n/2)`, in large ranks. -/
theorem exists_given (std : 𝒢.Standard) {n : ℕ} (hn : 16 ≤ n) :
    ∃ (I : Lwe) (C : Common.QuantumCircuit 𝒢.Gate), I.solver = false ∧ I.Numbers n ∧ I.Given C .given ∧
      √2 ^ n ≤ I.q ∧ ∀ c : ℕ, (14 * c) ^ 2 ≤ n → I.Large c n := by
  obtain ⟨q, prime, lo, hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (by positivity)
  have : NeZero q := ⟨prime.ne_zero⟩
  have numbers := gapNumbers_witness hn rfl prime lo hi
  obtain ⟨p, C, given⟩ := numbers.exists_given std
  have m_pos : 1 ≤ n * (n + 1) := by nlinarith
  have α_lt : 1 / (2 * (n * (n + 1) : ℕ) : ℚ) < 1 := by num
  have q_ge : √2 ^ n ≤ q := by logs
  have α_pos := Rat.cast_pos.1 numbers.α_pos
  exact ⟨_, C, rfl, ⟨by omega, le_rfl, m_pos, prime.two_le, ⟨α_pos, α_lt⟩, by norm_num, rate_witness hn rfl lo⟩,
    given, q_ge, fun c hc => large_witness hn rfl hc⟩

/-- There is a `δ`-solver for `δ = q^(-k)`. -/
theorem exists_solver_given (std : 𝒢.Standard) (k m q p : ℕ) [NeZero q] (α : ℝ) : ∃ C : Common.QuantumCircuit 𝒢.Gate,
    C.WellFormed ∧ (q ^ k : ℝ)⁻¹ ≤ C.solver.finds (uniformLaw _) (lweTorusAt (k := k) m q p α) := by
  have := std.kitted
  obtain ⟨C, wf, zero⟩ := QuantumCircuit.exists_orc 𝒢.Gate fun _ : Query k m q p => (0 : Fin k → ZMod q)
  refine ⟨C, wf, ?_⟩
  rw [zero, RandomFunction.finds]
  simp only [PMF.bind_const, PMF.pure_map]
  change _ ≤ ((uniformLaw (Fin k → ZMod q)).map (·, some 0)).prob _
  rw [PMF.pr_map]
  refine le_trans (le_of_eq ?_) (PMF.pr_mono (A := {0}) _ (by rintro _ rfl; rfl))
  simp [PMF.real, ZMod.card]

/-- With the state `|0⟩` as advice the form `calls` has the test and the oracle of the circuit; so witnesses for the
form `given` pass to it. -/
theorem Form.pure_state (C : Common.QuantumCircuit 𝒢.Gate) {I O : Type} [Enc I] [Enc O] :
    (Form.calls C.blank.state).test (I := I) = C.decider ∧
      (Form.calls C.blank.state).orc (I := I) (O := O) = C.solver := by
  unfold Form.test Form.orc QuantumCircuit.deciderWithState QuantumCircuit.solverWithState
  simp only [QuantumCircuit.lawWithState_blank]
  exact ⟨rfl, rfl⟩

/-- P02, after Theorem C: its vectors give solutions of SVP, SIVP and the successive minima problem. -/
theorem spansSolve : SpansSolve constC := by
  intro n I B v h hB ⟨_, _, _, minima⟩
  refine (minimaSolve n _ B v ?_ hB minima).1
  have log_ge : 0.01 ≤ logb 2 (I.base n) := by logs [h.base_bounds.le_base]
  rw [← Lwe.base]
  logs [constC, h.α_mem, h.two_le]

end QL.P02

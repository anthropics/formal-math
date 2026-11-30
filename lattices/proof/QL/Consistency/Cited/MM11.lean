/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.MM11.Main
import QL.Prob.Test.Solvers
import QL.Lattice.Lwe.Basic

/-! # The hypotheses of [MM11, Proposition 4.10] can hold -/

public section

namespace QL.MM11

open Common PMF Matrix

/-- The hypotheses of `le_finds` can hold in every rank `n ≥ 6`: without errors, the test «`b = A s` for some `s`»
has an advantage. -/
theorem exists_test {n : ℕ} (hn : 6 ≤ n) : Params n (2 * n) 2 (1 / 2) ∧
    ∃ 𝒪 : RandomFunction (Samples (ZMod 2) (ZMod 2) (2 * n) n) fun _ => Bool,
      (1 / 2 : ℚ) ≤ |𝒪.signedAdvantage (lweSamples (uniformLaw _) (iid (.pure 0) (2 * n))) (uniformLaw _)| := by
  let 𝒪 : RandomFunction (Samples (ZMod 2) (ZMod 2) (2 * n) n) fun _ => Bool :=
    fun x => .pure (some (decide (∃ s, x.1 *ᵥ s = x.2)))
  have accepts (ν) : 𝒪.accepts ν = ν.prob {x | ∃ s, x.1 *ᵥ s = x.2} := by
    simp [𝒪, RandomFunction.accepts, pmf, PMF.real_map]
  have always : 𝒪.accepts (lweSamples (uniformLaw _) (iid (.pure 0) (2 * n))) = 1 := by
    rw [accepts]
    refine PMF.pr_eq_one fun x hx => ?_
    simp only [lweSamples, lweSamplesAt, iid, PMF.pi_pure, PMF.mem_support_bind_iff, PMF.pure_map,
      PMF.mem_support_pure_iff] at hx
    obtain ⟨s, -, A, -, rfl⟩ := hx
    exact ⟨s, (add_zero _).symm⟩
  have hit (s : Fin n → ZMod 2) :
      (uniformLaw (Samples (ZMod 2) (ZMod 2) (2 * n) n)).prob {x | x.1 *ᵥ s = x.2} ≤ 1 / 2 ^ (2 * n) := by
    rw [PMF.uniform_prod, pr_bind]
    exact ex_le fun A _ => by simp [Set.preimage, PMF.real_uniform]
  have rarely : 𝒪.accepts (uniformLaw _) ≤ 2 ^ n * (1 / 2 ^ (2 * n)) := by
    simpa [accepts] using pr_exists_le _ Finset.univ fun s _ => hit s
  have large : (2 : ℚ) ^ 6 ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
  have small : (2 : ℝ) ^ n * (1 / 2 ^ (2 * n)) ≤ 1 / 2 := by
    rw [two_mul, pow_add, mul_one_div, div_mul_cancel_left₀ (by positivity), one_div]
    exact inv_anti₀ two_pos (le_self_pow₀ one_le_two (by omega))
  refine ⟨⟨by omega, by push_cast; linarith, ?_⟩, 𝒪, le_trans ?_ (le_abs_self _)⟩
  · rw [two_mul, Nat.add_sub_cancel]
    push_cast
    linarith
  · rw [RandomFunction.signedAdvantage, always]
    push_cast
    linarith

/-- In rank `40` the bound of `le_finds` for this test exceeds the probability of a guess. -/
theorem guess_lt_successProb : 1 / 2 ^ 40 < successProb (2 * 40) 2 (1 / 2) := by norm_num [successProb]

end QL.MM11

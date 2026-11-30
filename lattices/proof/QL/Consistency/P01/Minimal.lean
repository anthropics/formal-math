/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Cases
import Mathlib.NumberTheory.Bertrand
import QL.Analysis.Asymp.Tactic.Rules
import QL.Minimal.Lift
import QL.Num.Logs.Basic

/-! # The minimal statements are not empty

For the other statements see `nonempty_input`, `nonempty_gramMatrix`, `exists_prime_modulus` (twice) and
`exists_uBits`. -/

public section

namespace QL.Minimal

open Crypto Filter Matrix Real

/-- What holds of all large powers of two holds of some power of two. -/
theorem neBot_largePowersOfTwo : largePowersOfTwo.NeBot := map_neBot

/-- What is written is read back, if the entries fit. -/
theorem read_write {κ r c : ℕ} (hκ : 1 ≤ κ) {M : Fin r → Fin c → ℤ} (fits : ∀ i j, |M i j| < 2 ^ (64 * κ - 1)) :
    ∃ x, toWords x = write κ M ∧ read κ x = M :=
  ⟨spell κ M, rfl, mat_spell hκ fun i j => (abs_lt.1 (fits i j)).imp_left le_of_lt⟩

/-- `X · X = -1` in `ℤ[X]/(X² + 1)`. -/
example : negacyclic ![0, 1] ![0, 1] = ![-1, 0] := by decide

/-- `ModuleLWETheorem`: the range of moduli is not empty. -/
theorem eventually_exists_lweModulus (rank noise : ℕ) :
    ∀ᶠ n : ℕ in largePowersOfTwo, (Set.Icc (11 * rank * noise ^ 2 * n) (2 ^ n)).Nonempty := by
  have large : ∀ᶠ n : ℕ in atTop, 11 * rank * noise ^ 2 * n ≤ 2 ^ n := by asymp
  exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (large.mono fun _ => Set.nonempty_Icc.2)

/-- `ModuleSISTheorem`: the modulus `2ⁿ` lies above the bound. -/
theorem eventually_normBound_lt {rows columns : ℕ} (wide : rows < columns) :
    ∀ᶠ n in largePowersOfTwo, normBound n rows columns (2 ^ n) < (2 ^ n : ℕ) := by
  have ratio : (rows / columns : ℝ) < 1 := (div_lt_one (mod_cast wide.pos)).2 (mod_cast wide)
  have large : ∀ᶠ n : ℕ in atTop, columns * n * ((2 ^ n : ℕ) : ℝ) ^ (rows / columns : ℝ) < (2 ^ n : ℕ) := by
    generalize (rows / columns : ℝ) = ρ at ratio
    asymp
  exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually large

/-- `RotationTheorem`: the unit matrix is an instance in every rank. -/
theorem nonempty_rotation (rank : ℕ) {entryWords : ℕ} (pos : 1 ≤ entryWords) (degree : ℕ) :
    Nonempty (orthonormalBasisOfRotation rank entryWords degree).Inst := by
  have fits (i j : Fin rank) : |(1 : Matrix _ _ ℤ) i j| < 2 ^ (64 * entryWords - 1) := by
    refine lt_of_le_of_lt ?_ (one_lt_pow₀ one_lt_two (by omega))
    rw [one_apply]
    split <;> simp
  obtain ⟨G, -, unit⟩ := read_write pos fits
  exact ⟨G, 1, isUnit_one, (show squareMatrix G = 1 from unit).trans (by simp)⟩

/-- `ModuleLWEGeneral.AllRanksTheorem` binds: at `n = 1024`, `d = m = 1` and a prime `q ≤ 2^29` the numbers are
admissible, signs of size `100` are a sampler, and the bound for the bad instances is below `2^(-100)`. -/
theorem ModuleLWEGeneral.exists_admissible : ∃ x : Parameters, x.n = 1024 ∧ x.Admissible ∧
    x.IsSampler (fun b : Bool => if b then 100 else -100) ∧ x.badFraction < 1 / 2 ^ 100 := by
  obtain ⟨q, prime, lt_q, q_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ 28) (by norm_num)
  have le_root : (2 : ℝ) ^ 14 ≤ q ^ (2⁻¹ : ℝ) := by logs
  have large : 2 * (10 * (log (2 ^ 10 : ℕ) + 2)) ^ (1 + 1) ≤ 2 ^ 14 := by interval
  have small : 3 * 100 * √((1 + 1 : ℕ) * (2 ^ 10 : ℕ)) ≤ 2 ^ 14 := by interval
  have rare : 13 * (3 / 2) ^ (1 + 1) * log (2 * q) * exp (-(2 ^ 10 : ℕ) / (10 * 1 ^ 4)) < 1 / 2 ^ 100 := by logs
  refine ⟨⟨10, 1, 1, q, 100, 1⟩, rfl, ⟨prime, le_rfl, le_rfl, le_rfl, large.trans (le_root.trans_eq (by norm_num)),
    small.trans (le_root.trans_eq (by norm_num))⟩, ⟨fun b => by cases b <;> simp, ?_⟩, rare⟩
  norm_num [Ex, uniform]

end QL.Minimal

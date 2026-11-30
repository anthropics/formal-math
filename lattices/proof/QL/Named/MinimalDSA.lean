/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.MinimalKEM
import QL.Minimal.MLDSALike

/-! # Paper 1, key recovery for schemes like ML-DSA: the minimal statement, of a named program -/

namespace QL.Minimal.MLDSALike

/-- What is read off the proof: the source of the program and the exponent. -/
def keyFinderData : Machine.Source × ℕ from exists_keyFinder

/-- The program. It runs the algorithm of Theorem C (a) on the rounded samples and picks the member within the bounds,
twice, is told `n` and the number of rows, and serves the three parameter sets. -/
def keyFinder : QuantumProgram := keyFinderData.1.long.withCoin

/-- The constant `c` in the time `2^(c ⌊lg n⌋²)`. -/
def keyFinderExponent : ℕ := Named.after keyFinderData

private theorem keyFinder_spec : ∀ p ∈ parameterSets, ∀ a ≥ 30,
    ∀ q ∈ Set.Icc (32736 * 2 ^ a) (2 ^ 2 ^ a), q.Prime →
      keyFinder.SolvesAllInstancesButFraction (keyRecovery p (2 ^ a) q) (told := [2 ^ a, p.rows])
        (time := 2 ^ (keyFinderExponent * a ^ 2)) (fraction := 2 ^ (-((2 ^ a : ℕ) : ℝ) / 2 ^ 15)) := by
  named exists_keyFinder using And.right

/-- `KeyRecoveryInFamiliesTheorem`, of the named program and constant. -/
theorem keyFinder_solves : ∀ p ∈ parameterSets, ∀ n ≥ 2 ^ 30, n.isPowerOfTwo →
    ∀ q ∈ Set.Icc (32736 * n) (2 ^ n), q.Prime →
      keyFinder.SolvesAllInstancesButFraction (keyRecovery p n q) (told := [n, p.rows])
        (time := 2 ^ (keyFinderExponent * n.log2 ^ 2)) (fraction := 2 ^ (-(n : ℝ) / 2 ^ 15)) := by
  rintro p mem _ large ⟨a, rfl⟩
  rw [Nat.log2_two_pow]
  exact keyFinder_spec p mem a ((Nat.pow_le_pow_iff_right one_lt_two).1 large)

/-- The same program executes the algorithm of Theorem C (a) and the pick of Section 12.5, over the algorithm of
Corollary 9.9 and the circuits of Part 1, twice. -/
theorem keyFinder_executes : ExecutesKeyText keyFinder := by
  named exists_keyFinder using And.left

/-- For the families of Section 12.5, from `keyFinder_solves`. -/
theorem keyRecoveryInFamilies_named : KeyRecoveryInFamiliesTheorem := ⟨_, _, keyFinder_solves⟩

end QL.Minimal.MLDSALike

#named

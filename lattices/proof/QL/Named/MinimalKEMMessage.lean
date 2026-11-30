/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.MinimalKEM
import QL.Minimal.MLKEMLikeMessage

/-! # Paper 1, message recovery for schemes like ML-KEM: the minimal statement, of a named program -/

namespace QL.Minimal.MLKEMLike

/-- What is read off the proof: the source of the program and the exponent. -/
def messageFinderData : Machine.Source × ℕ from exists_messageFinder

/-- The program. It runs the algorithm of Theorem C (a), picks the small member and computes the message from it,
twice, is told `n` and the rank, and serves the three parameter sets. -/
def messageFinder : QuantumProgram := messageFinderData.1.long.withCoin

/-- The constant `c` in the time `2^(c ⌊lg n⌋²)`. -/
def messageFinderExponent : ℕ := Named.after messageFinderData

private theorem messageFinder_spec : ∀ p ∈ parameterSets, ∀ a, 30 ≤ a →
    ∀ q ∈ Set.Icc (13 * 2 ^ a) (2 ^ 2 ^ a), q.Prime →
      ∀ uBits ≤ 2 ^ a, 2 ^ p.du * q ≤ 3329 * 2 ^ uBits → ∀ message,
      messageFinder.SolvesAllInstancesButFraction (messageRecovery p (2 ^ a) q uBits message) (told := [2 ^ a, p.rank])
        (time := 2 ^ (messageFinderExponent * a ^ 2)) (fraction := 2 ^ (-((2 ^ a : ℕ) : ℝ) / 2 ^ 19)) := by
  named exists_messageFinder using And.right

/-- `MessageRecoveryInFamiliesTheorem`, of the named program and constant. -/
theorem messageFinder_solves : ∀ p ∈ parameterSets, ∀ n ≥ 2 ^ 30, n.isPowerOfTwo →
    ∀ q ∈ Set.Icc (13 * n) (2 ^ n), q.Prime →
      ∀ uBits ≤ n, 2 ^ p.du * q ≤ 3329 * 2 ^ uBits → ∀ message,
      messageFinder.SolvesAllInstancesButFraction (messageRecovery p n q uBits message) (told := [n, p.rank])
        (time := 2 ^ (messageFinderExponent * n.log2 ^ 2)) (fraction := 2 ^ (-(n : ℝ) / 2 ^ 19)) := by
  rintro p mem _ large ⟨a, rfl⟩
  rw [Nat.log2_two_pow]
  exact messageFinder_spec p mem a ((Nat.pow_le_pow_iff_right one_lt_two).1 large)

/-- The same program executes the algorithm of Theorem C (a) and the pick of Section 12.5, over the algorithm of
Corollary 9.9 and the circuits of Part 1, twice, and computes the message from the key. -/
theorem messageFinder_executes : ExecutesMessageText messageFinder := by
  named exists_messageFinder using And.left

/-- For the families of Section 12.5, from `messageFinder_solves`. -/
theorem messageRecoveryInFamilies_named : MessageRecoveryInFamiliesTheorem := ⟨_, _, messageFinder_solves⟩

end QL.Minimal.MLKEMLike

#named

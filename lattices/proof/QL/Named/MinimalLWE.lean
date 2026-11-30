/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.End
import QL.Minimal.ModuleLWE

/-! # Paper 1, Module-LWE: the minimal statement, of a named program -/

namespace QL.Minimal

/-- What is read off the proof: the source of the program and the exponent. -/
def secretFinderData : Machine.Source × ℕ from exists_secretFinder

/-- The program. It runs the algorithm of `MLWE.keyFinder` twice, is told `n` and the shape of the matrix, and serves
every rank and every noise bound. -/
def secretFinder : QuantumProgram := secretFinderData.1.long.withCoin

/-- The constant `c` in the time `2^(c rank⁸ ⌊lg n⌋²)`. -/
def secretFinderExponent : ℕ := Named.after secretFinderData

/-- `secretFinder` solves Module-LWE at every power of two from `secretThreshold rank` on, for the moduli in this range
and all matrices but a small fraction. -/
theorem secretFinder_solves_from : ∀ rank ≥ (1 : ℕ), ∀ a, secretThreshold rank ≤ 2 ^ a →
    ∀ noise ≥ 1, ∀ q ∈ Set.Icc (11 * rank * noise ^ 2 * 2 ^ a) (2 ^ 2 ^ a),
      ForAllButFraction (2 ^ (-((2 ^ a : ℕ) : ℝ) / (240 * rank))) fun A : Fin rank → Fin rank → Fin (2 ^ a) → Fin q =>
        secretFinder.SolvesEveryInstance (moduleLWE A noise) (told := [2 ^ a, rank, rank])
          (time := 2 ^ (secretFinderExponent * rank ^ 8 * a ^ 2)) := by
  named exists_secretFinder using And.right

/-- The same program executes the algorithm of Theorem C (a), over the algorithm of Corollary 9.9 and the circuits of
Part 1, twice. -/
theorem secretFinder_executes : ExecutesSecretText secretFinder := by
  named exists_secretFinder using And.left

/-- `ModuleLWETheorem`, of the named program and constant. -/
theorem secretFinder_solves : ∀ rank ≥ (1 : ℕ),
    ∀ᶠ n : ℕ in largePowersOfTwo, ∀ noise ≥ 1, ∀ q ∈ Set.Icc (11 * rank * noise ^ 2 * n) (2 ^ n),
      ForAllButFraction (2 ^ (-(n : ℝ) / (240 * rank))) fun A : Fin rank → Fin rank → Fin n → Fin q =>
        secretFinder.SolvesEveryInstance (moduleLWE A noise) (told := [n, rank, rank])
          (time := 2 ^ (secretFinderExponent * rank ^ 8 * n.log2 ^ 2)) := fun rank pos =>
  eventually_of_threshold fun a large => Nat.log2_two_pow.symm ▸ secretFinder_solves_from rank pos a large

/-- Beside paper 1, a consequence of Theorem C for square matrices, from `secretFinder_solves`. -/
theorem moduleLWE_named : ModuleLWETheorem := ⟨_, _, secretFinder_solves⟩

end QL.Minimal

#named

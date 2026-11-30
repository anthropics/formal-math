/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.PartTwo
import QL.Named.MinimalLWE
import QL.Minimal.ModuleSIS

/-! # Paper 1, Module-SIS: the minimal statement, of a named program -/

namespace QL.Minimal

/-- What is read off the proof: the source of the program and the exponent. -/
def kernelFinderData : Machine.Source × ℕ from exists_kernelFinder

/-- The program. It runs the algorithm of Theorem D (a) twice and is told `n` and the shape of the matrix. -/
def kernelFinder : QuantumProgram := kernelFinderData.1.long.withCoin

/-- The constant `c` in the time `2^(c columns⁸ ⌊lg n⌋²)`. -/
def kernelFinderExponent : ℕ := Named.after kernelFinderData

private theorem kernelFinder_spec : ∀ rows ≥ 1, ∀ columns > rows,
    ∀ a, 32 ≤ 2 ^ a → ∀ q ≤ 2 ^ 2 ^ a, normBound (2 ^ a) rows columns q < q →
      kernelFinder.SolvesEveryInstance (moduleSIS (2 ^ a) rows columns q (normBound (2 ^ a) rows columns q))
        (told := [2 ^ a, rows, columns]) (time := 2 ^ (kernelFinderExponent * columns ^ 8 * a ^ 2)) := by
  named exists_kernelFinder using And.right

/-- The same program executes the algorithm of Theorem D (a), over the algorithms of Corollary 9.9 and Theorem B (d),
twice. -/
theorem kernelFinder_executes : ExecutesKernelText kernelFinder := by
  named exists_kernelFinder using And.left

/-- `ModuleSISTheorem`, of the named program and constant. -/
theorem kernelFinder_solves : ∀ rows ≥ 1, ∀ columns > rows,
    ∀ n ≥ 32, n.isPowerOfTwo → ∀ q ≤ 2 ^ n, normBound n rows columns q < q →
      kernelFinder.SolvesEveryInstance (moduleSIS n rows columns q (normBound n rows columns q))
        (told := [n, rows, columns]) (time := 2 ^ (kernelFinderExponent * columns ^ 8 * n.log2 ^ 2)) := by
  rintro rows pos columns wide _ large ⟨a, rfl⟩
  rw [Nat.log2_two_pow]
  exact kernelFinder_spec rows pos columns wide a large

/-- Beside paper 1, a consequence of Theorem D (a), from `kernelFinder_solves`. -/
theorem moduleSIS_named : ModuleSISTheorem := ⟨_, _, kernelFinder_solves⟩

end QL.Minimal

#named

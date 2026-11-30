/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Notions

/-! # Paper 1, Part 1 (Sections 1 to 8): rotations of `ℤ^m`, and Gaussian sampling on duals of integral lattices

**What the paper proves.** Let `T = T(m, β) = m^(4 log m + 4 log log 4m) β^C` for inputs of `β` bits.
* Theorem 1.1: a Las Vegas quantum program computes an orthonormal basis of a lattice isometric to `ℤ^m` in `T` steps on
  average.
* Theorem 1.4 (a): the same for a full-rank set of norm at most `12 m` in the dual of an integral lattice of rank `m`.
* Theorem 1.4 (b) to (d), Corollary 1.5: given such a set, quantum programs decode up to distance `1/2`, sample discrete
  Gaussians on the dual lattice under the condition (Width), and list the indecomposable unimodular summands, with error
  `ε` in `T` steps. For a scalar width `s`, (Width) reads `s ≥ (√m + 2 √ln(8/ε)) / √(2π)` (Remark 1.6 (b)).

**What is assumed.** Nothing.

**How to read.** Time is counted in steps of the machine. The input is given in `κ` machine words, `β = 64 κ`, and the
program is told `κ`. A dual vector `y` is written as the integers `b(y, e_i)`. Each statement has its own exponent `C`
and bounds the number of qubits held at one time. The number of qubits of Definition A.8 is `CircuitQubitsAtMost`; a
bound for the steps of every execution bounds it (`Statement_countedQubits` in `PaperDetails`). In Corollary 1.5 the
advice string is a full-rank set as in Theorem 1.4 (a), and the second program works with any such set.

**Where things are.** The definitions are in `Notions` and in `Common`. The steps of the proofs are in
`PaperDetails/P01/PartOne`, among them the class state (Theorem 3.5, Proposition 3.8), the decoding algorithm
(Proposition 6.3) and the iterative step, which Section 1.4 names as new. Differences from the print:
`docs/departures.md`. -/

@[expose] public section

namespace QL.P01

open Matrix Real

/-! ## Main theorems

`G` is the Gram matrix of the lattice, and the rows of `X` are the given dual vectors. -/

/-- Theorem 1.1: an orthonormal basis of a lattice isometric to `ℤ^m`, by a Las Vegas quantum program. -/
def Theorem_1_1 : Prop := ∃ P C, ∀ m ≥ 1, ∀ G : Square m, (∃ B : Square m, IsUnit B ∧ G = Bᵀ * B) → ∀ κ,
  let T := runningTime C m κ
  LasVegasCounted P κ G T T fun U : Square m => IsUnit U ∧ Uᵀ * G * U = 1

/-- Theorem 1.4 (a): a full-rank set in the dual lattice, of norm at most `12 m`, by a Las Vegas quantum program. -/
def Theorem_1_4a : Prop := ∃ P C, ∀ m ≥ 1, ∀ G : Square m, IsGramMatrix G → ∀ κ,
  let T := runningTime C m κ
  LasVegasCounted P κ G T T (IsShortDualSet G)

/-- Theorem 1.4 (b): given such vectors, the lattice point at distance less than `1/2` from `t`, if there is one; the
other output is `none`. The number of qubits is bounded like that of the steps. -/
def Theorem_1_4b : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G X : Square m) (ε : ℚ) (t : Fin m → ℚ),
  IsGramMatrix G → IsShortDualSet G X → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    let T := runningTime C m κ
    Returns P κ (G, X, ε, t) T T fun probability : Set (Option (Fin m → ℤ)) → ℝ =>
      probability {o | ∀ v ∈ o, squaredDistance G t v < 1 / 4} = 1 ∧
        ∀ v, squaredDistance G t v < 1 / 4 → (∀ v', squaredDistance G t v' < 1 / 4 → v' = v) ∧
          1 - ε ≤ probability {some v}

/-- Theorem 1.4 (c): given such vectors, a sample of the discrete Gaussian on the dual lattice. -/
def Theorem_1_4c : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G X : Square m) (ε : ℚ) (Sigma : Square m ℚ) (c : Fin m → ℚ),
  IsGramMatrix G → IsShortDualSet G X → 0 < ε → ε ≤ 1 / 2 → IsWideEnough G Sigma ε → ∀ κ,
    let T := runningTime C m κ
    Returns P κ (G, X, ε, Sigma, c) T T (Samples (gaussian G Sigma c) ε)

/-- Theorem 1.4 (d): given such vectors, the indecomposable unimodular summands. -/
def Theorem_1_4d : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G X : Square m) (ε : ℚ),
  IsGramMatrix G → IsShortDualSet G X → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    let T := runningTime C m κ
    Returns P κ (G, X, ε) T T (OneSided (AreUnimodularSummands G) (AreAllUnimodularSummands G) ε)

/-- Corollary 1.5, the Gaussian sampler: the Las Vegas program `A₀` computes an advice string from the Gram matrix
alone; given it, `A₁` samples as in Theorem 1.4 (c), in a time that does not count it. -/
def Corollary_1_5 : Prop := ∃ A₀ A₁ C, IsSampler A₀ A₁ (runningTime C) C IsWideEnough ∧
  ∀ m ≥ 1, ∀ G : Square m, IsGramMatrix G → ∀ κ, CircuitQubitsAtMost A₀ κ G (runningTime C m κ)

/-! ## Further theorems -/

/-- Remark 1.6 (b), first clause: for a scalar `Σ = s²` a condition on the width is a lower bound for `s`. (Width) is
the case `a = 4 ln(8/ε)`, `w = √(2π)`; the conditions of Parts 4 and 5 have the same form. So the least width is of
the order of `√m + √ln(1/ε)`. -/
def Remark_1_6b : Prop := ∀ m ≥ 1, ∀ (G : Square m) (widthSquared : ℚ) (a w : ℝ), IsGramMatrix G → 0 < widthSquared →
  0 < w → (IsWide G (widthSquared • 1) a w ↔ (√m + √a) / w ≤ √widthSquared)

end QL.P01

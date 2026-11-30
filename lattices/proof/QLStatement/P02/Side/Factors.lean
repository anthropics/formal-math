/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.PartOne

/-! TRUSTED. Paper 2, Part 1: two sentences on approximation factors at particular parameters. -/

public section

namespace QL.P02.End

open Common Real Matrix Crypto

/-- No assumption. P02 Remark 10.3, last clause. Under the hypotheses of Theorem 10.2 (with any constant `C₀ ≥ 1`; `q`
need not be a prime power; `N = 2^a`, `β² = bsq`), for `m ≤ (lg N + 2)^c` and `β ≥ 11 N m q^(d/m)`, we have `d < m`; `P`
solves SVP on module lattices within the factor of the theorem, given the Gram matrix and the matrix of `x` in `κ`
words, and `P'` solves Module-SIS, both in quasi-polynomial quantum time. -/
@[expose] def BothSolved (P P' : Prog Empty Empty) (T₀ : ℕ → ℕ → ℕ → ℕ → ℕ) (C C' : ℕ) : Prop :=
  ∀ c, ∃ e, ModuleSolutions P' T₀ C' c e ∧ ∀ (C₀ a d m q bsq : ℕ) (δ : ℚ), let n := 2 ^ a * d
    1 ≤ C₀ → 2 ≤ n → 1 ≤ m → m ≤ (a + 2) ^ c → 1 ≤ q → 0 < δ → δ ≤ 1 → C₀ * √bsq * √(n * logb 2 n) ≤ q →
    11 * (2 ^ a : ℕ) * m * (q : ℝ) ^ (d / m : ℝ) ≤ √bsq → d < m ∧
    ∀ (κ : ℕ) (B : RatMatrix (d * 2 ^ a) (d * 2 ^ a)), 1 ≤ κ → HasIndependentColumns B → IsModuleLattice (2 ^ a) B →
      SolvesWithin P κ (Bᵀ * B, B⁻¹ * xMatrix (2 ^ a) _ * B) (2 ^ (a + 2) ^ e * (64 * κ) ^ C)
        fun y : List (Fin (d * 2 ^ a) → ℤ) => ∃ z ∈ y.head?,
          (SVP _ (C₀ * √bsq * √(n * logb 2 (n * m / δ)))).IsSolution B (B *ᵥ fun j => (z j : ℚ))

/-- No assumption. P02, after Corollary 11.2, and Overview, «Further results». For the least `q ≥ 2` with
`q² ≥ 2 ⌈2 n lg q⌉` and `m = ⌈2 n lg q⌉`, we have `q = Θ(√(n log n))`, and, with a collision finder, `P₁` (successive
minima) and `P₂` (CVP) reach the factor `O(n log n)` if `1/δ ≤ n^c`. -/
@[expose] def AjtaiFactor (C : ℕ) (P₁ P₂ : PolyOracleProgram) : Prop :=
  ∀ (n m q c : ℕ) [NeZero q] (δ : ℚ) (𝒪 : RandomFunction (SisInst n m q) fun _ => (Fin m → Bool) × (Fin m → Bool)),
    let γ := 6 * C * √(c + 8) * (n * logb 2 n)
    2 ≤ n → IsLeast {q : ℕ | 2 ≤ q ∧ 2 * ⌈2 * n * logb 2 q⌉₊ ≤ q ^ 2} q → m = ⌈2 * n * logb 2 q⌉₊ → 0 < δ → δ ≤ 1 →
    1 / δ ≤ n ^ c → δ ≤ 𝒪.success (Collision n m q) (uniformLaw _) →
    (√(2 * n * logb 2 n) ≤ q ∧ q ≤ 6 * √(n * logb 2 n)) ∧
      FindsMinima P₁ (m + ⌈1 / δ⌉₊) (n, m, q, δ) 𝒪 n γ (2⁻¹ ^ n) ∧
      FindsClosest P₂ (m + ⌈1 / δ⌉₊) (n, m, q, δ) 𝒪 (n - 1) γ (2⁻¹ ^ n)

end QL.P02.End

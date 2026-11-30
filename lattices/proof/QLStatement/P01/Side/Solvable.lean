/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Registers.Hiding
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! TRUSTED. Paper 1, Sections 1.4, 4, 31.1 and 31.6: the hypotheses and the numbers of [FIMSS14, Theorem 4.13]. The
cited theorem is neither proved nor assumed. -/

public section

namespace QL

open Matrix Real Ket Sieve

namespace FIMSS14

variable {G Y B : Type} [Group G] [Fintype Y] [DecidableEq Y] {ℓ : ℕ}

/-- `A' ◁ A`, and `A / A'` is elementary abelian of prime exponent at most `e`, or abelian of order at most `s`. -/
@[expose] def Factor (A A' : Subgroup G) (e s : ℕ) : Prop :=
  A' ≤ A ∧ ∃ _ : (A'.subgroupOf A).Normal,
    (∃ p n, p.Prime ∧ p ≤ e ∧ 0 < n ∧ Nonempty (Multiplicative (Fin n → ZMod p) ≃* A ⧸ A'.subgroupOf A)) ∨
      IsMulCommutative (A ⧸ A'.subgroupOf A) ∧ Nat.card (A ⧸ A'.subgroupOf A) ≤ s

/-- The hypotheses of [FIMSS14, Theorem 4.13] on the group `G`, its encoding `code` by words of length `ℓ` in two
letters, the series `S`, and the orbit of `Φ`, which `G` permutes (there Section 2.3); `H` is the stabilizer of `Φ`. -/
structure Applies (Δ : Representation G Y) (Φ : Y → ℂ) (H : Subgroup G) (code : G → Fin ℓ → B) (S : ℕ → Subgroup G)
    (len e s : ℕ) : Prop where
  solvable : Group.IsSolvable G
  binary : Nat.card B = 2
  unique : code.Injective
  top : S 0 = ⊤
  bot : S len = ⊥
  factor : ∀ i < len, Factor (S i) (S (i + 1)) e s
  unit : ∀ g, braket (Δ.act g *ᵥ Φ) (Δ.act g *ᵥ Φ) = 1
  orthogonal : ∀ g g', Δ.act g *ᵥ Φ ≠ Δ.act g' *ᵥ Φ → braket (Δ.act g *ᵥ Φ) (Δ.act g' *ᵥ Φ) = 0
  stabilizer : ∀ g, Δ.act g *ᵥ Φ = Φ ↔ g ∈ H

/-- The number `T = ((log |G| + e + 2^√(log s))^Ω(e) log(1/ε))^len` of the theorem, with `c e` for `Ω(e)`. -/
@[expose] noncomputable def copies (c order e s len : ℕ) (ε : ℝ) : ℝ :=
  ((logb 2 order + e + 2 ^ √(logb 2 s)) ^ (c * e) * logb 2 (1 / ε)) ^ len

/-- For every error `ε ≥ 2^(-poly ℓ)`, the number `2 T` of copies of the state and the number `poly(ℓ T)` of gates and
oracle calls are at most `x`; here `c` bounds the unnamed exponents. The `O(log |G|)` superpositions of the stabilizer
that give its generators (there after Definition 4.4) use the same copies and change only `c`. -/
@[expose] def Costs (c order ℓ e s len : ℕ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → logb 2 (1 / ε) ≤ (ℓ + 2) ^ c →
    2 * copies c order e s len ε ≤ x ∧ (ℓ * copies c order e s len ε + 2) ^ c ≤ x

end FIMSS14

/-- The conditions of Theorem 34.3 on `d`, `ν` and `a²`; with `ε = 1 / (16 n)`, a number of `O(ν)` bits, the errors of
`n` copies sum to at most `1/8`. -/
structure Pair.Accurate (r n d ν aSq : ℕ) : Prop where
  nine_le : 9 ≤ d
  a_pos : 0 < aSq
  width : 64 / 15 * log (13 * r * √(r + 2 * d)) ≤ π * aSq
  number : 8 * d * (r + 2 * d) * exp (π * aSq / 32) ≤ ν
  error : n * √(8 * r * ν * exp (-d)) ≤ 1 / 16
  bits : n ≤ 2 ^ ν

end QL

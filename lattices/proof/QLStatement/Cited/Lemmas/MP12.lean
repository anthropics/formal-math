/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Followed
public import QLStatement.Cited.Text.LWE.MP12Search

/-! TRUSTED. [MP12] Theorem 3.1 for `q = 2^e`, with explicit constants. -/

public section

namespace QL.MP12

open Common Cryptography Reg09 Real Filter

/-- The hypotheses. `ω` stands for `ω(√log n)`; the oracle is given `m` samples, and its advantage is at least
`(e + 1) / N`. The printed bound `α ≤ 1/ω(√log n)` is not needed, and `α' ≥ α` follows. -/
structure Setting (α α' ω : ℝ) (m e N : ℕ) : Prop where
  gap : 1 ≤ N
  rate : 0 < α
  slack : 1 ≤ ω
  tail : 16 * N * m * exp (-π * ω ^ 2) ≤ 1
  /-- `α' ≥ ω(√log n)/q` -/
  wide : ω / 2 ^ e ≤ α'
  /-- `α' ≥ α ω(√log n)²` -/
  noise : α * ω ^ 2 ≤ α'

/-- The probability of failure, for `γ = α'² - α²`, `κ` repetitions and samples with `P` binary digits. -/
@[expose] noncomputable def failure (γ ω : ℝ) (n m e P N κ : ℕ) : ℝ :=
  (n + 1) * (e + 1) * (64 * N * κ + 2) * exp (-κ) + 1 / 2 ^ κ +
    solverSamples n m e N κ * (1 / (2 ^ P * √γ) + 2 * exp (-π * (ω / 2) ^ 2))

/-- «With overwhelming probability», in the rank `n λ` (printed: `n λ = λ`): if `n`, `m`, `e`, `N` are polynomial,
`κ = λ`, `ω = ω(√log λ)` and the samples have enough digits, then the probability of failure is negligible, and
`Setting.tail` holds for large `λ`. -/
@[expose] def Overwhelming : Prop := ∀ (γ ω : ℕ → ℝ) (n m e P N : ℕ → ℕ), PolyBounded n → PolyBounded m →
  PolyBounded e → PolyBounded N → Tendsto (fun l : ℕ => ω l / √(log l)) atTop atTop →
  (∀ᶠ l in atTop, 2 ^ l ≤ 2 ^ P l * √(γ l)) →
    Crypto.Negligible (fun l => failure (γ l) (ω l) (n l) (m l) (e l) (P l) (N l) l) ∧
    ∀ᶠ l in atTop, 16 * N l * m l * exp (-π * ω l ^ 2) ≤ 1

/-- Nothing is assumed; only the case `q = 2^e` is stated. [MP12] Theorem 3.1: from worst-case search `LWE_(q,α)`
to average-case decision `LWE_(q,α')`. The program is given the rational number `γ = α'² - α² > 0`
and `N`, `κ` and the numbers of digits, `P` in its samples and `p` in those for the oracle; `α` is any real
number. It carries out the text `solver` (an answer of the oracle is read up to the size 4), the law of its output is
within `2^(-κ)` of that of the text, and with any such laws `W x` the secret is found. -/
@[expose] def SearchToDecision (A : PolyOracleProgram) : Prop :=
  A.Untold ∧ Overwhelming ∧ ∀ (n m e p P N κ : ℕ) (γ : ℚ),
    let t x := (solver (n := n) (m := m) (e := e) (p := p) (P := P) γ N κ x).answered putTest
  let u := n + m + e + p + P + N + κ
  (∀ x, A.Enacts u ((n, m, e, p, P, N, κ, γ), x) (fun _ => 4) (1 / 2 ^ κ) (t x)) ∧
  ∀ 𝒪 : RandomFunction _ fun _ => Bool,
    let Near x (μ : PMF _) := μ.totalVariation ((t x).party.call 𝒪) ≤ 1 / 2 ^ κ
    (∀ x, oracleAccess 𝒪 A u ((n, m, e, p, P, N, κ, γ), x) (Near x)) ∧
    ∀ α ω, 0 < γ → e ≤ p → p ≤ P → Setting α √(α ^ 2 + γ) ω m e N →
      (e + 1) / N ≤ |𝒪.signedAdvantage (lweTorus n m (2 ^ e) p √(α ^ 2 + γ)) (uniformLaw _)| →
      ∀ W, (∀ x, Near x (W x)) → ∀ s,
        1 - failure γ ω n m e P N κ - 1 / 2 ^ κ ≤ ((lweTorusAt _ (2 ^ e) P α s).bind W).prob {some s}

end QL.MP12

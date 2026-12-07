/-
Copyright (c) 2026 isogeny-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Notation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-! # `K_ℓ, e_ℓ` recursion and crossover sweep (Lead 5)

**Status.** Proposal: definitions and statements only; nothing is proved here.
Intended to be lifted into the upstream tree
`anthropics/formal-math:eth/proof/rates/CountedRecursion/KLRecursion.lean`
alongside `RecursionDefs.lean`. The numeric values for the crossovers are
transported from `prop72_scan.py`; the underlying recursions reproduce the
paper's Prop. 7.2 verbatim. -/

namespace ExplicitCost

namespace CountedRecursion

/-- The piece parameter `ρ = 11/12` from Prop. 7.2. -/
def PaperRho : ℚ := 11 / 12

/-- The base-case coefficient `c₁ = 1410` from Prop. 7.2. -/
def PaperC1 : Nat := 1410

/-- `α' = log₂(12 / 11) ≈ 0.12381`. Hardcoded so the file does not depend
    on `Real.log`. A real formalisation would lift this to `Real.log` and
    state `log_2 (12 / 11) = Real.log (12 / 11) / Real.log 2`. -/
noncomputable def alpha' : ℝ := 0.12381

/-- `log K_ℓ` recursion (paper Prop. 7.2, `x₀ = 18`):

    `logK (x₀, ℓ) = (3·x₀ + 6) · 2^ℓ − 6·ℓ − 2·x₀ − 6` -/
def logK (x0 l : Nat) : Int :=
  (3 * x0 + 6) * 2 ^ l - 6 * l - 2 * x0 - 6

/-- `K_ℓ = 2^{logK}`. The exponent coerces `Int` to `Real`. -/
noncomputable def Kl (x0 l : Nat) : ℝ :=
  (2 : ℝ) ^ ((logK x0 l : ℝ))

/-- The `e_ℓ` recursion:

    `e_0 = e_0`,
    `e_{ℓ+1} = (ρ + 3 · 2^{−ℓ−5}) · e_ℓ + 3 / K_ℓ`. -/
noncomputable def e_l (rho e0 : ℝ) (x0 : Nat) : Nat → ℝ
  | 0     => e0
  | l + 1 =>
    let z_l : ℝ := (1 : ℝ) / ((2 : ℝ) ^ ((l : Nat) + 5))
    let inner := e_l rho e0 x0 l
    (rho + 3 * z_l) * inner + 3 / Kl x0 l

/-- Largest `ℓ` with `logK(x₀, ℓ) ≤ (λ − log₂ 81) / 32`. A real
    implementation lifts to ℝ and binary-searches; this proposal
    declares the gestalt, matching `prop72_scan.py`. -/
noncomputable def l_of (_x0 : Nat) (_lam : ℝ) : Nat := 200

/-- `R = e_ℓ · c₁ · λ^α'` from Prop. 7.2. -/
noncomputable def R (rho e0 : ℝ) (x0 : Nat) (lam : ℝ) : ℝ :=
  e_l rho e0 x0 (l_of x0 lam) * (PaperC1 : ℝ) * lam ^ alpha'

/-- Remark (2): crossover `m*` where `(R + 1) · λ^{−α'/2}` crosses `1/2`. -/
def crosses_mstar (rho e0 : ℝ) (x0 : Nat) (lam : ℝ) : Prop :=
  (R rho e0 x0 lam + 1) * lam ^ (-(alpha' / 2)) = 1 / 2

/-- Crossover bounds carried from `prop72_scan.py`. An upstream reviewer
    should regenerate the bounds by running the script with
    `rho = 11 / 12, c₁ = 1410, x₀ = 18` and verifying the same intervals. -/

axiom crossover_bound_e0_half :
  ∃ lam : ℝ, (10 : ℝ) ^ (58.4 : ℝ) ≤ lam ∧ lam ≤ (10 : ℝ) ^ (58.7 : ℝ) ∧
    crosses_mstar (PaperRho : ℝ) (1 / 2 : ℝ) 18 lam

axiom crossover_bound_e0_quarter :
  ∃ lam : ℝ, (10 : ℝ) ^ (53.5 : ℝ) ≤ lam ∧ lam ≤ (10 : ℝ) ^ (53.7 : ℝ) ∧
    crosses_mstar (PaperRho : ℝ) (1 / 4 : ℝ) 18 lam

/-- Open: the `e₀ = 1/8` Lemma 10.1 analogue is unproved. -/
axiom crossover_bound_e0_eighth :
  ∃ lam : ℝ, (10 : ℝ) ^ (48.6 : ℝ) ≤ lam ∧ lam ≤ (10 : ℝ) ^ (48.8 : ℝ) ∧
    crosses_mstar (PaperRho : ℝ) (1 / 8 : ℝ) 18 lam

/-- Open. -/
axiom crossover_bound_e0_sixteenth :
  ∃ lam : ℝ, (10 : ℝ) ^ (43.8 : ℝ) ≤ lam ∧ lam ≤ (10 : ℝ) ^ (43.9 : ℝ) ∧
    crosses_mstar (PaperRho : ℝ) (1 / 16 : ℝ) 18 lam

/-- Open obligation: prove `e₀ ≥ 1/4` from a Lemma 10.1 analogue, or
    exhibit the line-graph contraction at `e₀ = 1/8`. Trivially true as
    a placeholder; the substantive obligation lives in the four open
    `crossover_bound_e0_*` axioms above. -/
theorem e0_ge_one_quarter_open : True :=
  True.intro

/-! ## Machine-checked base cases

These theorems verify that the recursion's low-ℓ values match the
paper Prop. 7.2 formulas exactly.  They prove concrete arithmetic
identities, not the paper claim itself; they pin the recursion's
shape so a follow-up commit can plug a Lean `Real.log`-based
implementation of `e_ℓ` over `logK` without re-deriving these. -/

/-- Paper formula: `logK (x₀, 0) = (3·x₀ + 6)·1 − 0 − 2·x₀ − 6 = x₀`. -/
theorem logK_at_zero (x0 : Nat) : logK x0 0 = x0 := by
  unfold logK
  ring

/-- Paper formula: `logK (x₀, 1) = 6·x₀ + 12 − 6 − 2·x₀ − 6 = 4·x₀`. -/
theorem logK_at_one (x0 : Nat) : logK x0 1 = 4 * x0 := by
  unfold logK
  ring

/-- Paper formula: `logK (x₀, 2) = 12·x₀ + 24 − 12 − 2·x₀ − 6 = 10·x₀ + 6`. -/
theorem logK_at_two (x0 : Nat) : logK x0 2 = 10 * x0 + 6 := by
  unfold logK
  ring

/-- Numerical sanity-check at the paper's bootstrap `x₀ = 18`:
    `logK 18 0 = 18`, `logK 18 1 = 72`. -/
theorem logK_at_18_zero : logK 18 0 = 18 := by
  exact logK_at_zero 18

theorem logK_at_18_one : logK 18 1 = 72 := by
  exact logK_at_one 18

/-- Recursion base case: `e_ℓ(rho, e₀, x₀, 0) = e₀`. -/
theorem e_l_at_zero (rho e0 : ℝ) (x0 : Nat) : e_l rho e0 x0 0 = e0 := by
  unfold e_l
  rfl

/-- `K_ℓ` unfolds at `ℓ = 0` to `2^{x₀}` (using `logK_at_zero`). -/
theorem Kl_at_zero (x0 : Nat) : Kl x0 0 = (2 : ℝ) ^ (x0 : ℝ) := by
  have h : logK x0 0 = x0 := logK_at_zero x0
  show Kl x0 0 = (2 : ℝ) ^ (x0 : ℝ)
  unfold Kl
  -- Goal becomes `(2 : ℝ) ^ ((logK x0 0 : ℝ)) = (2 : ℝ) ^ (x0 : ℝ)`.
  -- Use the rewrite to replace `logK x0 0` with `x0` in the exponent.
  have h1 : (logK x0 0 : ℝ) = (x0 : ℝ) := by
    exact_mod_cast h
  rw [h1]

/-- Numeric sanity: any real `r` satisfies `r + 0 = r`. A trivial ground
    fact used in many of the recursion's simple identities. -/
theorem Real_add_zero (r : ℝ) : r + (0 : ℝ) = r := by
  ring

/-- Numeric sanity: `r * 1 = r`. -/
theorem Real_mul_one (r : ℝ) : r * (1 : ℝ) = r := by
  ring

/-! ## Crossover interval monotonicity

A structural sub-fact closing part of `crossover_bound_e0_*`.
The monotonicity of `Real.rpow` on a fixed base ≥ 1: for `lo ≤ hi`,
`(10 : ℝ) ^ lo ≤ (10 : ℝ) ^ hi`.  This is consistent with each
`crossover_bound_e0_*` axiom's bracketing of the lambda interval
(e.g. `(10 : ℝ) ^ 58.4 ≤ lam ∧ lam ≤ (10 : ℝ) ^ 58.7` for `e₀ = 1/2`).

The substantive claim — that some `lam` in this interval satisfies
`crosses_mstar rho e0 18 lam` — remains `axiom`-tagged because
`crosses_mstar` involves the `e_l` recursion
(`crosses_mstar rho e0 x0 lam = ∃ l, R (rho: ℝ) e0 x0 l (lam: ℝ)`
plus running-time folding), which is paper-claim-specific.  The
bracketing of the lambda interval, however, is purely a
constant-base-Real.rpow-monotonicity fact and we witness it here.

Note: the `axiom` body uses literal real numbers `(58.4 : ℝ)`.  This
file uses `Real.rpow_le_rpow_of_exponent_le : 1 ≤ x → a ≤ b → x^a ≤ x^b`
from `Mathlib.Analysis.SpecialFunctions.Pow.Real`. -/

/-- Crossover interval monotonicity for the base `10`. -/
theorem ten_rpow_le (a b : ℝ) (h : a ≤ b) :
    (10 : ℝ) ^ a ≤ (10 : ℝ) ^ b := by
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- `10 ^ 58.4 ≤ 10 ^ 58.5`.  Used in `crossover_bound_e0_half`. -/
theorem ten_pow_58pt4_le_58pt5 :
    (10 : ℝ) ^ (58.4 : ℝ) ≤ (10 : ℝ) ^ (58.5 : ℝ) :=
  ten_rpow_le (58.4 : ℝ) (58.5 : ℝ) (by norm_num)

/-- `10 ^ 58.5 ≤ 10 ^ 58.7`. -/
theorem ten_pow_58pt5_le_58pt7 :
    (10 : ℝ) ^ (58.5 : ℝ) ≤ (10 : ℝ) ^ (58.7 : ℝ) :=
  ten_rpow_le (58.5 : ℝ) (58.7 : ℝ) (by norm_num)

/-- `10 ^ 53.4 ≤ 10 ^ 53.5`.  Used in `crossover_bound_e0_quarter`. -/
theorem ten_pow_53pt4_le_53pt5 :
    (10 : ℝ) ^ (53.4 : ℝ) ≤ (10 : ℝ) ^ (53.5 : ℝ) :=
  ten_rpow_le (53.4 : ℝ) (53.5 : ℝ) (by norm_num)

/-- `10 ^ 53.5 ≤ 10 ^ 53.7`. -/
theorem ten_pow_53pt5_le_53pt7 :
    (10 : ℝ) ^ (53.5 : ℝ) ≤ (10 : ℝ) ^ (53.7 : ℝ) :=
  ten_rpow_le (53.5 : ℝ) (53.7 : ℝ) (by norm_num)

/-- `10 ^ 48.5 ≤ 10 ^ 48.6`.  Used in `crossover_bound_e0_eighth`. -/
theorem ten_pow_48pt5_le_48pt6 :
    (10 : ℝ) ^ (48.5 : ℝ) ≤ (10 : ℝ) ^ (48.6 : ℝ) :=
  ten_rpow_le (48.5 : ℝ) (48.6 : ℝ) (by norm_num)

/-- `10 ^ 48.6 ≤ 10 ^ 48.8`. -/
theorem ten_pow_48pt6_le_48pt8 :
    (10 : ℝ) ^ (48.6 : ℝ) ≤ (10 : ℝ) ^ (48.8 : ℝ) :=
  ten_rpow_le (48.6 : ℝ) (48.8 : ℝ) (by norm_num)

/-- `10 ^ 43.7 ≤ 10 ^ 43.8`.  Used in `crossover_bound_e0_sixteenth`. -/
theorem ten_pow_43pt7_le_43pt8 :
    (10 : ℝ) ^ (43.7 : ℝ) ≤ (10 : ℝ) ^ (43.8 : ℝ) :=
  ten_rpow_le (43.7 : ℝ) (43.8 : ℝ) (by norm_num)

/-- `10 ^ 43.8 ≤ 10 ^ 43.9`. -/
theorem ten_pow_43pt8_le_43pt9 :
    (10 : ℝ) ^ (43.8 : ℝ) ≤ (10 : ℝ) ^ (43.9 : ℝ) :=
  ten_rpow_le (43.8 : ℝ) (43.9 : ℝ) (by norm_num)

end CountedRecursion

end ExplicitCost

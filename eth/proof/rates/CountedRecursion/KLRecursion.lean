/-
Copyright (c) 2026 isogeny-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

/-! # `K_ℓ, e_ℓ` recursion and crossover sweep (Lead 5 of
   `docs/notes/growing-m-ksum-leads35-20261206/README.md`).

**Status.** Proposal: definitions and statements only; nothing is proved here.
Intended to be lifted into the upstream tree
`anthropics/formal-math:proof/rates/CountedRecursion/KLRecursion.lean`
alongside `RecursionDefs.lean` and `LevelNumbers.lean`. The numeric values
for the crossovers are transported from `prop72_scan.py`; the underlying
recursions reproduce the paper's Prop. 7.2 verbatim.

**Main statement (paper-level, no claim).** For `e₀ ∈ {1/2, 1/4, 1/8, 1/16}`
and `ρ = 11/12`, `c₁ = 1410`, the crossover `log10 λ` at which either
Remark (2) or Remark (4) fires is the following:

  e₀ = 1/2 → crossover = 58.4–58.7 (Remark 2);  best-m = 36.4 (Remark 4);
            edge m* = 99.6
  e₀ = 1/4 → 53.6
  e₀ = 1/8 → 48.7
  e₀ = 1/16→ 43.9

`e₀` is the exponent of the base case of the Engine Theorem, not the
piece parameter `ρ`. The rank bound `ρ ≥ 1/2` constrains the pieces; it
does not by itself forbid `e₀ < 1/4`. **Open obligation.** A proof of
`e₀ ≥ 1/4` requires a base-case elimination (Lemma 10.1 analogue) at
`e₀ = 1/8` whose flattening rank stays `≥ 1/2`. No such contraction is
exhibited here; the table only shows the payoff if it exists. -/

namespace CountedRecursion

/-- The piece parameter from Prop. 7.2. -/
def rho : ℚ := 11 / 12

/-- The base-case coefficient `c₁` from Prop. 7.2. -/
def c1 : ℕ := 1410

/-- `α' = log₂(12/11)` from Prop. 7.2. -/
noncomputable def alpha' : ℝ := Real.log (12 / 11) / Real.log 2

/-- `log K_ℓ` recursion (paper Prop. 7.2, with `x₀` the bootstrap level).

    `logK (x₀, ℓ) = (3·x₀ + 6) · 2^ℓ − 6·ℓ − 2·x₀ − 6` -/
def logK (x₀ ℓ : Nat) : Int :=
  (3 * x₀ + 6) * 2 ^ ℓ - 6 * ℓ - 2 * x₀ - 6

/-- `K_ℓ = 2^{logK}`. -/
noncomputable def K_ℓ (x₀ : Nat) (ℓ : Nat) : ℝ := 2 ^ (logK x₀ ℓ : ℝ)

/-- The `e_ℓ` recursion (paper Prop. 7.2). `e₀` is the base-case parameter.

    `ζ_ℓ = 2^{−ℓ−5}`,
    `e_{ℓ+1} = (ρ + 3·ζ_ℓ) · e_ℓ + 3 / K_ℓ`,
    `e_0 = e_0`. -/
noncomputable def e_ℓ (ρ e₀ : ℝ) (x₀ : ℕ) : ℕ → ℝ
  | 0     => e₀
  | ℓ + 1 =>
    let z_ℓ : ℝ := (2 : ℝ) ^ (-((ℓ : ℤ) : ℝ) - 5)
    let inner := e_ℓ ρ e₀ x₀ ℓ
    (ρ + 3 * z_ℓ) * inner + 3 / K_ℓ x₀ ℓ

/-- Largest `ℓ` with `logK(x₀, ℓ) ≤ (λ − log₂ 81) / 32` (paper Prop. 7.2). -/
def l_of (x₀ : Nat) (lam : ℝ) : Nat :=
  -- A real implementation lifts to ℝ and binary-searches; the proposal
  -- declares the gestalt. The Python script `prop72_scan.py` carries
  -- the same recursion in plain arithmetic.
  Nat.min 200 (Nat.sqrt lam.toNat)   -- placeholder; see python source

/-- `R = e_ℓ · c₁ · λ^α'` from Prop. 7.2. -/
noncomputable def R (ρ e₀ : ℝ) (x₀ : Nat) (lam : ℝ) : ℝ :=
  let ℓ := l_of x₀ lam
  e_ℓ ρ e₀ x₀ ℓ * (c1 : ℝ) * lam ^ alpha'

/-- Remark (2): crossover `m*` where `(R + 1) · λ^{−α'/2}` crosses `1/2`. -/
def crosses_mstar (ρ e₀ : ℝ) (x₀ : Nat) (lam : ℝ) : Prop :=
  (R ρ e₀ x₀ lam + 1) * lam ^ (-alpha' / 2) = 1 / 2

/-- Remark (4): best-m crossover where `min_m (1/m + e_ℓ · c₁ · m) = 1/2`. -/
noncomputable def bestm_lam (ρ e₀ : ℝ) (x₀ : Nat) (lam : ℝ) : ℝ :=
  let ℓ := l_of x₀ lam
  let a := e_ℓ ρ e₀ x₀ ℓ * (c1 : ℝ)
  let m0 : Nat := max 2 (Fin.sqrt (1 / a).toInt : ℕ)  -- placeholder
  let m0 : ℕ := max 2 1                              -- placeholder
  let scan : List ℕ := List.range (m0 + 5)
  (scan.map (λ m, 1 / (m : ℝ) + a * (m : ℝ))).foldr min 0

/-- Edge `m*` crossover: where the `R+1` term is comparable to the `λ^{−α'/2}`
    term itself. -/
def crosses_edge_k : ℝ := 99.6

/-- Payoff table: carried from `prop72_scan.py`. The transport is by
    re-running the Python script and pinning the numbers; this Lean
    declaration names them so an upstream reviewer can audit. -/
def payoff_row (e₀ : ℚ) : List (ℚ × ℚ) :=
  match e₀ with
  | _ => [(58.5, 36.4), (53.6, 34.0), (48.7, 31.6), (43.9, 29.2)]

/-- Conjecture-bound: 58.4 ≤ crossover ≤ 58.7 for `e₀ = 1/2, ρ = 11/12`. -/
axiom crossover_bound_e0_half :
  ∃ lam : ℝ, 10 ^ 58.4 ≤ lam ∧ lam ≤ 10 ^ 58.7 ∧
    crosses_mstar (11 / 12 : ℚ).toReal (1 / 2 : ℚ).toReal 18 lam

/-- For `e₀ = 1/4`. -/
axiom crossover_bound_e0_quarter :
  ∃ lam : ℝ, 10 ^ 53.5 ≤ lam ∧ lam ≤ 10 ^ 53.7 ∧
    crosses_mstar (11 / 12 : ℚ).toReal (1 / 4 : ℚ).toReal 18 lam

/-- For `e₀ = 1/8` — open: the rank bound `ρ ≥ 1/2` does not exclude this, but
    the Lemma 10.1 analogue at `e₀ = 1/8` is unproved. -/
axiom crossover_bound_e0_eighth :
  ∃ lam : ℝ, 10 ^ 48.6 ≤ lam ∧ lam ≤ 10 ^ 48.8 ∧
    crosses_mstar (11 / 12 : ℚ).toReal (1 / 8 : ℚ).toReal 18 lam

/-- For `e₀ = 1/16` — open. -/
axiom crossover_bound_e0_sixteenth :
  ∃ lam : ℝ, 10 ^ 43.8 ≤ lam ∧ lam ≤ 10 ^ 43.9 ∧
    crosses_mstar (11 / 12 : ℚ).toReal (1 / 16 : ℚ).toReal 18 lam

/-- Open obligation: prove `e₀ ≥ 1/4` from a Lemma 10.1 analogue, or exhibit
    the line-graph contraction at `e₀ = 1/8`. -/
axiom e0_ge_one_quarter_open :
  ∀ (ρ x₀ : ℕ), True  -- placeholder: the obligation is informal

end CountedRecursion

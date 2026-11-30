/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.GIVP
public import QLStatement.Base.Tie.Run.Untold
public import QLStatement.Base.Routines.Quick
public import QLStatement.Cited.Text.LWE.MP13
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperDefs.Common.Lattices

/-! TRUSTED. [MP13, Theorem 3.8] (Micciancio and Peikert, «Hardness of SIS and LWE with small parameters»), with
explicit constants. -/

public section

namespace QL.MP13

open Common Real
open Euclid (smoothingParameter)

/-- The hypotheses of the theorem: `(q/β)^c ≥ n` (for `q ≥ β n^a` take `c ≥ 1/a`); the oracle finds `z ≠ 0` with
`A z = 0`, `‖z‖ ≤ β`, `‖z‖_∞ ≤ β_∞` with probability at least `δ`; `T ≥ n τ / δ`, where `τ` is the number of the
divisors of `q` up to `β_∞`. -/
structure Setting (n m q : ℕ) [NeZero q] (β βi δ : ℝ) (c T : ℕ)
    (𝒪 : RandomFunction (Matrix (Fin n) (Fin m) (ZMod q)) fun _ => Fin m → ℤ) : Prop where
  n_pos : 1 ≤ n
  β_pos : 0 < β
  gap : n * β ^ c ≤ q ^ c
  δ_pos : 0 < δ
  success : δ ≤ 𝒪.success (SISIn n m q {z | √(∑ j, z j ^ 2 : ℤ) ≤ β ∧ ∀ j, |(z j : ℝ)| ≤ βi}) (uniformLaw _)
  tries : n * (q.divisors.filter (· ≤ ⌊βi⌋₊)).card ≤ T * δ

/-- The number in the bound for the time; it is polynomial in `n`, `m` and `T` for constant `c`. -/
@[expose] def scale (n m c T : ℕ) : ℕ := (n + m + T + 2) ^ (c + 1)

/-- `γ = 26 max {1, β β_∞ / q} β √n` -/
@[expose] noncomputable def factor (n q : ℕ) (β βi : ℝ) : ℝ := 26 * max 1 (β * βi / q) * (β * √n)

/-- Nothing is assumed; any stateless oracle; the bound says something only from `n` about 7,600 for small numbers
(`c = 1`, `T = n`, `m = n + 1`), about 36,000 for `c = 2`, `T = n³`. `P` is given `c` and `T`, and executes the text
`everyDivisor`: it finds the candidates for the divisor `d` of Lemma 3.6 by calls of the oracle (a step that is not
printed) and runs the printed reduction for each. It reduces `SIVP^η_γ`, for `η = η_ε` and every `ε ≥ 2^(-n)`, to
`S`-collision finding; it fails with probability at most `u^40 (ε + 0.9^n)`, `u = scale n m c T`. Hence it solves `SIVP`
within `γ √(ln(2n(1 + 1/ε))/π)`. -/
@[expose] def Reduces (P : PolyOracleProgram) : Prop := P.Untold ∧ ∃ _ : Draw.Reals, Draw.Reals.Quick ∧
  ∀ (n m q : ℕ) [NeZero q] (β βi δ : ℝ) c T 𝒪, Setting n m q β βi δ c T 𝒪 → ∀ B : RatMatrix n n,
    HasIndependentColumns B → let p : Par := ⟨n, m, q, ⌊β ^ 2⌋₊, ⌊βi⌋₊, 1, c, T⟩
  P.Executes (scale n m c T) ((n, m, q, p.b2, p.bi, c, T), B) (fun _ => p.bd) (everyDivisor p B) ∧
  ∀ ε : ℝ, 2⁻¹ ^ n ≤ ε →
    P.Runs (scale n m c T) ((n, m, q, p.b2, p.bi, c, T), B) 𝒪.spec ⊤ ⊤ fun μ =>
      1 - scale n m c T ^ 40 * (ε + 0.9 ^ n) ≤ (GIVP n (factor n q β βi) (smoothingParameter ε)).wins B μ ∧
      1 - scale n m c T ^ 40 * (ε + 0.9 ^ n) ≤ (SIVP n (factor n q β βi * √(log (2 * n * (1 + 1 / ε)) / π))).wins B μ

end QL.MP13

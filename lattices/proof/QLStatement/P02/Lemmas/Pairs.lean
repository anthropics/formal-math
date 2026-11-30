/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Chance
public import QLStatement.P02.Lemmas.Notions
public import QLStatement.P02.Lemmas.Steps
public import QLStatement.P02.Text.TwoRuns

/-! TRUSTED; no machine here. Paper 2: primal-dual pairs; the numbers and the output of Algorithm 17.3, with real
numbers; the set `ℰ` in the proof of Proposition 17.4. -/

public section

namespace QL.P02.Rand

open Real Matrix End MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

variable {n : ℕ}

/-- P02 Definition 17.1, first sentence: `(u; w_1, …, w_n)` is a primal-dual pair for `Λ`. -/
structure PrimalDual (Λ : Submodule ℤ (Vec (Fin n))) (u : Vec (Fin n)) (w : Fin n → Vec (Fin n)) : Prop where
  ne : u ≠ 0
  mem : u ∈ Λ
  indep : LinearIndependent ℝ w
  dual : ∀ i, w i ∈ Euclid.dual Λ

/-- The constant `C` of Theorem 17.2. -/
@[expose] def cPair : ℕ := 2 ^ 18

/-- `ε = (δ/n)^C` -/
@[expose] noncomputable def epsOf (n : ℕ) (δ : ℚ) : ℝ := (δ / n) ^ cPair

/-- `ε' = (1 + ε)^(n²) - 1` -/
@[expose] noncomputable def epsSq (n : ℕ) (δ : ℚ) : ℝ := (1 + epsOf n δ) ^ (n ^ 2) - 1

/-- The numbers of Algorithm 17.3 and Proposition 17.4, with `g g_* ≥ 1`, which holds if some bounded pair exists. -/
structure PairParams (n : ℕ) (δ g g' P η : ℚ) : Prop extends Range n δ where
  pos : 0 < g
  pos' : 0 < g'
  one_le : 1 ≤ g * g'
  le_pow : g * g' ≤ 2 ^ n
  le_P : 16 * √n * g' ≤ P
  P_le : P ≤ 32 * √n * g'
  le_eta : integerSmoothing (epsOf n δ) ≤ η
  eta_le : η ≤ 2 * integerSmoothing (epsOf n δ)

open Pointwise in
/-- The set `ℰ` of the eligible lattices `ℒ` for which `S⁻¹ ℒ` contains `n` linearly independent vectors of norm at most
`1.1 g_*`. -/
@[expose] def certified (n : ℕ) (g' : ℚ) : Set (IMat n) := {H | Eligible H ∧ ∃ u : Fin n → Vec (Fin n),
  IsFull ((dilation n : ℝ)⁻¹ • Euclid.latI H) u ∧ ∀ i, ‖u i‖ ≤ 1.1 * g'}

/-- `Υ = ln (s⁺/s)` for `s⁺ = max {s, P η̂ ‖B̃‖}`. -/
@[expose] noncomputable def ups (P η : ℚ) (B : List (QVec n)) (s : ℚ) : ℝ :=
  log (max (s : ℝ) (P * η * Euclid.maxGramSchmidtNorm (fam B)) / s)

open Classical in
/-- The matrix that is returned in step 3. -/
@[expose] noncomputable def tailMat (Υ σ : ℝ) (B : List (QVec n)) (r : Output n) : RMat n :=
  if r.2.isSome ∧ ‖σ⁻¹ • (r.1.map Rat.cast : RMat n) - 1‖ ≤ 0.4 then
    Υ • (((projL B).map Rat.cast : RMat n) * scoreAt σ r.1) else 0

/-- P02 Algorithm 17.3: the distribution of the output, with real numbers. -/
@[expose] noncomputable def pairTrial (ask : IMat n → PMF (Option (QVec n × (Fin n → QVec n)))) (g g' P η : ℚ)
    (B : List (QVec n)) (s : ℚ) :
    Measure (TrialOut n) :=
  let run := probeLaw (validPair (exact n) ask g g') (hatB (2 * g) P η B) s
  let Υ := ups P η B s
  (2⁻¹ : ℝ≥0∞) • ((run s).map fun r => ((0, headVec (2 * g) (projL B) s r.vec) : TrialOut n)).toMeasure +
    (2⁻¹ : ℝ≥0∞) • (volume.restrict (Set.Icc (0 : ℝ) 1)).bind fun t =>
      ((run (s * exp (t * Υ))).map fun r => ((tailMat Υ (s * exp (t * Υ)) B r.out, none) : TrialOut n)).toMeasure

end QL.P02.Rand

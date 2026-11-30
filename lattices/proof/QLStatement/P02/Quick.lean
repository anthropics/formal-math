/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Quick
public import QLStatement.P02.Text.Two
public import QLStatement.Base.Routines.Chain

/-! TRUSTED. Paper 2, Fact A.1 (b): the methods that approximate real numbers take polynomial time. The reductions of
paper 2 force this by their own time; paper 3 uses the clauses where it writes larger circuits. -/

public section

namespace QL.P02

open Real

/-- On the arguments of the trials: `ε, δ ∈ (0, 1]`, `|t| ≤ 1` and `n, m, ρ ≥ 1`. -/
structure Reals.Quick [R : Reals] : Prop where
  eta : letI := R.eta; QuickApp (fun ε : Set.Ioc (0 : ℚ) 1 => √(log (2.001 / ε.1) / π)) (·.1)
  root : letI := R.root; QuickSqrt
  width : letI := R.width; QuickApp (fun x : {x : ℚ × ℚ // |x.2| ≤ 1} => exp (x.1.2 * (log x.1.1 / 2))) (·.1)
  cutoff : letI := R.cutoff
    QuickApp (fun x : {x : ℕ × ℕ × ℚ × ℚ // 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ x.2.2.1 ∈ Set.Ioc 0 1 ∧ 1 ≤ x.2.2.2} =>
      log (x.1.1 * x.1.2.1 * (log x.1.2.2.2 / 2 + 1) / x.1.2.2.1)) (·.1)
  wide : letI := R.wide; QuickApp (fun ρ : ℚ => π * log ρ) id
  narrow : letI := R.narrow; QuickApp (fun _ : Unit => 2 * π) id

/-- The logarithms of Part 2. -/
structure Rand.Logs.Quick [L : Rand.Logs] : Prop where
  ln : letI := L.ln; QuickLog
  omega : letI := L.omega; QuickApp (fun τ : ℚ => (max 0 (1 - |logb 2 τ|) : ℝ)) id

/-- The sums of the series of Part 3. -/
@[expose] def Prep.Series.Quick [S : Prep.Series] : Prop :=
  letI := S.mass; QuickApp (fun x : ℚ × ℚ × ℕ => Prep.mass x.1 x.2.1 x.2.2) id

end QL.P02

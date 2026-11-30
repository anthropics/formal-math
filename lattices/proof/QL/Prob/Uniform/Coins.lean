/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Prob.Pmf.Uniform
public import Mathlib.Data.List.SplitLengths
public import QL.Prob.Pmf.TwoSteps
public import PaperDefs.Common.Programs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.ZMod.ValMinAbs

/-! # Uniform bit strings -/

public section

namespace QL.Cryptography

open PMF

variable {m n : ℕ} {r : List Bool}

theorem mem_support_fair (b : Bool) : b ∈ fair.support := mem_support_uniformOfFintype b

theorem coins_eq_samples (n : ℕ) : coins n = fair.samples n := by
  induction n with
  | zero => exact fair.samples_zero.symm
  | succ n ih => rw [coins, ih, samples_succ]

theorem coins_eq_uniform (n : ℕ) : coins n = (PMF.uniformOfFintype (Fin n → Bool)).map List.ofFn :=
  (coins_eq_samples n).trans (samples_uniform n)

theorem mem_support_coins : r ∈ (coins n).support ↔ r.length = n := by
  simp only [coins_eq_samples, mem_support_samples, mem_support_fair, implies_true, and_true]

theorem length_of_mem_coins (h : r ∈ (coins n).support) : r.length = n := mem_support_coins.1 h

theorem coins_add (m n : ℕ) : coins (m + n) = (coins m).bind fun r => (coins n).map (r ++ ·) := by
  simp only [coins_eq_samples, samples_add]

end QL.Cryptography

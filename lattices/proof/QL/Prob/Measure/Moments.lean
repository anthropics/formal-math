/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Means of polynomials -/

public section

namespace QL

open MeasureTheory Polynomial Set

/-- The integral of a polynomial, for a measure with all moments. -/
@[expose] noncomputable def polyMean {μ : Measure ℝ} (h : ∀ p : ℝ[X], Integrable (fun x => p.eval x) μ) :
    ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x, p.eval x ∂μ
  map_add' p q := by simpa using integral_add (h p) (h q)
  map_smul' c p := by simpa using integral_const_mul ..

end QL

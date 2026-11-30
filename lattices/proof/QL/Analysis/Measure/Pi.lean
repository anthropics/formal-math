/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import QL.Tactic.Small

/-! # Product measures, one coordinate at a time -/

public section

namespace MeasureTheory

variable {n : ℕ}

theorem measurePreserving_cons {α : Type*} [MeasurableSpace α] (μ : Fin (n + 1) → Measure α)
    [∀ i, SigmaFinite (μ i)] : MeasurePreserving (fun x : α × (Fin n → α) => (Fin.cons x.1 x.2 : Fin (n + 1) → α))
      ((μ 0).prod (Measure.pi fun i => μ i.succ)) (Measure.pi μ) := by
  simpa [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv] using (measurePreserving_piFinSuccAbove μ 0).symm

/-- Tensorization: a property of measures holds for all powers of `μ` if it passes from `ν` to the linear images of
`μ ⊗ ν`. -/
theorem Measure.pi_induction {μ : Measure ℝ} [SigmaFinite μ] {P : ∀ n, Measure (Fin n → ℝ) → Prop}
    (zero : P 0 (.dirac 0)) (step : ∀ n (ν : Measure (Fin n → ℝ)) [SigmaFinite ν] ν' (e : ℝ × (Fin n → ℝ) →ₗ[ℝ] _),
      MeasurePreserving e (μ.prod ν) ν' → P n ν → P (n + 1) ν') (n : ℕ) : P n (.pi fun _ => μ) := by
  induction n with
  | zero => rwa [Measure.pi_of_empty _ 0]
  | succ n ih => exact step n _ _ (Fin.consLinearEquiv ℝ fun _ => ℝ).toLinearMap (measurePreserving_cons fun _ => μ) ih

end MeasureTheory

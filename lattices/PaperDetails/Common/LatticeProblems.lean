/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P02

/-! The problems SVP, CVP, unique SVP, SMP, SAP, Hermite-SVP and BDD for lattices of rank `n` in `ℚ^d`. -/

@[expose] public section

namespace QL.Common

open Euclid (successiveMinimum)

variable (n : ℕ) (γ : ℝ) (d : ℕ)

/-- `SVP_γ` in `ℚ^d`. For `n ≥ 1`. -/
def SVPIn : Search (RatMatrix d n) fun _ => RatVector d :=
  ⟨HasIndependentColumns, fun B v => toSpace v ∈ latticeOf B ∧ v ≠ 0 ∧
    ‖toSpace v‖ ≤ γ * successiveMinimum (latticeOf B) 1⟩

/-- `CVP_γ` in `ℚ^d` -/
def CVPIn : Search (RatMatrix d n × RatVector d) fun _ => RatVector d :=
  ⟨fun x => HasIndependentColumns x.1, fun x v => toSpace v ∈ latticeOf x.1 ∧ ‖toSpace v - toSpace x.2‖ ≤
    γ * Metric.infDist (toSpace x.2) (latticeOf x.1)⟩

/-- `uSVP_γ` in `ℚ^d` -/
def uSVPIn : Search (RatMatrix d n) fun _ => RatVector d :=
  ⟨fun B => HasIndependentColumns B ∧ γ * successiveMinimum (latticeOf B) 1 < successiveMinimum (latticeOf B) 2,
    (SVPIn n 1 d).IsSolution⟩

/-- `SMP_γ` in `ℚ^d` -/
def SMPIn : Search (RatMatrix d n) fun _ => Fin n → RatVector d :=
  ⟨HasIndependentColumns, fun B v => AreIndependentLatticeVectors B v ∧
    ∀ i, ‖toSpace (v i)‖ ≤ γ * successiveMinimum (latticeOf B) (i + 1)⟩

/-- `SAP_γ` in `ℚ^d` -/
def SAPIn : Search (RatMatrix d n × List (RatVector d)) fun _ => RatVector d :=
  let S (l : List (RatVector d)) : Set (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (toSpace '' {v | v ∈ l})
  ⟨fun x => HasIndependentColumns x.1 ∧ ¬(latticeOf x.1 : Set _) ⊆ S x.2,
    fun x v => toSpace v ∈ (latticeOf x.1 : Set _) \ S x.2 ∧
    ∀ y ∈ (latticeOf x.1 : Set _) \ S x.2, ‖toSpace v‖ ≤ γ * ‖y‖⟩

/-- Hermite-SVP in `ℚ^d`. For `n ≥ 1`. -/
def HSVPIn : Search (RatMatrix d n) fun _ => RatVector d :=
  ⟨HasIndependentColumns, fun B v => toSpace v ∈ latticeOf B ∧ v ≠ 0 ∧
    ‖toSpace v‖ ≤ γ * Euclid.normalizedDet (latticeOf B)⟩

/-- `BDD_γ` in `ℚ^d`. For `n ≥ 1`. -/
def BDDIn : Search (RatMatrix d n × RatVector d) fun _ => RatVector d :=
  ⟨fun x => HasIndependentColumns x.1 ∧ Metric.infDist (toSpace x.2) (latticeOf x.1) <
    γ * successiveMinimum (latticeOf x.1) 1, (CVPIn n 1 d).IsSolution⟩

end QL.Common

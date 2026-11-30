/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.CircuitAdvice

/-! # Runs from the state `|0⟩` as advice are the runs without advice -/

public section

namespace QL.Common

variable {G G' : Type} [Gates G] [Gates G'] {C : QuantumCircuit G}

theorem QuantumCircuit.sum_single_blank (x : List Bool) :
    ∑ u, Pi.single (C.join x [] u) (C.blank.1 u) = (Pi.single (C.join x [] 0) 1 : _ → ℂ) := by
  rw [Finset.sum_eq_single 0 (fun u _ ne => ?_) (by simp)]
  · simp [blank]
  · rw [show C.blank.1 u = 0 from Pi.single_eq_of_ne ne _, Pi.single_zero]

variable [Gates.Matrices G]

@[simp] theorem QuantumCircuit.probFrom_blank : C.probFrom C.blank = C.prob := by
  funext x y
  rw [probFrom, sum_single_blank, prob]

@[simp] theorem QuantumCircuit.lawFrom_blank : C.lawFrom C.blank = C.law := by
  funext x
  rw [lawFrom, probFrom_blank, law]

variable [Gates.Matrices G']

@[simp] theorem Template.finalFrom_blank (T : Template G') : T.finalFrom C C.blank 0 = T.final C := by
  refine congrArg (List.foldl _ · _) (funext fun p => ?_)
  simp [QuantumCircuit.blank, Pi.single_apply, Finset.prod_boole, Prod.ext_iff, funext_iff, ite_and]

@[simp] theorem Template.probFrom_blank (T : Template G') : T.probFrom C C.blank = T.prob C := by
  funext y
  rw [probFrom, finalFrom_blank, prob]

@[simp] theorem QuantumCircuit.specFrom_blank : C.specFrom C.blank G' = C.spec G' := by
  funext T
  simp only [specFrom, Template.outcomes, Template.probFrom_blank, spec]

end QL.Common

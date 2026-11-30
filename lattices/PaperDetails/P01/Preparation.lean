/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import PaperDetails.P01.ZeroError
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Multiset.Sort

/-! # Paper 1, details: the measurement of a prepared superposition (Convention A.9) -/

@[expose] public section

namespace QL

open Crypto Matrix

variable {G : Type} [Gates G] [Gates.Matrices G]

open Classical in
/-- `C` is applied to `|0⟩` and the low qubits are measured: the probability of a vector in `S`. -/
noncomputable def measuredProbability {a κ m : ℕ} (C : List (Placed (a + wordBits * κ * m) G)) (S : Set (Fin m → ℤ)) :
    ℝ :=
  ∑ x : BitVec a, ∑ y : BitVec (wordBits * κ * m), if registerValue y ∈ S then ‖circuitOperator C (x ++ y) 0‖ ^ 2 else 0

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.State.Weight

/-! # Uncomputation: the distance before the last step -/

public section

namespace QL.Ket

open Crypto Crypto.Quantum Matrix

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Compute, use the result, uncompute: the distance before the last step. -/
theorem knorm_conj_sub {C : Matrix A A ℂ} (hC : IsUnitary C) (T : Matrix A A ℂ) (v w : A → ℂ) :
    knorm ((Cᴴ * T * C) *ᵥ v - w) = knorm (T *ᵥ C *ᵥ v - C *ᵥ w) := by
  rw [← knorm_mulVec_of_isometry _ hC, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_eq_one_comm.1 hC, Matrix.one_mul, ← mulVec_mulVec]

end QL.Ket

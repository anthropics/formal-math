/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices

/-! Paper 1: the automorphism `ζ ↦ ζ⁻¹` of `S[X]/(X^N + 1)`. -/

@[expose] public section

namespace QL.Negacyclic

open Polynomial

variable {S : Type} [CommRing S] {N : ℕ}

/-- `ζ^N = -1` -/
theorem zeta_pow_card : zeta S N ^ N = -1 := by
  have h := AdjoinRoot.eval₂_root (X ^ N + 1 : S[X])
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The evaluation at a root `z` of `X^N + 1`. -/
noncomputable def eval {A : Type} [Ring A] {N : ℕ} {z : A} (S : Type) [CommRing S] [Algebra S A] (hz : z ^ N = -1) :
    Negacyclic S N →ₐ[S] A :=
  Ideal.Quotient.liftₐ (Ideal.span {(X ^ N + 1 : S[X])}) (aeval z) fun _ h => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
    simp [hz]

variable [NeZero N]

/-- The automorphism `f ↦ f̄` with `ζ̄ = ζ⁻¹ = ζ^(2N-1)`. -/
noncomputable def conjugate : Negacyclic S N →ₐ[S] Negacyclic S N :=
  eval S (z := zeta S N ^ (2 * N - 1)) (by
    have : Odd (2 * N - 1) := ⟨N - 1, by have := NeZero.pos N; omega⟩
    rw [pow_right_comm, zeta_pow_card, this.neg_one_pow])

end QL.Negacyclic

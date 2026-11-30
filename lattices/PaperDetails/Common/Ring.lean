/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import Mathlib.Data.ZMod.ValMinAbs

/-! The elements of `S[X]/(X^N + 1)` are determined by their coefficients; matrices over this ring as matrices that act
on coefficients. -/

@[expose] public section

namespace QL.Negacyclic

open Polynomial

variable {S ι : Type} [CommRing S] {N : ℕ} [NeZero N]

/-- An element is determined by its coefficients. -/
theorem coefficients_injective : Function.Injective (coefficients : Negacyclic S N → Fin N → S) := by
  intro a b h
  refine (AdjoinRoot.mk_leftInverse (monic S N)).injective (Polynomial.ext fun j => ?_)
  by_cases hj : j < N
  · exact congrFun h ⟨j, hj⟩
  · have coeff_eq_zero (c : Negacyclic S N) : (AdjoinRoot.modByMonicHom (monic S N) c).coeff j = 0 := by
      induction c using AdjoinRoot.induction_on with
      | ih p =>
        nontriviality S
        refine coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt p (monic S N)).trans_le ?_)
        rw [← C_1, degree_X_pow_add_C (NeZero.pos N)]
        exact_mod_cast not_lt.1 hj
    rw [coeff_eq_zero, coeff_eq_zero]

/-- Over a finite ring there are finitely many elements. -/
noncomputable instance [Fintype S] : Fintype (Negacyclic S N) := .ofInjective coefficients coefficients_injective

/-- A matrix over `S[X]/(X^N + 1)` as a matrix over `S` that acts on coefficients. -/
noncomputable def expand {κ : Type} (M : Matrix ι κ (Negacyclic S N)) : Matrix (ι × Fin N) (κ × Fin N) S :=
  .of fun p l => coefficients (M p.1 l.1 * zeta S N ^ (l.2 : ℕ)) p.2

end QL.Negacyclic

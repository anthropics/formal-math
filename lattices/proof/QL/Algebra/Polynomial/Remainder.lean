/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import QL.Tactic.Small

/-! # Classes modulo a polynomial -/

public section

open Polynomial

variable {R : Type} [CommRing R] {f : R[X]}

namespace AdjoinRoot

theorem mk_modByMonic (f a : R[X]) : mk f (a %ₘ f) = mk f a := by
  conv_rhs => rw [← modByMonic_add_div a f]
  simp

end AdjoinRoot

namespace Polynomial

/-- One step of the division by `q`: the next coefficient `c` is brought down and the leading term is removed. -/
@[expose] noncomputable def divStep (q r : R[X]) (c : R) : R[X] :=
  r * X + C c - C ((r * X + C c).coeff q.natDegree) * q

theorem divStep_modByMonic (hf : f.Monic) (p : R[X]) (c : R) : divStep f (p %ₘ f) c = (p * X + C c) %ₘ f := by
  nontriviality R
  have low : (divStep f (p %ₘ f) c).degree < f.degree := by
    rw [degree_eq_natDegree hf.ne_zero, degree_lt_iff_coeff_zero]
    intro k hk
    rw [divStep, coeff_sub, coeff_C_mul]
    obtain rfl | hk := hk.eq_or_lt
    · simp [hf]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hk)
    have rest : (p %ₘ f).degree < k := (degree_modByMonic_lt p hf).trans_le (degree_le_of_natDegree_le (by omega))
    simp [coeff_eq_zero_of_natDegree_lt hk, coeff_eq_zero_of_degree_lt rest]
  rw [← (modByMonic_eq_self_iff hf).2 low]
  exact modByMonic_eq_of_dvd_sub hf (AdjoinRoot.mk_eq_mk.1 (by simp [divStep, AdjoinRoot.mk_modByMonic]))

theorem coeff_iterate_divX (p : R[X]) (k j : ℕ) : (divX^[k] p).coeff j = p.coeff (j + k) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', coeff_divX, ih, add_right_comm, add_assoc]

end Polynomial

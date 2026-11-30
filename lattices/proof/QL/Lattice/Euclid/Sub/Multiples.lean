/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Sublattices
import QL.Lattice.Euclid.Sub.Primitive

/-! # The points of a lattice as multiples of primitive vectors -/

public section

namespace QL.Euclid

open Submodule
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : Submodule ℤ E}

/-- If multiples of two primitive vectors agree, then the factors divide each other. -/
private theorem dvd_of_smul_eq {u w : E} {j k : ℕ} (hu : IsPrim M u) (hw : IsPrim M w)
    (eq : (j + 1 : ℝ) • u = (k + 1 : ℝ) • w) : k + 1 ∣ j + 1 := by
  have multiple : (k + 1 : ℝ) • w ∈ linearSpan (span ℤ {u}) :=
    eq ▸ smul_mem _ _ (subset_span (mem_span_singleton_self _))
  obtain ⟨a, rfl⟩ := mem_span_singleton.1 (hu.2.mem _ hw.mem ((smul_mem_iff _ (by positivity)).1 multiple))
  rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul] at eq
  exact Int.natCast_dvd_natCast.1 ⟨a, mod_cast smul_left_injective ℝ hu.1 eq⟩

variable [FiniteDimensional ℝ E]

private theorem exists_smul_eq (hM : IsDiscreteLattice M) {y : E} (mem : y ∈ M) (ne_zero : y ≠ 0) :
    ∃ (u : E) (j : ℕ), IsPrim M u ∧ (j + 1 : ℝ) • u = y := by
  obtain ⟨u, ⟨u_ne, sat⟩, m, m_ne, rfl⟩ := hM.exists_isPrim mem ne_zero
  have unit : IsUnit m.sign := Int.isUnit_iff_natAbs_eq.2 (Int.natAbs_sign_of_ne_zero m_ne)
  refine ⟨m.sign • u, m.natAbs - 1, ⟨unit.smul_eq_zero.not.2 u_ne, (span_singleton_smul_eq unit u).symm ▸ sat⟩, ?_⟩
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Int.natAbs_pos.2 m_ne), Nat.cast_smul_eq_nsmul,
    ← natCast_zsmul, smul_smul, mul_comm, Int.sign_mul_natAbs]

/-- Every nonzero point is `j u` for a unique integer `j ≥ 1` and a unique primitive `u`. -/
theorem IsDiscreteLattice.tsum_ne_zero (hM : IsDiscreteLattice M) (f : E → ℝ≥0∞) :
    ∑' y : {y // y ∈ M ∧ y ≠ 0}, f y = ∑' u : {u // IsPrim M u}, ∑' j : ℕ, f ((j + 1 : ℝ) • u.1) := by
  have factor_ne (j : ℕ) : (j + 1 : ℝ) ≠ 0 := by positivity
  have mem (u : {u // IsPrim M u}) (j : ℕ) : (j + 1 : ℝ) • u.1 ∈ M := by
    rw [← Nat.cast_succ, Nat.cast_smul_eq_nsmul]
    exact nsmul_mem u.2.mem _
  let multiple (p : {u // IsPrim M u} × ℕ) : {y // y ∈ M ∧ y ≠ 0} :=
    ⟨(p.2 + 1 : ℝ) • p.1.1, mem p.1 p.2, smul_ne_zero (factor_ne _) p.1.2.1⟩
  have injective : Function.Injective multiple := by
    rintro ⟨u, j⟩ ⟨w, k⟩ eq
    replace eq : (j + 1 : ℝ) • u.1 = (k + 1 : ℝ) • w.1 := congrArg Subtype.val eq
    obtain rfl : j = k :=
      Nat.succ_injective (Nat.dvd_antisymm (dvd_of_smul_eq w.2 u.2 eq.symm) (dvd_of_smul_eq u.2 w.2 eq))
    rw [Subtype.ext (smul_right_injective E (factor_ne j) eq)]
  have surjective : Function.Surjective multiple := by
    rintro ⟨y, mem, ne_zero⟩
    obtain ⟨u, j, prim, eq⟩ := exists_smul_eq hM mem ne_zero
    exact ⟨(⟨u, prim⟩, j), Subtype.ext eq⟩
  rw [← ENNReal.tsum_prod]
  exact ((Equiv.ofBijective multiple ⟨injective, surjective⟩).tsum_eq fun y => f y).symm

end QL.Euclid

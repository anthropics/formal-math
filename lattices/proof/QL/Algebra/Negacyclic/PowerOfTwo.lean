/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algebra.Negacyclic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import QL.Algebra.RootsOfUnity

/-! # The ring `ℤ[X]/(X^N + 1)` is a domain if `N` is a power of two -/

public section

namespace QL.Negacyclic

open Polynomial

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- For `N` a power of two, `X^N + 1` is irreducible over `ℚ`. -/
theorem irreducible_rat {a : ℕ} : Irreducible (X ^ 2 ^ a + 1 : ℚ[X]) :=
  cyclotomic_two_pow ℚ a ▸ cyclotomic.irreducible_rat (by positivity)

omit [NeZero N] in
/-- An endomorphism of a rational vector space with `φ ^ 2 ^ a = -1` makes it a space over a field of degree `2 ^ a`. -/
theorem dvd_finrank {a : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V] (φ : Module.End ℚ V)
    (h : φ ^ 2 ^ a = -1) : 2 ^ a ∣ Module.finrank ℚ V := by
  have := Fact.mk (irreducible_rat (a := a))
  let : Module (Negacyclic ℚ (2 ^ a)) V := Module.compHom V (eval ℚ h).toRingHom
  have : IsScalarTower ℚ (Negacyclic ℚ (2 ^ a)) V := ⟨fun c r v => congrArg (· v) (map_smul (eval ℚ h) c r)⟩
  exact Dvd.intro _
    (finrank_eq (S := ℚ) (N := 2 ^ a) ▸ Module.finrank_mul_finrank ℚ (Negacyclic ℚ (2 ^ a)) V)

/-- For `N` a power of two, `ℚ[X]/(X^N + 1)` is a field. -/
theorem isField_rat {N : ℕ} [NeZero N] (hN : ∃ a, N = 2 ^ a) : IsField (Negacyclic ℚ N) := by
  obtain ⟨a, rfl⟩ := hN
  have := Fact.mk (irreducible_rat (a := a))
  exact Field.toIsField _

theorem isDomain_int (hN : ∃ a, N = 2 ^ a) : IsDomain (Negacyclic ℤ N) :=
  have := (isField_rat hN).isDomain
  (map_injective (f := Int.castRingHom ℚ) Int.cast_injective).isDomain _

/-- A nonzero element of `R` is a unit of `R ⊗ K` for every field `K` of characteristic zero. -/
theorem isUnit_map (hN : ∃ a, N = 2 ^ a) (K : Type) [Field K] [CharZero K] {a : Negacyclic ℤ N} (ha : a ≠ 0) :
    IsUnit (map (Int.castRingHom K) a) := by
  obtain ⟨b, hb⟩ := (isField_rat hN).mul_inv_cancel
    ((map_ne_zero_iff _ (map_injective (f := Int.castRingHom ℚ) Int.cast_injective)).2 ha)
  have e : map (Int.castRingHom K) a = map (Rat.castHom K) (map (Int.castRingHom ℚ) a) := ext fun j => by simp
  rw [e]
  exact (IsUnit.of_mul_eq_one b hb).map _

end QL.Negacyclic

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algebra.Circle.Torsion
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # Characters of finite abelian groups with values in `ℝ/ℤ` -/

public section

namespace QL

/-- The characters of `ℤ_o` are the maps `x ↦ s x / o`. -/
theorem exists_char_zmod {o : ℕ} [NeZero o] (χ : ZMod o →+ UnitAddCircle) :
    ∃ s, ∀ x, χ x = ZMod.toAddCircle (s * x) := by
  obtain ⟨s, hs⟩ := mem_range_toAddCircle (o := o) (t := χ 1) (by simp [← map_nsmul])
  refine ⟨s, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [mul_comm, ← zsmul_eq_mul, map_zsmul, hs, ← map_zsmul, zsmul_one]

/-- The characters of a product of cyclic groups are the pairings with its elements. -/
theorem exists_char_eq_sum {κ : Type} [Fintype κ] {o : κ → ℕ} [∀ k, NeZero (o k)]
    (χ : (∀ k, ZMod (o k)) →+ UnitAddCircle) :
    ∃ s : ∀ k, ZMod (o k), ∀ x, χ x = ∑ k, ZMod.toAddCircle (s k * x k) := by
  classical
  choose s hs using fun k => exists_char_zmod (χ.comp (.single (fun k => ZMod (o k)) k))
  exact ⟨s, fun x => by simp [← hs, ← map_sum, Finset.univ_sum_single]⟩

open Matrix in
/-- The characters of `ℤ_q^k`, pulled back along a map `lab` onto this group. -/
theorem existsUnique_character {k q : ℕ} {G : Type} [AddCommGroup G] [NeZero q] {lab : G →+ (Fin k → ZMod q)}
    (surj : Function.Surjective lab) {χ : G →+ UnitAddCircle} (ker : ∀ g, lab g = 0 → χ g = 0) :
    ∃! s : Fin k → ZMod q, ∀ g, χ g = ZMod.toAddCircle (lab g ⬝ᵥ s) := by
  obtain ⟨s, hs⟩ := exists_char_eq_sum (lab.liftOfSurjective surj ⟨χ, ker⟩)
  have value (g) : χ g = ZMod.toAddCircle (lab g ⬝ᵥ s) := by
    simpa [dotProduct, mul_comm] using hs (lab g)
  refine ⟨s, value, fun s' h => funext fun j => ZMod.toAddCircle_injective q ?_⟩
  obtain ⟨y, hy⟩ := surj (Pi.single j 1)
  simpa [hy] using (h y).symm.trans (value y)

end QL

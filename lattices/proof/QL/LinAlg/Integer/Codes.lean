/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Codes
import QL.LinAlg.Matrix.Cast

/-! # Preimages in `ℤ^ι` of subgroups of `(ℤ/q)^ι`; dual codes -/

public section

namespace QL.Codes

open Matrix

variable {ι κ : Type} {q : ℕ} {C : AddSubgroup (ι → ZMod q)} {x : ι → ℤ}

theorem mem_preimage : x ∈ preimage C ↔ castVec (Int.castRingHom (ZMod q)) x ∈ C := Iff.rfl

theorem smul_mem_preimage (C : AddSubgroup (ι → ZMod q)) (x : ι → ℤ) : (q : ℤ) • x ∈ preimage C := by
  rw [mem_preimage, castVec_smul]
  simp

theorem index_preimage (C : AddSubgroup (ι → ZMod q)) : (preimage C).toAddSubgroup.index = C.index :=
  C.index_comap_of_surjective (f := (castVec (Int.castRingHom (ZMod q))).toAddMonoidHom)
    (castVec_surjective (ZMod.ringHom_surjective (Int.castRingHom (ZMod q))))

/-- The vectors over the column space of `A mod q` form `A ℤ^κ + q ℤ^ι`. -/
theorem mem_preimage_range [Fintype κ] (A : Matrix ι κ ℤ) :
    x ∈ preimage (A.map (Int.castRingHom (ZMod q))).mulVecLin.range.toAddSubgroup ↔
      ∃ s k, x = A *ᵥ s + (q : ℤ) • k := by
  refine ⟨fun ⟨u, hu⟩ => ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := castVec_surjective (ZMod.ringHom_surjective (Int.castRingHom (ZMod q))) u
    choose k hk using fun i =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun ((castVec_mulVec _ A s).trans hu) i)
    exact ⟨s, k, funext fun i => sub_eq_iff_eq_add'.1 (hk i)⟩
  · rintro ⟨s, k, rfl⟩
    exact add_mem (mem_preimage.2 ⟨_, (castVec_mulVec _ A s).symm⟩) (smul_mem_preimage _ k)

/-! ## Dual codes -/

variable {m : ℕ}

theorem mem_preimage_dualCode {C : Code q m} {z : Fin m → ℤ} :
    z ∈ preimage (dualCode C) ↔ ∀ x ∈ preimage C, (q : ℤ) ∣ z ⬝ᵥ x :=
  (castVec_surjective (ZMod.ringHom_surjective (Int.castRingHom (ZMod q)))).forall.trans <| forall₂_congr fun x _ =>
    (castVec_dotProduct _ x z).congr_left.trans (dotProduct_comm x z ▸ ZMod.intCast_zmod_eq_zero_iff_dvd ..)

theorem single_mem_preimage (C : Code q m) (i : Fin m) : Pi.single i (q : ℤ) ∈ preimage C := by
  simpa [← Pi.single_smul] using smul_mem_preimage C (Pi.single i 1)

/-- Over every field: `y` has integral products with `C + qℤ^m` if and only if `q y` lies in `C^⊥ + qℤ^m`. -/
theorem integral_iff [NeZero q] {F : Type} [Field F] [CharZero F] {C : Code q m} {y : Fin m → F} :
    (∀ x ∈ preimage C, ∃ w : ℤ, y ⬝ᵥ castVec (Int.castRingHom F) x = w) ↔
      ∃ z ∈ preimage (dualCode C), castVec (Int.castRingHom F) z = (q : F) • y := by
  have dvd_iff {z : Fin m → ℤ} (hz : castVec (Int.castRingHom F) z = (q : F) • y) (x : Fin m → ℤ) :
      (q : ℤ) ∣ z ⬝ᵥ x ↔ ∃ w : ℤ, y ⬝ᵥ castVec (Int.castRingHom F) x = w := by
    refine exists_congr fun w => ?_
    rw [← mul_right_inj' (NeZero.natCast_ne q F), ← smul_eq_mul (q : F), ← smul_dotProduct, ← hz, castVec_dotProduct,
      eq_intCast]
    norm_cast
  refine ⟨fun integral => ?_, fun ⟨z, hz, z_eq⟩ x hx => (dvd_iff z_eq x).1 (mem_preimage_dualCode.1 hz x hx)⟩
  choose z hz using fun i => integral _ (single_mem_preimage C i)
  have z_eq : castVec (Int.castRingHom F) z = (q : F) • y := by
    ext i
    simpa [castVec_single, mul_comm] using (hz i).symm
  exact ⟨z, mem_preimage_dualCode.2 fun x hx => (dvd_iff z_eq x).2 (integral x hx), z_eq⟩

end QL.Codes

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Vectors
public import PaperDetails.Common.Saturated
public import QL.Tactic.Small
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-! # Vectors and matrices under a ring homomorphism

The vector is `castVec f x`, the matrix `M.map f`. The casts of integers and of rational numbers are the cases
`Int.castRingHom R` and `Rat.castHom K`. -/

public section

variable {ι κ : Type*}

namespace QL

open Matrix

variable {A B C : Type*} [Ring A] [Ring B] [Ring C] (f : A →+* B)

@[simp] theorem castVec_apply (x : ι → A) (i : ι) : castVec f x i = f (x i) := rfl

@[simp] theorem castVec_id (x : ι → A) : castVec (.id A) x = x := rfl

theorem castVec_castVec (g : B →+* C) (x : ι → A) : castVec g (castVec f x) = castVec (g.comp f) x := rfl

theorem castVec_intCast (f : A →+* B) (z : ι → ℤ) :
    castVec f (castVec (Int.castRingHom A) z) = castVec (Int.castRingHom B) z := funext fun _ => map_intCast f _

theorem castVec_smul (c : A) (x : ι → A) : castVec f (c • x) = f c • castVec f x := funext fun _ => map_mul f ..

theorem castVec_single [DecidableEq ι] (i : ι) (c : A) : castVec f (Pi.single i c) = Pi.single i (f c) :=
  funext (Pi.apply_single (fun _ => f) (fun _ => map_zero f) i c)

theorem castVec_dotProduct [Fintype ι] (x y : ι → A) : castVec f x ⬝ᵥ castVec f y = f (x ⬝ᵥ y) :=
  (f.map_dotProduct x y).symm

theorem castVec_mulVec [Fintype κ] (M : Matrix ι κ A) (x : κ → A) : castVec f (M *ᵥ x) = M.map f *ᵥ castVec f x :=
  funext (f.map_mulVec M x)

theorem castVec_vecMul [Fintype ι] (x : ι → A) (M : Matrix ι κ A) : castVec f (x ᵥ* M) = castVec f x ᵥ* M.map f :=
  funext (f.map_vecMul M x)

variable {f}

theorem castVec_injective (hf : Function.Injective f) : Function.Injective (castVec (ι := ι) f) := hf.comp_left

theorem castVec_surjective (hf : Function.Surjective f) : Function.Surjective (castVec (ι := ι) f) := hf.comp_left

end QL

namespace Matrix

theorem map_smul_ringHom {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B) (c : A) (M : Matrix ι κ A) :
    (c • M).map f = f c • M.map f := ext fun _ _ => map_mul f ..

theorem map_intCast_map {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (M : Matrix ι κ ℤ) :
    (M.map (Int.castRingHom A)).map f = M.map (Int.castRingHom B) := ext fun _ _ => map_intCast f _

theorem map_num_intCast (M : Matrix ι κ ℤ) : (M.map (Int.castRingHom ℚ)).map Rat.num = M :=
  ext fun _ _ => Rat.num_intCast _

theorem linearIndependent_row_map_intCast {K : Type*} [Field K] [CharZero K] [Finite κ] {M : Matrix ι κ ℤ} :
    LinearIndependent K (M.map (Int.castRingHom K)).row ↔ LinearIndependent ℤ M.row :=
  linearIndependent_algebraMap_comp_iff (S := K) (v := M.row)

variable {R S K L : Type*} [CommRing R] [CommRing S] [Field K] [Field L] [Fintype ι] [DecidableEq ι]

theorem det_map_ringHom (f : R →+* S) (M : Matrix ι ι R) : (M.map f).det = f M.det := (f.map_det M).symm

theorem det_map_ne_zero {f : R →+* S} (hf : Function.Injective f) {M : Matrix ι ι R} :
    (M.map f).det ≠ 0 ↔ M.det ≠ 0 := by
  rw [det_map_ringHom, map_ne_zero_iff f hf]

theorem isUnit_det_map (f : R →+* S) {M : Matrix ι ι R} (h : IsUnit M.det) : IsUnit (M.map f).det :=
  det_map_ringHom f M ▸ h.map f

theorem isUnit_det_map_iff (f : K →+* L) {M : Matrix ι ι K} : IsUnit (M.map f).det ↔ IsUnit M.det := by
  rw [det_map_ringHom, isUnit_map_iff]

theorem map_pow_eq_neg_one (f : R →+* S) {X : Matrix ι ι R} {N : ℕ} (hX : X ^ N = -1) : X.map f ^ N = -1 :=
  (map_pow f.mapMatrix X N).symm.trans (by rw [hX, map_neg, map_one])

theorem inv_map_eq_smul_adjugate (f : R →+* K) (M : Matrix ι ι R) : (M.map f)⁻¹ = (f M.det)⁻¹ • M.adjugate.map f := by
  rw [inv_def, Ring.inverse_eq_inv', det_map_ringHom]
  exact congrArg _ (f.map_adjugate M).symm

theorem inv_map_ringHom (f : K →+* L) (M : Matrix ι ι K) : (M.map f)⁻¹ = M⁻¹.map f := by
  rw [inv_map_eq_smul_adjugate, inv_def, Ring.inverse_eq_inv', map_smul_ringHom, map_inv₀]

/-- A matrix is invertible if and only if it is so over every residue field. -/
theorem isUnit_iff_forall_map {P : Type*} {F : P → Type*} [∀ p, Field (F p)] (g : ∀ p, R →+* F p)
    (unit : ∀ x, (∀ p, g p x ≠ 0) → IsUnit x) {A : Matrix ι ι R} : IsUnit A ↔ ∀ p, IsUnit (A.map (g p)) :=
  ⟨fun h p => h.map (g p).mapMatrix, fun h => (isUnit_iff_isUnit_det A).2 (unit _ fun p =>
    det_map_ringHom (g p) A ▸ ((isUnit_iff_isUnit_det _).1 (h p)).ne_zero)⟩

end Matrix

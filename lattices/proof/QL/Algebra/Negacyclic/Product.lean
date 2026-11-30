/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algebra.Negacyclic.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Norm.Transitivity
import QL.Algebra.Basis.Table

/-! # Products in `S[X]/(X^N + 1)`; the matrix of a multiplication -/

public section

namespace QL.Negacyclic

open Matrix

variable {S T ι κ : Type} [CommRing S] [CommRing T] {N : ℕ} [NeZero N]

/-- Multiplication by a power of `ζ` permutes the coefficients up to sign. -/
theorem coefficients_zeta_pow_mul (a : Negacyclic S N) (i j : Fin N) :
    coefficients (zeta S N ^ (i : ℕ) * a) j = if i ≤ j then coefficients a (j - i) else -coefficients a (j - i) := by
  have power (l : Fin N) : powCoef (i + l) j = if l = j - i then if i ≤ j then 1 else -1 else 0 := by
    simp only [powCoef_of_lt j (show i + l < 2 * N by omega), Fin.ext_iff]
    by_cases h : i ≤ j
    · rw [Fin.sub_val_of_le h]
      grind
    · rw [Fin.coe_sub_iff_lt.2 (not_le.1 h)]
      grind
  conv_lhs => rw [eq_sum a, Finset.mul_sum, map_sum]
  simp [← pow_add, coefficients_pow, power]

/-- Multiplication by `ζ` permutes the coefficients cyclically and changes the sign of one. -/
theorem coefficients_zeta_mul (a : Negacyclic S N) (j : Fin N) :
    coefficients (zeta S N * a) j = if j = 0 then -coefficients a (j - 1) else coefficients a (j - 1) := by
  obtain rfl | h := (NeZero.one_le : 1 ≤ N).eq_or_lt
  · have hx : zeta S 1 = -1 := by simpa using zeta_pow_card (S := S) (N := 1)
    simp [hx, Subsingleton.elim j 0]
  · have h1 : ((1 : Fin N) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt h]
    have := coefficients_zeta_pow_mul a 1 j
    rw [h1, pow_one] at this
    have e : 1 ≤ j ↔ ¬j = 0 := by rw [Fin.le_def, h1, Fin.ext_iff, Fin.val_zero]; omega
    simp [this, e]

theorem coefficients_mul (a b : Negacyclic S N) (j : Fin N) :
    coefficients (a * b) j = ∑ i, if i ≤ j then coefficients a i * coefficients b (j - i)
    else -(coefficients a i * coefficients b (j - i)) := by
  conv_lhs => rw [eq_sum a, Finset.sum_mul, map_sum]
  simp [coefficients_zeta_pow_mul]

/-- The matrix of the multiplication by an element. -/
noncomputable abbrev rot : Negacyclic S N →ₐ[S] Matrix (Fin N) (Fin N) S := Algebra.leftMulMatrix (basis S N)

theorem rot_eq (a : Negacyclic S N) (j l : Fin N) : rot a j l = coefficients (a * zeta S N ^ (l : ℕ)) j := by
  rw [rot, Algebra.leftMulMatrix_eq_repr_mul, basis_repr, basis_apply]

theorem rot_apply (a : Negacyclic S N) (j l : Fin N) :
    rot a j l = if l ≤ j then coefficients a (j - l) else -coefficients a (j - l) := by
  rw [rot_eq, mul_comm, coefficients_zeta_pow_mul]

theorem rot_mulVec (a b : Negacyclic S N) : rot a *ᵥ coefficients b = coefficients (a * b) :=
  Algebra.leftMulMatrix_mulVec_repr (basis S N) a b

theorem rot_map (f : S →+* T) (a : Negacyclic S N) : rot (map f a) = (rot a).map f := by
  ext j l
  simp [rot_apply, apply_ite f]

theorem norm_eq_det_rot (a : Negacyclic S N) : Algebra.norm S a = (rot a).det :=
  Algebra.norm_eq_matrix_det (basis S N) a

theorem trace_eq (a : Negacyclic S N) : Algebra.trace S (Negacyclic S N) a = N * coefficients a 0 := by
  simp [Algebra.trace_eq_matrix_trace (basis S N), ← rot.eq_1, Matrix.trace, rot_apply]

/-- The inverse (zero for a non-unit) is the first column of the inverse of the matrix of multiplication. -/
theorem coefficients_inverse (a : Negacyclic S N) : coefficients (Ring.inverse a) = (rot a)⁻¹ *ᵥ Pi.single 0 1 :=
  coefficients_one (S := S) (N := N) ▸ equivFun_inverse (basis S N) a

/-! ## Matrices over the ring -/

theorem expand_apply (M : Matrix ι κ (Negacyclic S N)) (p l) : expand M p l = rot (M p.1 l.1) p.2 l.2 :=
  (rot_eq ..).symm

theorem expand_map (f : S →+* T) (M : Matrix ι κ (Negacyclic S N)) : expand (M.map (map f)) = (expand M).map f := by
  ext p l
  simp [expand_apply, rot_map]

theorem expand_mulVec [Fintype κ] (M : Matrix ι κ (Negacyclic S N)) (v : κ → Negacyclic S N) :
    expand M *ᵥ rowsEquiv v = rowsEquiv (M *ᵥ v) := by
  ext p
  simp [mulVec, dotProduct, Fintype.sum_prod_type, expand_apply, ← rot_mulVec]

variable [Fintype ι] [DecidableEq ι]

/-- `expand` on square matrices. -/
@[expose] noncomputable def expandHom : Matrix ι ι (Negacyclic S N) →+* Matrix (ι × Fin N) (ι × Fin N) S :=
  (compRingEquiv ι (Fin N) S).toRingHom.comp rot.toRingHom.mapMatrix

@[simp] theorem expandHom_apply (M : Matrix ι ι (Negacyclic S N)) : expandHom M = expand M :=
  Matrix.ext fun p l => (expand_apply M p l).symm

theorem det_expand (M : Matrix ι ι (Negacyclic S N)) : (expand M).det = (rot M.det).det :=
  expandHom_apply M ▸ (det_det M rot.toRingHom).symm

/-- Multiplication by `ζ` on the coefficients of a vector. -/
theorem expand_zeta_mulVec (x : ι × Fin N → S) (p : ι × Fin N) :
    (expand (scalar ι (zeta S N)) *ᵥ x) p = if p.2 = 0 then -x (p.1, p.2 - 1) else x (p.1, p.2 - 1) := by
  obtain ⟨v, rfl⟩ := rowsEquiv.surjective x
  simp [expand_mulVec, coefficients_zeta_mul]

end QL.Negacyclic

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Form.Definite
public import Mathlib.Algebra.Ring.IsFormallyReal
import QL.LinAlg.Span.Basic

/-! # Anisotropic forms, inner products, embeddings -/

public section

namespace QL

open Matrix Module Submodule
open LinearMap (BilinForm)

section
variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] {B : BilinForm R V} {e : ι → V} {x y : V}

/-- The form is symmetric, and only the zero vector is orthogonal to itself. -/
structure IsAnisotropic (B : BilinForm R V) : Prop where
  symm : ∀ x y, B x y = B y x
  eq_zero : ∀ x, B x x = 0 → x = 0

theorem IsAnisotropic.nondegenerate (hB : IsAnisotropic B) : B.Nondegenerate :=
  ⟨fun x h => hB.eq_zero x (h x), fun x h => hB.eq_zero x (h x)⟩

/-- Vectors are independent if and only if their Gram determinant is not zero. -/
theorem IsAnisotropic.det_gramOn_ne_zero [IsDomain R] [Fintype ι] [DecidableEq ι] (hB : IsAnisotropic B) :
    (gramOn B e).det ≠ 0 ↔ LinearIndependent R e := by
  rw [Ne, ← exists_mulVec_eq_zero_iff, Fintype.linearIndependent_iff]
  refine ⟨fun h x hx => congrFun (by_contra fun ne => h ⟨x, ne, ?_⟩), fun h ⟨x, ne, hx⟩ => ?_⟩
  · rw [gramOn_mulVec, hx, map_zero]
  · exact ne (funext (h x (hB.eq_zero _ (by rw [← quad_gramOn, quad_apply, hx, dotProduct_zero]))))

variable [LinearOrder R]

theorem IsInner.eq_zero (hB : IsInner B) (h : B x x = 0) : x = 0 := by_contra fun h0 => (hB.pos x h0).ne' h

theorem IsInner.isAnisotropic (hB : IsInner B) : IsAnisotropic B := ⟨hB.symm, fun _ => hB.eq_zero⟩

theorem IsInner.nonneg (hB : IsInner B) (x : V) : 0 ≤ B x x := by
  rcases eq_or_ne x 0 with rfl | h
  exacts [by simp, (hB.pos x h).le]

theorem _root_.Matrix.PosDef.isInner [Fintype ι] [StarRing R] [TrivialStar R] {Q : Matrix ι ι R} (h : Q.PosDef) :
    IsInner Q.bilin := ⟨h.isSymm.bilin_comm, fun _ => h.quad_pos⟩

end

/-! ## The dot product over a formally real ring -/

section
variable {R ι κ : Type*} [CommRing R] [IsDomain R] [IsFormallyReal R] [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem _root_.IsFormallyReal.dotProduct_self_eq_zero {x : ι → R} : x ⬝ᵥ x = 0 ↔ x = 0 := by
  classical
  refine ⟨fun h => funext fun i => mul_self_eq_zero.1 ?_, fun h => by simp [h]⟩
  rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  exact IsFormallyReal.eq_zero_of_add_right (.mul_self _) (.sum_mul_self ..) h

theorem isAnisotropic_dot : IsAnisotropic (dotProductBilin R R : LinearMap.BilinForm R (ι → R)) :=
  ⟨dotProduct_comm, fun _ => IsFormallyReal.dotProduct_self_eq_zero.1⟩

/-- Rows are independent if and only if their Gram determinant is not zero. -/
theorem _root_.Matrix.det_mul_transpose_ne_zero {B : Matrix κ ι R} : (B * Bᵀ).det ≠ 0 ↔ LinearIndependent R B.row :=
  isAnisotropic_dot.det_gramOn_ne_zero

end

/-! ## Over a field -/

variable {K V V' ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] {B : BilinForm K V}
  {B' : BilinForm K V'} {φ : V →ₗ[K] V'} {e : ι → V}

theorem IsAnisotropic.isUnit_gramOn [Fintype ι] [DecidableEq ι] (hB : IsAnisotropic B) (he : LinearIndependent K e) :
    IsUnit (gramOn B e).det := (hB.det_gramOn_ne_zero.2 he).isUnit

section
variable {K' V' : Type*} [Field K'] [AddCommGroup V'] [Module K' V'] {σ : K →+* K'} (B : BilinForm K V)
  (B' : BilinForm K' V') (φ : V →ₛₗ[σ] V')

/-- `φ` preserves the forms; the field may grow. -/
@[expose] def IsFormMap : Prop := ∀ x y, B' (φ x) (φ y) = σ (B x y)

/-- `φ` is injective and preserves the forms. -/
structure IsFormEmbedding : Prop where
  inj : Function.Injective φ
  form_eq : IsFormMap B B' φ

variable {B B' φ} in
theorem IsFormMap.gramOn_eq (h : IsFormMap B B' φ) (e : ι → V) : gramOn B' (fun i => φ (e i)) = (gramOn B e).map σ :=
  Matrix.ext fun _ _ => h ..

end

theorem IsFormEmbedding.form (h : IsFormEmbedding B B' φ) (x y : V) : B' (φ x) (φ y) = B x y := h.form_eq x y

variable [LinearOrder K]

namespace IsInner

variable (hB : IsInner B)
include hB

theorem posDef [Fintype ι] [StarRing K] [TrivialStar K] (indep : LinearIndependent K e) : (gramOn B e).PosDef :=
  posDef_gramOn (fun _ _ => hB.symm ..) indep fun x _ => hB.pos x

variable [IsStrictOrderedRing K]

/-- The Cauchy-Schwarz inequality. -/
theorem sq_le (a b : V) : B a b ^ 2 ≤ B a a * B b b :=
  B.apply_sq_le_of_symm hB.nonneg ⟨hB.symm⟩ a b

end IsInner

end QL

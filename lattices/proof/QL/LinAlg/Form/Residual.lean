/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Form.Inner
public import QL.LinAlg.Matrix.Blocks

/-! # The component of a vector that is orthogonal to a subspace

Orthogonal projections and Gram-Schmidt vectors, for a form or in a Euclidean space, are read off this notion. -/

public section

namespace QL

open Submodule Matrix
open LinearMap (BilinForm)
open LinearMap.BilinForm (self_add)

variable {R V ι κ : Type*} [CommRing R] [AddCommGroup V] [Module R V] {σ : R →+* R} {B : BilinForm R V}
  {X : Submodule R V} {s : Set V} {u v w w' y : V}

/-- `w` is the component of `v` that is orthogonal to `X`. -/
structure IsResidual (B : V →ₛₗ[σ] V →ₗ[R] R) (X : Submodule R V) (v w : V) : Prop where
  sub_mem : v - w ∈ X
  orth : ∀ x ∈ X, B x w = 0

namespace IsResidual

theorem of_span {B : V →ₛₗ[σ] V →ₗ[R] R} (mem : v - w ∈ span R s) (orth : ∀ x ∈ s, B x w = 0) :
    IsResidual B (span R s) v w :=
  ⟨mem, mem_orthogonalBilin_span.2 orth⟩

theorem unique (hB : IsAnisotropic B) (h : IsResidual B X v w) (h' : IsResidual B X v w') : w = w' := by
  have mem : w - w' ∈ X := by simpa using X.sub_mem h'.sub_mem h.sub_mem
  exact sub_eq_zero.1 (hB.eq_zero _ (by rw [map_sub, h.orth _ mem, h'.orth _ mem, sub_zero]))

variable (h : IsResidual B X v w)
include h

theorem smul {r : R} (mem : u - r • v ∈ X) : IsResidual B X u (r • w) :=
  ⟨by simpa [smul_sub] using X.add_mem mem (X.smul_mem r h.sub_mem), fun x hx => by simp [h.orth x hx]⟩

theorem apply_self : B v w = B w w := by simpa [sub_eq_zero] using h.orth _ h.sub_mem

/-- The component is the shortest vector of `v + X`. -/
theorem le [LinearOrder R] [IsStrictOrderedRing R] (hB : IsInner B) (hy : y ∈ X) : B w w ≤ B (v - y) (v - y) := by
  have mem := X.sub_mem h.sub_mem hy
  rw [show v - y = v - w - y + w by abel, self_add (hB.symm ..), h.orth _ mem, mul_zero, add_zero]
  exact le_add_of_nonneg_left (hB.nonneg _)

omit h in
/-- A map that keeps orthogonality, also into a space over a larger ring. -/
theorem map {R' V' : Type*} [CommRing R'] [AddCommGroup V'] [Module R' V'] {σ : R →+* R'} {B' : BilinForm R' V'}
    {φ : V →ₛₗ[σ] V'} (h : IsResidual B (span R s) v w) (hφ : ∀ x y, B x y = 0 → B' (φ x) (φ y) = 0) :
    IsResidual B' (span R' (φ '' s)) (φ v) (φ w) :=
  .of_span (map_sub φ v w ▸ (span_le (p := (span R' (φ '' s)).comap φ)).2
    (fun u hu => subset_span ⟨u, hu, rfl⟩) h.sub_mem)
    (Set.forall_mem_image.2 fun x hx => hφ _ _ (h.orth x (subset_span hx)))

end IsResidual

/-! ## The Gram matrix of a family in two blocks -/

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {v : ι ⊕ κ → V} {w : κ → V}

/-- A shear separates the first block from the components of the second block. -/
private theorem exists_eq_shear_comb (h : ∀ j, v (.inr j) - w j ∈ span R (Set.range (v ∘ .inl))) :
    ∃ X : Matrix ι κ R, v = (shear X).comb (Sum.elim (v ∘ .inl) w) := by
  obtain ⟨C, hC⟩ := exists_comb_eq h
  have rows (j) : ∑ i, C j i • v (.inl i) = v (.inr j) - w j := congrFun hC j
  refine ⟨Cᵀ, ?_⟩
  ext (i | j) <;> simp [comb_apply, shear, one_apply, ite_smul, rows]

theorem det_gramOn_sum {B : V →ₛₗ[σ] V →ₗ[R] R}
    (h : ∀ j, IsResidual B (span R (Set.range (v ∘ .inl))) (v (.inr j)) (w j)) :
    (gramOn B v).det = (gramOn B (v ∘ .inl)).det * (gramOn B w).det := by
  obtain ⟨X, sheared⟩ := exists_eq_shear_comb fun j => (h j).sub_mem
  have blocks : gramOn B (Sum.elim (v ∘ .inl) w) =
      fromBlocks (gramOn B (v ∘ .inl)) 0 (of fun j i => B (w j) (v (.inl i))) (gramOn B w) := by
    ext (i | j) (i' | j')
    exacts [rfl, (h j').orth _ (subset_span ⟨i, rfl⟩), rfl, rfl]
  rw [congrArg (gramOn B) sheared, gramOn_comb_map, det_mul, det_mul, det_map_ringHom,
    det_transpose, det_shear, map_one, one_mul, mul_one, blocks, det_fromBlocks_zero₁₂]

theorem exists_gramOn_eq_shear_conj (symm : ∀ x y, B x y = B y x)
    (h : ∀ j, IsResidual B (span R (Set.range (v ∘ .inl))) (v (.inr j)) (w j)) :
    ∃ X, gramOn B v = shear X * fromBlocks (gramOn B (v ∘ .inl)) 0 0 (gramOn B w) * (shear X)ᵀ := by
  obtain ⟨X, sheared⟩ := exists_eq_shear_comb fun j => (h j).sub_mem
  have orth (i j) : B (v (.inl i)) (w j) = 0 := (h j).orth _ (subset_span ⟨i, rfl⟩)
  have blocks : gramOn B (Sum.elim (v ∘ .inl) w) = fromBlocks (gramOn B (v ∘ .inl)) 0 0 (gramOn B w) := by
    ext (i | j) (i' | j')
    exacts [rfl, orth i j', (symm ..).trans (orth i' j), rfl]
  exact ⟨X, by rw [← blocks, ← gramOn_comb, ← sheared]⟩

end QL

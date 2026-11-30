/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Form.Residual
import Mathlib.LinearAlgebra.Matrix.IsDiag
import QL.LinAlg.Span.Basic
import QL.LinAlg.Span.Triangular

/-! # Gram-Schmidt families and the Gram-Schmidt vectors for a form -/

public section

open Submodule

namespace QL

open LinearMap (BilinForm)

variable {R V ι κ : Type*} [CommRing R] [AddCommGroup V] [Module R V] {B : BilinForm R V} [LinearOrder ι]
  [LinearOrder κ] {b c g : ι → V} {S : Set ι} {t : Finset ι} {i j : ι} {x : V}

/-- Each `c i` is the component of `b i` that is orthogonal to the earlier `b j`. -/
@[expose] def IsGramSchmidt (B : BilinForm R V) (b c : ι → V) : Prop :=
  ∀ i, IsResidual B (span R (b '' Set.Iio i)) (b i) (c i)

namespace IsGramSchmidt

variable (h : IsGramSchmidt B b c)
include h

theorem apply_of_lt (lt : j < i) : B (b j) (c i) = 0 := (h i).orth _ (subset_span ⟨j, lt, rfl⟩)

/-- The coordinate along `c i` at the last index `i` is the coefficient. -/
theorem apply_of_sub_mem {z : R} (mem : x - z • b i ∈ span R (b '' Set.Iio i)) : B x (c i) = z * B (c i) (c i) := by
  simpa [sub_eq_zero, (h i).apply_self] using (h i).orth _ mem

/-- A vector of the span of `b_1, …, b_i` that is dual to `b_i` is `c_i / B(c_i, c_i)`. -/
theorem exists_eq_smul_of_dual (hB : IsAnisotropic B) (mem : x ∈ span R (b '' Set.Iic i))
    (orth : ∀ j < i, B (b j) x = 0) (one : B (b i) x = 1) : ∃ a, a * B (c i) (c i) = 1 ∧ x = a • c i := by
  rw [← Set.Iio_insert, Set.image_insert_eq] at mem
  obtain ⟨a, u, hu, eq⟩ := mem_span_insert.1 mem
  have self : IsResidual B (span R (b '' Set.Iio i)) x x := .of_span (by simp) (Set.forall_mem_image.2 orth)
  obtain rfl : x = a • c i := self.unique hB ((h i).smul (by simpa [eq]))
  exact ⟨a, by simpa [(h i).apply_self] using one, rfl⟩

/-- A vector is at least as long as its component in the place of the last index. -/
theorem sq_mul_le [LinearOrder R] [IsStrictOrderedRing R] (hB : IsInner B) {z : R}
    (mem : x - z • b i ∈ span R (b '' Set.Iio i)) : z ^ 2 * B (c i) (c i) ≤ B x x := by
  simpa [sq, mul_assoc] using ((h i).smul mem).le hB (zero_mem _)

/-- A lattice vector is at least as long as the Gram-Schmidt vector in the place of its last nonzero coefficient. -/
theorem le_of_sub_zsmul_mem [LinearOrder R] [IsStrictOrderedRing R] (hB : IsInner B) {z : ℤ} (ne : z ≠ 0)
    (mem : x - (z : R) • b i ∈ span R (b '' Set.Iio i)) : B (c i) (c i) ≤ B x x :=
  (le_mul_of_one_le_left (hB.nonneg _) (mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs ne))).trans
    (h.sq_mul_le hB mem)

theorem eq_zero_iff (hB : IsAnisotropic B) : c i = 0 ↔ b i ∈ span R (b '' Set.Iio i) :=
  ⟨fun zero => by simpa [zero] using (h i).sub_mem, fun mem => (h i).unique hB ⟨by simpa, by simp⟩⟩

/-- If the predecessors span the same module `X` and `b'_k ∈ r b_i + X`, then `c'_k = r c_i`. -/
theorem eq_smul (hB : IsAnisotropic B) {b' c' : κ → V} (h' : IsGramSchmidt B b' c') {k : κ} {r : R}
    (same : span R (b' '' Set.Iio k) = span R (b '' Set.Iio i)) (mem : b' k - r • b i ∈ span R (b '' Set.Iio i)) :
    c' k = r • c i :=
  (h' k).unique hB (same ▸ (h i).smul mem)

variable [WellFoundedLT ι]

theorem span_eq (hS : IsLowerSet S) : span R (c '' S) = span R (b '' S) :=
  span_image_eq_of_sub_mem (fun i _ => (h i).sub_mem) hS

/-- A family that is unitriangular in pairwise orthogonal vectors has these as Gram-Schmidt vectors. -/
theorem eq_of_triangular (hB : IsAnisotropic B) (hS : IsLowerSet S) (orth : ∀ i ∈ S, ∀ j < i, B (g j) (g i) = 0)
    (tri : ∀ i ∈ S, b i - g i ∈ span R (g '' Set.Iio i)) (hi : i ∈ S) : c i = g i := by
  have below : span R (b '' Set.Iio i) = span R (g '' Set.Iio i) := span_image_eq_of_sub_mem
    (fun j lt => neg_sub (b j) (g j) ▸ neg_mem (tri j (hS (le_of_lt lt) hi))) (isLowerSet_Iio i)
  exact (h i).unique hB (below ▸ .of_span (tri i hi) (Set.forall_mem_image.2 (orth i hi)))

/-! ## Coordinates along the orthogonal family -/

section
variable (symm : ∀ x y, B x y = B y x)
include symm

theorem orth (ne : i ≠ j) : B (c i) (c j) = 0 := by
  wlog lt : i < j generalizing i j
  · exact (symm ..).trans (this ne.symm (ne.symm.lt_of_le (not_lt.1 lt)))
  exact (h j).orth _ ((h.span_eq (isLowerSet_Iio j)).le (subset_span ⟨i, lt, rfl⟩))

theorem gramOn_eq_diagonal : gramOn B c = .diagonal fun i => B (c i) (c i) :=
  (Matrix.IsDiag.diagonal_diag fun _ _ => h.orth symm).symm

theorem apply_sum (x : ι → R) (hi : i ∈ t) : B (c i) (∑ j ∈ t, x j • c j) = x i * B (c i) (c i) :=
  (B (c i)).map_sum_smul_eq_single x hi fun _ _ ne => h.orth symm ne.symm

/-- The theorem of Pythagoras. -/
theorem self_sum (x : ι → R) (t : Finset ι) :
    B (∑ j ∈ t, x j • c j) (∑ j ∈ t, x j • c j) = ∑ j ∈ t, x j ^ 2 * B (c j) (c j) := by
  rw [LinearMap.map_sum₂]
  exact Finset.sum_congr rfl fun j hj => by rw [LinearMap.map_smul₂, h.apply_sum symm x hj, smul_eq_mul, sq, mul_assoc]

end

omit h in
theorem eq_sum {K : Type*} [Field K] [Module K V] {B : BilinForm K V} (h : IsGramSchmidt B b c) (hB : IsAnisotropic B)
    (ht : IsLowerSet (t : Set ι)) (hx : x ∈ span K (b '' t)) : x = ∑ i ∈ t, (B (c i) x / B (c i) (c i)) • c i := by
  obtain ⟨z, rfl⟩ := (mem_span_image_finset_iff_exists_fun' K).1 (h.span_eq ht ▸ hx)
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases zero : c i = 0
  · simp [zero]
  · rw [h.apply_sum hB.symm z hi, mul_div_cancel_right₀ _ (mt (hB.eq_zero _) zero)]

end IsGramSchmidt

end QL

namespace LinearMap.BilinForm

open QL

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]

theorem gramSchmidt_eq (v : ι → V) (i : ι) : B.gramSchmidt v i = v i - ∑ j ∈ Finset.Iio i,
    (B (v i) (B.gramSchmidt v j) / B (B.gramSchmidt v j) (B.gramSchmidt v j)) • B.gramSchmidt v j := by
  rw [gramSchmidt, ← Finset.sum_coe_sort (Finset.Iio i)]

private theorem sub_mem_span (v : ι → V) (i : ι) :
    v i - B.gramSchmidt v i ∈ span K (B.gramSchmidt v '' Set.Iio i) := by
  rw [gramSchmidt_eq, sub_sub_cancel]
  exact sum_mem fun j hj => smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.1 hj, rfl⟩)

theorem span_gramSchmidt (v : ι → V) {S : Set ι} (hS : IsLowerSet S) :
    span K (B.gramSchmidt v '' S) = span K (v '' S) :=
  (span_image_eq_of_sub_mem (fun i _ => neg_sub (v i) _ ▸ neg_mem (sub_mem_span v i)) hS).symm

theorem sub_gramSchmidt_mem (v : ι → V) (i : ι) : v i - B.gramSchmidt v i ∈ span K (v '' Set.Iio i) :=
  (span_gramSchmidt v (isLowerSet_Iio i)).le (sub_mem_span v i)

section
variable {K' V' : Type*} [Field K'] [AddCommGroup V'] [Module K' V'] {σ : K →+* K'} {B' : LinearMap.BilinForm K' V'}
  {φ : V →ₛₗ[σ] V'}

/-- A map that preserves the forms up to a factor maps Gram-Schmidt vectors to Gram-Schmidt vectors. -/
theorem map_gramSchmidt_of_similar {a : K'} (ha : a ≠ 0) (form : ∀ x y, B' (φ x) (φ y) = a * σ (B x y)) (v : ι → V)
    (i : ι) : φ (B.gramSchmidt v i) = B'.gramSchmidt (fun j => φ (v j)) i := by
  induction i using WellFoundedLT.induction with | ind i ih => ?_
  rw [gramSchmidt_eq, gramSchmidt_eq, map_sub, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
  rw [← ih j (Finset.mem_Iio.1 hj), form, form, map_smulₛₗ, map_div₀, mul_div_mul_left _ _ ha]

theorem _root_.QL.IsFormMap.map_gramSchmidt (form : IsFormMap B B' φ) (v : ι → V) (i : ι) :
    φ (B.gramSchmidt v i) = B'.gramSchmidt (fun j => φ (v j)) i :=
  map_gramSchmidt_of_similar one_ne_zero (fun x y => (form x y).trans (one_mul _).symm) v i

end

theorem gramSchmidt_smul (a : K) (v : ι → V) (i : ι) :
    B.gramSchmidt (fun j => a • v j) i = a • B.gramSchmidt v i := by
  rcases eq_or_ne a 0 with rfl | ne
  · rw [gramSchmidt_eq]
    simp
  · exact (map_gramSchmidt_of_similar (B := B) (B' := B) (φ := a • .id) (mul_self_ne_zero.2 ne)
      (by simp [mul_assoc]) v i).symm

/-- It is enough that the form is symmetric and that no Gram-Schmidt vector is isotropic. -/
theorem isGramSchmidt_of_symm (symm : ∀ x y, B x y = B y x) {v : ι → V}
    (aniso : ∀ j, B (B.gramSchmidt v j) (B.gramSchmidt v j) = 0 → B.gramSchmidt v j = 0) :
    IsGramSchmidt B v (B.gramSchmidt v) := by
  have orth (i) : ∀ j < i, B (B.gramSchmidt v j) (B.gramSchmidt v i) = 0 := by
    induction i using WellFoundedLT.induction with | ind i ih => ?_
    intro j lt
    rw [gramSchmidt_eq v i, map_sub, map_sum_smul_eq_single _ _ (Finset.mem_Iio.2 lt) fun l hl ne =>
      ne.lt_or_gt.elim (fun h => (symm ..).trans (ih j lt l h)) (ih l (Finset.mem_Iio.1 hl) j)]
    by_cases zero : B.gramSchmidt v j = 0
    · simp [zero]
    · rw [smul_eq_mul, div_mul_cancel₀ _ (mt (aniso j) zero), symm, sub_self]
  exact fun i => span_gramSchmidt (B := B) v (isLowerSet_Iio i) ▸
    .of_span (sub_mem_span v i) (Set.forall_mem_image.2 (orth i))

theorem isGramSchmidt_gramSchmidt (hB : IsAnisotropic B) (v : ι → V) : IsGramSchmidt B v (B.gramSchmidt v) :=
  isGramSchmidt_of_symm hB.symm fun _ => hB.eq_zero _

theorem apply_gramSchmidt_le [LinearOrder K] [IsStrictOrderedRing K] (hB : IsInner B) (v : ι → V) (i : ι) :
    B (B.gramSchmidt v i) (B.gramSchmidt v i) ≤ B (v i) (v i) := by
  simpa using (isGramSchmidt_gramSchmidt hB.isAnisotropic v i).le hB (zero_mem _)

end LinearMap.BilinForm

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Conjectures
import QL.P01.Sharp.Remarks.Scale
import QL.Lattice.Euclid.Sub.Primitive

/-! # Arithmetic invariants and the genus (Section 31.4; [DvW22, Sections 7.1 and 8.1])

The determinant, the greatest common divisor and the parity of a positive definite form are determined by its classes
over the rings `ℤ_p`; the lattices `g Λ ⊥ (g + 1) Λ` and `Λ ⊥ g (g + 1) Λ` lie in one genus. -/

public section

namespace QL.Iso

open IntLat Submodule
open Matrix

variable {r : ℕ} {S S' : Matrix (Fin r) (Fin r) ℚ}

/-! ## Equivalence over a subring of a field -/

section
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

theorem EquivalentOver.symm (h : EquivalentOver S S' R K) : EquivalentOver S' S R K := by
  obtain ⟨_, ⟨U, rfl⟩, conj⟩ := h
  have cancel : U.val.map (algebraMap R K) * U⁻¹.val.map (algebraMap R K) = 1 := by
    rw [← Matrix.map_mul, U.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨U⁻¹.val, U⁻¹.isUnit, ?_⟩
  rw [← conj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, cancel, transpose_one,
    Matrix.one_mul, Matrix.mul_one]

private theorem EquivalentOver.det_mem [CharZero K] (h : EquivalentOver S S' R K) :
    (S.det : K) ∈ span R ((↑) '' ({S'.det} : Set ℚ)) := by
  obtain ⟨U, -, conj⟩ := h
  have det_eq : (U.det * U.det) • (S'.det : K) = S.det := by
    rw [Rat.cast_det, Rat.cast_det, ← conj, det_mul, det_mul, det_transpose, Algebra.smul_def, map_mul,
      RingHom.map_det, RingHom.mapMatrix_apply, mul_right_comm]
  exact det_eq ▸ smul_mem _ _ (subset_span ⟨_, rfl, rfl⟩)

private theorem EquivalentOver.entry_mem (h : EquivalentOver S S' R K) (i j : Fin r) :
    (S i j : K) ∈ span R ((↑) '' Set.range S'.uncurry) := by
  obtain ⟨U, -, conj⟩ := h
  have entry_eq : ∑ l, ∑ k, (U k i * U l j) • (S' k l : K) = S i j := by
    rw [← map_apply (f := Rat.cast) (M := S), ← conj]
    simp [mul_apply, Finset.sum_mul, Algebra.smul_def, mul_right_comm]
  exact entry_eq ▸ sum_mem fun l _ => sum_mem fun k _ => smul_mem _ _ (subset_span ⟨_, ⟨(k, l), rfl⟩, rfl⟩)

/-- The norms of the vectors with coordinates in `R` are combinations of the norms of integer vectors. -/
private theorem norm_mem_span [CharZero K] (S : Matrix (Fin r) (Fin r) ℚ) (y : Fin r → R) :
    (algebraMap R K ∘ y) ⬝ᵥ S.map (↑) *ᵥ (algebraMap R K ∘ y) ∈
      span R ((↑) '' Set.range fun x => quad S (ratV x)) := by
  set N : Submodule R K := span R ((↑) '' Set.range fun x => quad S (ratV x))
  have norm_mem (x) : ((quad S (ratV x) : ℚ) : K) ∈ N := subset_span ⟨_, ⟨x, rfl⟩, rfl⟩
  have vec_single (i : Fin r) : ratV (Pi.single i 1) = Pi.single i 1 := by
    ext
    simp [ratV, Pi.single_apply]
  have diag_mem (i) : (S i i : K) ∈ N := by simpa [quad_apply, vec_single] using norm_mem (Pi.single i 1)
  have sym_mem (i j) : (S i j + S j i : K) ∈ N := by
    have vec_add : ratV (Pi.single i 1 + Pi.single j 1) = Pi.single i 1 + Pi.single j 1 := by
      ext
      simp [ratV, Pi.single_apply]
    convert sub_mem (sub_mem (norm_mem (Pi.single i 1 + Pi.single j 1)) (diag_mem i)) (diag_mem j) using 1
    simp [quad_apply, vec_add, mulVec_add]
    ring
  have polar_mem (x y : Fin r → R) : (algebraMap R K ∘ x) ⬝ᵥ S.map (↑) *ᵥ (algebraMap R K ∘ y) +
      (algebraMap R K ∘ y) ⬝ᵥ S.map (↑) *ᵥ (algebraMap R K ∘ x) ∈ N := by
    convert sum_mem fun i (_ : i ∈ Finset.univ) => sum_mem fun j (_ : j ∈ Finset.univ) =>
      smul_mem N (x i * y j) (sym_mem i j)
    simp only [dotProduct, mulVec, Finset.mul_sum, Algebra.smul_def, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => algebraMap R K (x i * y j) * S j i)]
    simp [mul_comm, mul_left_comm]
  induction y using Pi.single_induction with
  | zero => simp
  | add x y hx hy =>
    have comp_add : algebraMap R K ∘ (x + y) = algebraMap R K ∘ x + algebraMap R K ∘ y := funext fun _ => map_add ..
    convert add_mem (add_mem hx hy) (polar_mem x y) using 1
    rw [comp_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    ring
  | single i a =>
    convert smul_mem N (a * a) (diag_mem i)
    simp [Function.comp_def, Pi.apply_single (fun _ => algebraMap R K) fun _ => map_zero _, Algebra.smul_def,
      mul_comm, mul_left_comm]

private theorem EquivalentOver.norm_mem [CharZero K] (h : EquivalentOver S S' R K) (x : Fin r → ℤ) :
    ((quad S (ratV x) : ℚ) : K) ∈ span R ((↑) '' Set.range fun x => quad S' (ratV x)) := by
  obtain ⟨U, -, conj⟩ := h
  have image : algebraMap R K ∘ (U *ᵥ fun i => (x i : R)) = U.map (algebraMap R K) *ᵥ fun i => (x i : K) := by
    ext
    simp [mulVec, dotProduct]
  convert norm_mem_span (K := K) S' (U *ᵥ fun i => (x i : R))
  rw [image, mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, conj]
  simp [quad_apply, ratV, mulVec, dotProduct]

end

/-! ## From the rings `ℤ_p` to `ℤ` -/

/-- A finitely generated group of rational numbers is determined by its spans over the rings `ℤ_p`. -/
private theorem mem_span_of_padic {A : Set ℚ} {x : ℚ} (fg : (span ℤ A).FG)
    (h : ∀ (p : ℕ) [Fact p.Prime], (x : ℚ_[p]) ∈ span ℤ_[p] ((↑) '' A)) : x ∈ span ℤ A := by
  obtain ⟨s, generates⟩ : (span ℤ A).IsPrincipal :=
    FractionalIdeal.isPrincipal ⟨_, FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors ℤ) fg⟩
  have multiple (p : ℕ) [Fact p.Prime] : ∃ u : ℤ_[p], u * (s : ℚ_[p]) = x := by
    refine mem_span_singleton.1 (span_le.2 ?_ (h p))
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ := mem_span_singleton.1 (generates ▸ subset_span ha)
    exact mem_span_singleton.2 ⟨n, by simp [Algebra.smul_def]⟩
  rw [generates, mem_span_singleton]
  obtain rfl | s_ne := eq_or_ne s 0
  · obtain ⟨u, hu⟩ := multiple 2
    exact ⟨0, by simpa [eq_comm (b := x)] using hu.symm⟩
  have den_eq : (x / s).den = 1 := by
    by_contra den_ne
    obtain ⟨p, prime, dvd⟩ := Nat.exists_prime_and_dvd den_ne
    have : Fact p.Prime := ⟨prime⟩
    obtain ⟨u, hu⟩ := multiple p
    have integral : ‖((x / s : ℚ) : ℚ_[p])‖ ≤ 1 := by
      rw [Rat.cast_div, ← hu, mul_div_cancel_right₀ _ (Rat.cast_ne_zero.2 s_ne)]
      exact u.2
    exact PadicInt.irreducible_p.not_isUnit
      (isUnit_of_dvd_unit (Nat.cast_dvd_cast dvd) (PadicInt.isUnit_den _ integral))
  exact ⟨(x / s).num, by rw [zsmul_eq_mul, Rat.coe_int_num_of_den_eq_one den_eq, div_mul_cancel₀ _ s_ne]⟩

private theorem fg_norms (S : Matrix (Fin r) (Fin r) ℚ) : (span ℤ (Set.range fun x => quad S (ratV x))).FG := by
  refine .of_le (fg_span (Set.finite_range S.uncurry)) (span_le.2 (Set.range_subset_iff.2 fun x => ?_))
  have norm_eq : ∑ i, ∑ j, (x i * x j) • S i j = quad S (ratV x) := by
    simp [quad_apply, ratV, mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  exact norm_eq ▸ sum_mem fun i _ => sum_mem fun j _ => smul_mem _ _ (subset_span ⟨(i, j), rfl⟩)

theorem SameGenus.symm (h : SameGenus S S') : SameGenus S' S := ⟨h.1.symm, fun p _ => (h.2 p).symm⟩

private theorem SameGenus.det_le (h : SameGenus S S') : span ℤ {S.det} ≤ span ℤ {S'.det} :=
  (span_singleton_le_iff_mem ..).2 (mem_span_of_padic (fg_span_singleton _) fun p _ => (h.2 p).det_mem)

private theorem SameGenus.gcd_le (h : SameGenus S S') :
    span ℤ (Set.range S.uncurry) ≤ span ℤ (Set.range S'.uncurry) :=
  span_le.2 (Set.range_subset_iff.2 fun e =>
    mem_span_of_padic (fg_span (Set.finite_range _)) fun p _ => (h.2 p).entry_mem e.1 e.2)

private theorem SameGenus.parity_le (h : SameGenus S S') : span ℤ (Set.range fun x => quad S (ratV x)) ≤
    span ℤ (Set.range fun x => quad S' (ratV x)) :=
  span_le.2 (Set.range_subset_iff.2 fun x => mem_span_of_padic (fg_norms _) fun p _ => (h.2 p).norm_mem x)

/-- Section 31.4: positive definite forms have the same arithmetic invariants if and only if they lie in one genus. -/
theorem invariantsAreGenus : InvariantsAreGenus := by
  refine fun r S S' hS hS' => ⟨(·.genus), fun h => ?_⟩
  refine ⟨?_, h.gcd_le.antisymm h.symm.gcd_le, h.parity_le.antisymm h.symm.parity_le, h⟩
  obtain ⟨unit, smul_eq⟩ := span_singleton_eq_span_singleton.1 (h.det_le.antisymm h.symm.det_le)
  rcases Int.units_eq_one_or unit with rfl | rfl
  · simpa using smul_eq
  · have neg_eq : -S.det = S'.det := by simpa using smul_eq
    linarith [hS.det_pos, hS'.det_pos]

/-! ## The two lattices of [DvW22, Section 8.1] -/

/-- The matrix `U₁` of that section serves if `g` is a unit, the matrix `U₂` if `g + 1` is a unit. -/
private theorem equivalentOver_scalePair {R K : Type} [CommRing R] [Field K] [Algebra R K] [CharZero K] {g : ℕ}
    (unit : IsUnit (g : R) ∨ IsUnit (g + 1 : R)) : EquivalentOver (scalePair S g 1) (scalePair S g 0) R K := by
  suffices ∃ U V : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R, U * V = 1 ∧
      (U.map (algebraMap R K))ᵀ * (twoScales S g (g + 1)).map (↑) * U.map (algebraMap R K) =
        (twoScales S 1 (g * (g + 1))).map (↑) by
    obtain ⟨U, V, inverse, conj⟩ := this
    refine ⟨reindexAlgEquiv R R finSumFinEquiv U, (IsUnit.of_mul_eq_one V inverse).map _, ?_⟩
    simpa [scalePair, ← submatrix_map] using congrArg (submatrix · finSumFinEquiv.symm finSumFinEquiv.symm) conj
  have map_scalar (a : R) : (a • 1 : Matrix (Fin r) (Fin r) R).map (algebraMap R K) = algebraMap R K a • 1 := by
    ext i j
    by_cases same : i = j <;> simp [same]
  obtain unit | unit := unit <;> obtain ⟨v, inverse⟩ := unit.exists_left_inv
  · have g_ne : (g : K) ≠ 0 := by simpa using (unit.map (algebraMap R K)).ne_zero
    have map_v : algebraMap R K v = (g : K)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by simpa using congr(algebraMap R K $inverse))
    refine ⟨fromBlocks (v • 1) 0 0 ((g : R) • 1), fromBlocks ((g : R) • 1) 0 0 (v • 1), ?_, ?_⟩
    · simp [fromBlocks_multiply, smul_smul, inverse, mul_comm _ v]
    · simp only [twoScales, fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply, map_scalar, map_v]
      ext (i | i) (j | j) <;> simp [field]
  · have map_v : algebraMap R K v = (g + 1 : K)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by simpa using congr(algebraMap R K $inverse))
    refine ⟨fromBlocks 0 ((g + 1 : R) • 1) (v • 1) 0, fromBlocks 0 ((g + 1 : R) • 1) (v • 1) 0, ?_, ?_⟩
    · simp [fromBlocks_multiply, smul_smul, inverse, mul_comm _ v]
    · simp only [twoScales, fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply, map_scalar, map_v]
      ext (i | i) (j | j) <;> simp [field]

/-- Section 31.4, [DvW22, Section 8.1]: the two lattices have the same arithmetic invariants. -/
theorem sameInvariants_scalePair (hS : S.PosDef) {g : ℕ} (hg : 2 ≤ g) :
    SameInvariants (scalePair S g 0) (scalePair S g 1) := by
  have g_pos : 1 ≤ g := one_le_two.trans hg
  refine (invariantsAreGenus _ _ _ (posDef_scalePair hS g_pos 0) (posDef_scalePair hS g_pos 1)).2 (.symm ⟨?_, ?_⟩)
  · exact equivalentOver_scalePair (.inl (Nat.cast_ne_zero.2 (by omega)).isUnit)
  · refine fun p _ => equivalentOver_scalePair ?_
    simpa using IsLocalRing.isUnit_or_isUnit_of_add_one (neg_add_cancel_left (g : ℤ_[p]) 1)

end QL.Iso

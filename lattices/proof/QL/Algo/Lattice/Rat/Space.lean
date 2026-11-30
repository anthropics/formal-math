/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Lattice.Rat.Basic
public import QL.LinAlg.Smith.Rectangular
import QL.LinAlg.Positive.Factor
import QL.LinAlg.Euclid.Points
import QL.Lattice.Reduce.Gram.Size
import QL.LinAlg.Matrix.Denominator
import QL.Lattice.Euclid.Dual.Basic
import QL.Lattice.Euclid.Sub.Primitive
public import QL.Lattice.Reduce.Segments
public import QL.LinAlg.Field.Proj
import QL.LinAlg.Span.Basic

/-! # Rational lattices: bases through a kernel, rational subspaces, duals -/

public section

namespace QL

namespace RatLat

open Matrix Module Submodule Euclid InnerProductSpace

variable {ι M : Type} [AddCommGroup M]

/-! ## A basis through the kernel of a matrix, for every method for the Smith normal form -/

section
variable {h n : ℕ} (C : Matrix (Fin h) (Fin n) ℚ)

/-- The nonzero columns of a Smith normal form come first. -/
private theorem exists_rank {S : Matrix (Fin h) (Fin n) ℤ} (hS : IsSmith S) :
    ∃ ρ ≤ n, ∀ y, S *ᵥ y = 0 ↔ ∀ j : Fin n, j.1 < ρ → y j = 0 := by
  classical
  have bounded : ∃ ρ, ∀ i j, S i j ≠ 0 → j.1 < ρ := ⟨n, fun _ j _ => j.2⟩
  refine ⟨_, Nat.find_min' bounded fun _ j _ => j.2, fun y => ⟨fun hy j hj => ?_, fun hy => funext fun i => ?_⟩⟩
  · obtain ⟨i', j', ne, le⟩ : ∃ i' j', S i' j' ≠ 0 ∧ j.1 ≤ j'.1 := by simpa using Nat.find_min bounded hj
    have diag : i'.1 = j'.1 := by_contra fun c => ne (hS.zero _ _ c)
    let i : Fin h := ⟨j, by omega⟩
    have entry : S i j ≠ 0 := ne_zero_of_dvd_ne_zero ne (hS.dvd i j i' j' rfl diag (Fin.le_def.2 (diag ▸ le)))
    have row := congrFun hy i
    rw [mulVec, dotProduct, Finset.sum_eq_single j (fun l _ hl => by
      rw [hS.zero i l fun e => hl (Fin.ext e.symm), zero_mul]) (by simp)] at row
    exact (mul_eq_zero.1 row).resolve_left entry
  · rw [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => mul_eq_zero.2 ?_
    exact (em _).imp_right fun ne => hy j (Nat.find_spec bounded i j ne)

variable [method : (smithTask h n).Method]

private theorem mul_kerFirst :
    (method.out C.num).2.2 * kerFirst C = (1 : Matrix _ _ ℤ).submatrix id Fin.revPerm := by
  rw [← one_smul ℤ (1 : Matrix _ _ ℤ), ← Int.isUnit_mul_self (method.spec C.num trivial).2.2.1, ← smul_smul,
    ← mul_adjugate, ← Matrix.mul_smul]
  rfl

theorem isUnit_det_kerFirst : IsUnit (kerFirst C).det := by
  refine isUnit_of_mul_isUnit_right (x := (method.out C.num).2.2.det) ?_
  rw [← det_mul, mul_kerFirst, det_permute', det_one, mul_one]
  exact Units.isUnit _

private theorem exists_mulVec_kerFirst :
    ∃ d ≤ n, ∀ x, C *ᵥ toQ (kerFirst C *ᵥ x) = 0 ↔ ∀ i : Fin n, d ≤ i → x i = 0 := by
  obtain ⟨hP, hS, -, prod⟩ := method.spec C.num trivial
  obtain ⟨ρ, le, zero⟩ := exists_rank hS
  refine ⟨n - ρ, n.sub_le ρ, fun x => ?_⟩
  have clear (z : Fin n → ℤ) : C *ᵥ toQ z = 0 ↔ C.num *ᵥ z = 0 := by
    rw [← smul_eq_zero_iff_right (Nat.cast_ne_zero (R := ℚ).2 C.den_ne_zero), ← smul_mulVec, ← C.map_num]
    exact (congrArg (· = 0) (castVec_mulVec (Int.castRingHom ℚ) C.num z)).symm.to_iff.trans
      (map_eq_zero_iff _ ratV_injective)
  rw [clear, ← prod, mulVec_mulVec, Matrix.mul_assoc, mul_kerFirst, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_zero (method.out C.num).1, (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 hP)).eq_iff, zero,
    ← Fin.revPerm.forall_congr_right]
  refine forall_congr' fun i => imp_congr (by simp; omega) ?_
  simp [submatrix_mulVec_equiv]

/-- [Mic08, Lemma 1] for a family `v` and a map `φ` with the matrix `C`: the first members of the family `v U` generate
the intersection of the lattice with the kernel. -/
theorem exists_span_kerFirst {v : Fin n → M} {φ : M →ₗ[ℤ] Fin h → ℚ} (hC : ∀ z, φ (latticePoint v z) = C *ᵥ toQ z) :
    ∃ d ≤ n, span ℤ ((fun j => latticePoint v ((kerFirst C).col j)) '' {j | j.1 < d}) =
      span ℤ (Set.range v) ⊓ LinearMap.ker φ := by
  obtain ⟨d, le, zero⟩ := exists_mulVec_kerFirst C
  refine ⟨d, le, le_antisymm (span_le.2 ?_) fun y ⟨hy, ker⟩ => ?_⟩
  · rintro _ ⟨j, hj, rfl⟩
    refine ⟨mem_span_iff_latticePoint.2 ⟨_, rfl⟩, (hC _).trans ?_⟩
    rw [← mulVec_single_one]
    exact (zero _).2 fun i hi => Pi.single_eq_of_ne (fun e => (e ▸ hi).not_gt hj) _
  · obtain ⟨z, rfl⟩ := mem_span_iff_latticePoint.1 hy
    obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_kerFirst C)) z
    have late := (zero x).1 ((hC _).symm.trans ker)
    rw [mulVec_eq_sum, map_sum]
    refine sum_mem fun j _ => ?_
    rcases lt_or_ge j.1 d with lt | ge
    · rw [op_smul_eq_smul, map_smul]
      exact smul_mem _ _ (subset_span ⟨j, lt, rfl⟩)
    · simp [late j ge]

end

/-! ## Rational subspaces -/

variable [Fintype ι] [QVecs M ι] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {G : Matrix ι ι ℚ}
  {e : (ι → ℚ) →ₗ[ℤ] F} {f : M →ₗ[ℤ] F} {S : Submodule ℚ (ι → ℚ)} {x : ι → ℚ} {N : Submodule ℤ M}

theorem emb_vecL [DecidableEq ι] : Emb 1 toSpace (toSpace ∘ₗ toQ (M := M)) :=
  ⟨.one, fun x y => by simp [inner_toSpace], fun _ => rfl⟩

namespace Emb

variable (h : Emb G e f)
include h

theorem sp_eq_rspan (N : Submodule ℤ M) : linearSpan (N.map f) = rspan e (span ℚ (toQ '' (N : Set M))) := by
  rw [rspan_span, Set.image_image, linearSpan, map_coe, funext h.eq]

variable [FiniteDimensional ℝ F]

theorem mem_rspan : e x ∈ rspan e S ↔ x ∈ S :=
  ⟨fun hx => h.rat.injective ((h.map_proj S x).trans (starProjection_eq_self_iff.2 hx)) ▸ proj_mem _ S x,
    fun hx => subset_span ⟨x, hx, rfl⟩⟩

theorem mem_sp : e x ∈ linearSpan (N.map f) ↔ x ∈ span ℚ (toQ '' (N : Set M)) := h.sp_eq_rspan N ▸ h.mem_rspan

omit h in
/-- The projector that encodes a subspace is the orthogonal projection. -/
theorem map_projOf [DecidableEq ι] (h : Emb 1 e f) (S : Submodule ℚ (ι → ℚ)) (x) :
    e (projOf S *ᵥ x) = (rspan e S).starProjection (e x) := by
  rw [projOf_mulVec_eq_proj, ← bilin_one, h.map_proj]

end Emb

/-! ## Duals -/

variable [ZGen M] [LawfulZGen M] (hG : G.PosDef) (hN : N.FG)
include hG hN

theorem mem_dualQ : x ∈ dualQ G N ↔ x ∈ span ℚ (toQ '' (N : Set M)) ∧ ∀ y ∈ N, ∃ z : ℤ, G.bilin x (toQ y) = z := by
  obtain ⟨e, f, h⟩ := exists_emb M hG
  rw [← h.rat.mem_map, h.map_dualQ hN, mem_dual, h.mem_sp]
  simp only [mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, h.eq, h.inner]
  norm_cast

end RatLat

end QL

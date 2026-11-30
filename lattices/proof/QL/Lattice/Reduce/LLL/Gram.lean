/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Reduce.Gram.Plane
import QL.Lattice.Reduce.Gram.Size
import QL.Lattice.Reduce.Gram.Profile

/-! # LLL-reduced Gram matrices [LLL82, Section 1] -/

public section

namespace QL

open Finset Matrix

variable {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Γ G : Matrix (Fin n) (Fin n) K}

theorem isLLL_smul {c : K} (hc : 0 < c) : IsLLL (c • Γ) ↔ IsLLL Γ := by
  have h (i j : Fin n) : (3 / 4 - gsMu (c • Γ) j i ^ 2) * gsSq (c • Γ) i ≤ gsSq (c • Γ) j ↔
      (3 / 4 - gsMu Γ j i ^ 2) * gsSq Γ i ≤ gsSq Γ j := by
    rw [gsMu_smul hc.ne', gsSq_smul hc.ne', gsSq_smul hc.ne', mul_left_comm, mul_le_mul_iff_right₀ hc]
  exact ⟨fun H => ⟨fun j i => gsMu_smul hc.ne' Γ j i ▸ H.1 j i, fun i j e => (h i j).1 (H.2 i j e)⟩,
    fun H => ⟨fun j i => (gsMu_smul hc.ne' Γ j i).symm ▸ H.1 j i, fun i j e => (h i j).2 (H.2 i j e)⟩⟩

theorem isLLL_map_ratCast {G : Matrix (Fin n) (Fin n) ℚ} : IsLLL (G.map (Rat.cast : ℚ → ℝ)) ↔ IsLLL G := by
  have norms := gsSq_map (Rat.castHom ℝ) G
  have coefficients := gsMu_map (Rat.castHom ℝ) G
  simp only [Rat.coe_castHom] at norms coefficients
  constructor
  · exact fun h => ⟨fun j i => (Rat.cast_le (K := ℝ)).1 (by simpa [coefficients] using h.size j i),
      fun i j e => (Rat.cast_le (K := ℝ)).1 (by simpa [norms, coefficients] using h.lovasz i j e)⟩
  · exact fun h => ⟨fun j i => by simpa [coefficients] using (Rat.cast_le (K := ℝ)).2 (h.size j i),
      fun i j e => by simpa [norms, coefficients] using (Rat.cast_le (K := ℝ)).2 (h.lovasz i j e)⟩

/-- `‖ẽᵢ‖² ≤ 2 ‖ẽᵢ₊₁‖²` (proof of [LLL82, (1.7)]). -/
theorem IsLLL.gsSq_le_two_mul (h : IsLLL Γ) (h0 : ∀ i, 0 < gsSq Γ i) {i j : Fin n} (e : j.1 = i.1 + 1) :
    gsSq Γ i ≤ 2 * gsSq Γ j := by
  have size := abs_le.1 (h.size j i)
  linarith [h.lovasz i j e, mul_le_mul_of_nonneg_right (sq_le_sq' size.1 size.2) (h0 i).le]

variable [StarRing K] [TrivialStar K]

/-- `‖ẽⱼ‖² ≤ 2^(i-j) ‖ẽᵢ‖²` for `j ≤ i`. -/
theorem IsLLL.gsSq_le (h : IsLLL Γ) (hΓ : Γ.PosDef) {j i : Fin n} (hji : j ≤ i) :
    gsSq Γ j ≤ 2 ^ ((i : ℕ) - j) * gsSq Γ i :=
  le_two_pow_mul_of_succ (fun _ _ => h.gsSq_le_two_mul (gsSq_pos hΓ)) hji

/-- The case `i = j` of [LLL82, (1.7)], on Gram matrices; the full form is
`Euclid.IsSiegelReduced.norm_sq_le_gramSchmidtVector`. -/
theorem IsLLL.diag_le (h : IsLLL G) (hG : G.PosDef) (j : Fin n) : G j j ≤ 2 ^ (j : ℕ) * gsSq G j :=
  (h.size.diag_le hG j).trans (add_quarter_sum_le_two_pow (fun _ => h.gsSq_le hG) (gsSq_pos hG j).le)

theorem IsLLL.sum_gsSq_le (h : IsLLL G) (hG : G.PosDef) (k : Fin n) :
    ∑ i ∈ Iic k, gsSq G i ≤ (2 ^ (k + 1 : ℕ) - 1) * gsSq G k :=
  sum_Iic_le_two_pow fun _ => h.gsSq_le hG

/-- [Bab86, Theorem 3.1], the first statement, for the squares. -/
theorem IsLLL.nearestPlane_le [FloorRing K] (hG : G.PosDef) (h : IsLLL G) (t : Fin n → K) (z : Fin n → ℤ) :
    quad G (fun j => t j - nearestPlane G t j) ≤ 2 ^ n * quad G fun j => t j - z j :=
  nearestPlane_le_mul hG (one_le_pow₀ one_le_two)
    (fun i => sum_Iic_le_two_pow_card (fun _ => h.gsSq_le hG) (gsSq_pos hG i).le) t z

variable {Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K}

/-- [LLL82, (1.7)] for the first vector: `‖e₁‖² ≤ 2^(i-1) ‖ẽᵢ‖²`. -/
theorem IsLLL.first_le (h : IsLLL Γ) (hΓ : Γ.PosDef) (i : Fin (n + 1)) : Γ 0 0 ≤ 2 ^ (i : ℕ) * gsSq Γ i := by
  simpa using h.gsSq_le hΓ (Fin.zero_le i)

/-- [LLL82, (1.9)]: `‖e₁‖ ≤ 2^((d-1)/4) covol^(1/d)`, raised to the power `2d`, for `d = n + 1`. -/
theorem IsLLL.first_pow_le (h : IsLLL Γ) (hΓ : Γ.PosDef) :
    Γ 0 0 ^ (n + 1) ≤ 2 ^ ((n + 1) * n / 2) * Γ.det := by
  simpa [det_eq_prod_gsSq (gsSq_ne_zero hΓ)] using prod_le_two_pow_mul (fun _ => hΓ.diag_pos.le) (h.first_le hΓ)

end QL
